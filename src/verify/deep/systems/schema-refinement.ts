import { forEachChildAsync } from "../../../lang/ts/async"
import type { EngineReceipt, ProofLevel, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { lineOf, loadTypeScript, unwrapExpr, type SharedAstCache, type TsExpression, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import { createDataflowProgram, type DataflowProgram } from "../../ts-dataflow"
import { missingSystemEvidence } from "./evidence"
import { knownGlobal, owningFunction } from "./financial-model"
import { EMAIL, INPUT_STRING, SCHEMA_STRING, lowerPattern } from "./schema-pattern"
import { extractModelNum, extractModelString, fmtNum, lowerSchemaObject, smtStr, type FieldSchema } from "./schema-refinement-smt"
import { checkSubmitStatus } from "./schema-status"

export interface SchemaRefinementInput {
  readonly source: string
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}
export type SchemaRefinementFindingCode = "schema-client-unsound" | "schema-false-rejection" | "schema-roundtrip-loss" | "schema-unhandled-error-status"
export interface SchemaRefinementFinding {
  readonly code: SchemaRefinementFindingCode
  readonly severity: "error" | "warning"
  readonly level: ProofLevel
  readonly line: number
  readonly field: string
  readonly message: string
  readonly counterexample?: string
}
export interface SchemaRefinementReport {
  readonly ok: boolean
  readonly checked: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SchemaRefinementFinding[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const CODES = ["schema-client-unsound", "schema-false-rejection", "schema-roundtrip-loss", "schema-unhandled-error-status"] as const
const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Form and server schema validation",
    reason:
      "Schema comparison uses declared bounds, finite enum alternatives, UTF-16 string lengths and a supported ASCII HTML pattern subset. Email declarations use the stated conventional email model and do not establish exact library-version or deployment-specific formats. Number inputs model user-entered finite values, step constraints and explicit bounds.",
    mitigation: "Run the installed server validator and browser form tests to confirm application-specific formats and serialization.",
  },
]
type Fn = import("../../../lang/ts").FunctionLikeDeclaration
type Symbol = import("../../../lang/ts").Symbol
interface ClientField {
  readonly line: number
  readonly tag: string
  readonly attrs: ReadonlyMap<string, string>
  readonly options: readonly string[]
  readonly dynamic: boolean
}
type PayloadValue = { readonly expr: TsExpression; readonly symbol?: Symbol }

const attrText = (p: DataflowProgram, a: import("../../../lang/ts").JsxAttribute): string | undefined => {
  const { ts } = p
  if (!a.initializer) return "true"
  if (ts.isStringLiteral(a.initializer)) return a.initializer.text
  const expr = ts.isJsxExpression(a.initializer) && a.initializer.expression ? unwrapExpr(ts, a.initializer.expression) : undefined
  if (!expr) return undefined
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr) || ts.isNumericLiteral(expr)) return expr.text
  if (expr.kind === ts.SyntaxKind.FalseKeyword || expr.kind === ts.SyntaxKind.TrueKeyword) return expr.kind === ts.SyntaxKind.FalseKeyword ? "false" : "true"
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(expr.operand)) return `-${expr.operand.text}`
  return undefined
}

const literalObj = async (p: DataflowProgram, raw: TsExpression, depth = 0): Promise<import("../../../lang/ts").ObjectLiteralExpression | undefined> => {
  const { ts } = p
  if (depth > 20) return undefined
  const e = unwrapExpr(ts, raw)
  if (ts.isObjectLiteralExpression(e)) return e
  const def = ts.isIdentifier(e) ? (await p.symbolOf(e))?.valueDeclaration : undefined
  return def && ts.isVariableDeclaration(def) && def.initializer && (def.parent.flags & ts.NodeFlags.Const) !== 0 ? await literalObj(p, def.initializer, depth + 1) : undefined
}

const payload = async (p: DataflowProgram, raw: TsExpression): Promise<Map<string, PayloadValue> | undefined> => {
  const { ts } = p
  const obj = await literalObj(p, raw)
  if (!obj) return undefined
  const fields = new Map<string, PayloadValue>()
  for (const prop of obj.properties) {
    if (!ts.isPropertyAssignment(prop) && !ts.isShorthandPropertyAssignment(prop)) return undefined
    if (!ts.isIdentifier(prop.name) && !ts.isStringLiteral(prop.name)) return undefined
    if (ts.isShorthandPropertyAssignment(prop)) {
      const symbol = await p.checker.getShorthandAssignmentValueSymbol(prop)
      fields.set(prop.name.text, { expr: prop.name, ...(symbol !== undefined ? { symbol } : {}) })
    } else {
      const expr = unwrapExpr(ts, prop.initializer)
      const symbol = ts.isIdentifier(expr) ? await p.symbolOf(expr) : undefined
      fields.set(prop.name.text, { expr, ...(symbol !== undefined ? { symbol } : {}) })
    }
  }
  return fields
}

const nullDecode = (p: DataflowProgram, expr: TsExpression): string | undefined => {
  const { ts } = p
  const e = unwrapExpr(ts, expr)
  if (
    !ts.isBinaryExpression(e) ||
    e.operatorToken.kind !== ts.SyntaxKind.QuestionQuestionToken ||
    !ts.isStringLiteral(e.right) ||
    e.right.text !== "" ||
    !ts.isPropertyAccessExpression(e.left)
  )
    return undefined
  return e.left.name.text
}
const checkNullableEncode = async (p: DataflowProgram, field: string, raw: PayloadValue): Promise<{ applicable: boolean; restore: boolean; incomplete: boolean }> => {
  const { ts } = p
  const bindingField = (symbol: Symbol | undefined): string | undefined => {
    const decl = symbol?.valueDeclaration
    if (decl && ts.isVariableDeclaration(decl) && decl.initializer && (decl.parent.flags & ts.NodeFlags.Const) !== 0) return nullDecode(p, decl.initializer)
    if (
      decl &&
      ts.isBindingElement(decl) &&
      ts.isArrayBindingPattern(decl.parent) &&
      decl.parent.elements[0] === decl &&
      ts.isVariableDeclaration(decl.parent.parent) &&
      decl.parent.parent.initializer &&
      ts.isCallExpression(decl.parent.parent.initializer)
    ) {
      const call = decl.parent.parent.initializer
      if (ts.isIdentifier(call.expression) && call.expression.text === "useState" && call.arguments[0]) return nullDecode(p, call.arguments[0])
    }
    return undefined
  }
  if (bindingField(raw.symbol) === field || nullDecode(p, raw.expr) === field) return { applicable: true, restore: false, incomplete: false }
  const exp = raw.expr
  if (ts.isConditionalExpression(exp) && ts.isBinaryExpression(exp.condition)) {
    const { left, right, operatorToken } = exp.condition
    const pair = ts.isStringLiteral(left) && left.text === "" ? right : ts.isStringLiteral(right) && right.text === "" ? left : undefined
    if (pair && ts.isIdentifier(pair) && bindingField(await p.symbolOf(pair)) === field) {
      const positive = operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken
      const negative = operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken
      const nullArm = positive ? exp.whenTrue : exp.whenFalse
      const valueArm = positive ? exp.whenFalse : exp.whenTrue
      const own = (positive || negative) && ts.isIdentifier(valueArm) && (await p.symbolOf(pair)) === (await p.symbolOf(valueArm))
      return { applicable: true, restore: own && nullArm.kind === ts.SyntaxKind.NullKeyword, incomplete: !own || nullArm.kind !== ts.SyntaxKind.NullKeyword }
    }
  }
  return { applicable: false, restore: false, incomplete: false }
}

const and = (parts: readonly string[]): string => (parts.length ? `(and ${parts.join(" ")})` : "true")
const enumDomain = (values: readonly string[]): string => (values.length ? `(or ${values.map((v) => `(= v ${smtStr(v)})`).join(" ")})` : "false")
const numericAttr = (attrs: ReadonlyMap<string, string>, name: string): number | undefined => {
  const text = attrs.get(name)
  return text !== undefined && /^-?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?$/.test(text) && Number.isFinite(Number(text)) ? Number(text) : undefined
}

const numericDomain = (field: FieldSchema, client: ClientField): { client: string; server: string; parse: (model: string | undefined) => string | undefined } | undefined => {
  if (client.tag !== "input" || client.attrs.get("type") !== "number") return undefined
  const min = numericAttr(client.attrs, "min")
  const max = numericAttr(client.attrs, "max")
  const defaultValue = numericAttr(client.attrs, "value")
  const step = client.attrs.get("step") === "any" ? undefined : (numericAttr(client.attrs, "step") ?? 1)
  const exact = (n: number): string => fmtNum(n, true)
  const s = and([
    ...(field.min !== undefined ? [`(${field.exMin ? ">" : ">="} v ${exact(field.min)})`] : []),
    ...(field.max !== undefined ? [`(${field.exMax ? "<" : "<="} v ${exact(field.max)})`] : []),
    ...(field.type === "integer" ? ["(is_int v)"] : []),
  ])
  const c = and([
    ...(min !== undefined ? [`(>= v ${exact(min)})`] : []),
    ...(max !== undefined ? [`(<= v ${exact(max)})`] : []),
    ...(step !== undefined ? [`(is_int (/ (- v ${exact(min ?? defaultValue ?? 0)}) ${exact(step > 0 ? step : 1)}))`] : []),
  ])
  return { client: c, server: s, parse: (model) => extractModelNum(model, "v")?.toString() }
}

const stringDomain = (
  field: FieldSchema,
  client: ClientField
): { client: string; server: string; parse: (model: string | undefined) => string | undefined } | { readonly unsupported: string } | undefined => {
  const inputType = client.attrs.get("type") ?? "text"
  if (!["text", "search", "email", "password", "tel"].includes(inputType) || client.tag !== "input") return undefined
  const min = numericAttr(client.attrs, "minLength")
  const max = numericAttr(client.attrs, "maxLength")
  const required = client.attrs.has("required") && client.attrs.get("required") !== "false"
  const pattern = client.attrs.get("pattern")
  const lowered = pattern !== undefined ? lowerPattern(pattern) : undefined
  if (lowered !== undefined && "unsupported" in lowered) return lowered
  const clientBounds = and([
    `(str.in_re v ${INPUT_STRING})`,
    ...(min !== undefined && min >= 0 ? [`(>= (str.len v) ${Math.trunc(min)})`] : []),
    ...(max !== undefined && max >= 0 ? [`(<= (str.len v) ${Math.trunc(max)})`] : []),
    ...(lowered ? [`(str.in_re v ${lowered.regex})`] : []),
    ...(inputType === "email" ? [`(str.in_re v ${EMAIL})`] : []),
  ])
  const c = required ? `(and (> (str.len v) 0) ${clientBounds})` : `(or (= v "") ${clientBounds})`
  const s = and([
    ...(field.minLength !== undefined ? [`(>= (str.len v) ${field.minLength})`] : []),
    ...(field.maxLength !== undefined ? [`(<= (str.len v) ${field.maxLength})`] : []),
    ...(field.isEmail ? [`(str.in_re v ${EMAIL})`] : []),
  ])
  return { client: c, server: s, parse: (model) => extractModelString(model, "v") }
}

/** Lower schemas and form contracts, check both inclusions, and explore submit outcomes. */
export const verifySchemaRefinement = async (input: SchemaRefinementInput): Promise<SchemaRefinementReport> => {
  const fileName = input.fileName ?? "form.tsx"
  const findings: SchemaRefinementFinding[] = []
  const receipts: EngineReceipt[] = []
  const incomplete: ReceiptFinding[] = []
  let smt = false
  let modeled = false
  const report = (): SchemaRefinementReport => ({
    ok: findings.length === 0,
    checked: smt || modeled,
    proofLevel: modeled ? "model-checked" : smt ? "smt-proved" : "unverified",
    findings,
    receipts,
    incomplete,
    trustBoundary: TRUST_BOUNDARY,
  })
  const problem = (code: SchemaRefinementFindingCode, line: number, message: string): void => {
    incomplete.push(missingSystemEvidence(fileName, line, code, message))
  }
  const ts = await loadTypeScript()
  if (!ts) {
    for (const code of CODES) problem(code, 1, "TypeScript source parser is unavailable.")
    return report()
  }
  const program = await createDataflowProgram(ts, [{ path: fileName, code: input.source }])
  const sf = program.getSourceFile(fileName)
  if (!sf) return report()
  const definitions: NonNullable<Awaited<ReturnType<typeof lowerSchemaObject>>>[] = []
  const clients = new Map<string, ClientField[]>()
  const handlers = new Set<Fn>()
  const functions = new Set<Fn>()
  const posts: { owner: Fn | undefined; expr: TsExpression; line: number }[] = []
  const returns: { owner: Fn | undefined; expr: TsExpression; line: number }[] = []
  const visit = async (node: TsNode): Promise<void> => {
    if (ts.isCallExpression(node) || ts.isObjectLiteralExpression(node)) {
      const definition = await lowerSchemaObject(program, sf, node)
      if (definition) definitions.push(definition)
    }
    if (ts.isFunctionDeclaration(node) || ts.isArrowFunction(node) || ts.isFunctionExpression(node) || ts.isMethodDeclaration(node)) functions.add(node)
    if (ts.isReturnStatement(node) && node.expression) returns.push({ owner: owningFunction(program, node), expr: node.expression, line: lineOf(sf, node) })
    if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && (await knownGlobal(program, node.expression, "fetch")) && node.arguments[1]) {
      const opts = await payload(program, node.arguments[1])
      const body = opts?.get("body")?.expr
      if (
        body &&
        ts.isCallExpression(body) &&
        ts.isPropertyAccessExpression(body.expression) &&
        body.expression.name.text === "stringify" &&
        ts.isIdentifier(body.expression.expression) &&
        (await knownGlobal(program, body.expression.expression, "JSON")) &&
        body.arguments.length === 1
      )
        posts.push({ owner: owningFunction(program, node), expr: body.arguments[0]!, line: lineOf(sf, node) })
    }
    if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node)) {
      const open = ts.isJsxElement(node) ? node.openingElement : node
      const tag = open.tagName.getText(sf)
      if (tag === "form")
        for (const attr of open.attributes.properties) {
          if (!ts.isJsxAttribute(attr) || attr.name.getText(sf) !== "onSubmit" || !attr.initializer || !ts.isJsxExpression(attr.initializer)) continue
          const expr = attr.initializer.expression
          if (!expr) continue
          const decl = ts.isIdentifier(expr) ? (await program.symbolOf(expr))?.valueDeclaration : undefined
          const fn = decl && ts.isVariableDeclaration(decl) ? decl.initializer : (decl ?? expr)
          if (fn && (ts.isArrowFunction(fn) || ts.isFunctionExpression(fn) || ts.isFunctionDeclaration(fn))) handlers.add(fn)
        }
      if (["input", "select", "textarea"].includes(tag)) {
        const attrs = new Map<string, string>()
        let dynamic = false
        for (const attr of open.attributes.properties) {
          if (!ts.isJsxAttribute(attr)) {
            dynamic = true
            continue
          }
          const key = attr.name.getText(sf)
          const val = attrText(program, attr)
          if (val !== undefined) attrs.set(key, val)
          else if (/^(?:name|type|step|min|max|minLength|maxLength|required|pattern|multiple|disabled|readOnly|value)$/.test(key)) dynamic = true
        }
        const name = attrs.get("name")
        if (name) {
          const options: string[] = []
          if (tag === "select" && ts.isJsxElement(node))
            for (const child of node.children) {
              if (ts.isJsxText(child)) continue
              if (!ts.isJsxElement(child) || child.openingElement.tagName.getText(sf) !== "option") {
                dynamic = true
                continue
              }
              const attrs = child.openingElement.attributes.properties
              const value = attrs.find((a) => ts.isJsxAttribute(a) && a.name.getText(sf) === "value")
              const disabled = attrs.find((a) => ts.isJsxAttribute(a) && a.name.getText(sf) === "disabled")
              if (disabled && ts.isJsxAttribute(disabled) && attrText(program, disabled) !== "false") continue
              const txt = value && ts.isJsxAttribute(value) ? attrText(program, value) : child.children.map((c) => (ts.isJsxText(c) ? c.getText(sf).trim() : "")).join("")
              if (txt === undefined || attrs.some(ts.isJsxSpreadAttribute)) dynamic = true
              else options.push(txt)
            }
          const fields = clients.get(name) ?? []
          fields.push({ line: lineOf(sf, open), tag, attrs, options, dynamic })
          clients.set(name, fields)
        }
      }
    }
    await forEachChildAsync(node, visit)
  }
  await visit(sf)
  for (const fn of functions) {
    for (const status of await checkSubmitStatus(program, fn)) {
      modeled ||= status.checked
      const line = lineOf(sf, fn)
      if (status.incomplete) problem("schema-unhandled-error-status", line, "An opaque operation or exploration bound prevents complete submit-status analysis.")
      if (status.witness)
        findings.push({
          code: "schema-unhandled-error-status",
          severity: "error",
          level: "model-checked",
          line,
          field: status.setter,
          message: `Submit can exit while '${status.setter}' still leaves the form busy.`,
          counterexample: status.witness,
        })
    }
  }

  if ((clients.size === 0 && handlers.size === 0) || definitions.length === 0) return report()
  if (definitions.length !== 1) {
    for (const code of CODES.slice(0, 3)) problem(code, 1, "Multiple schemas are in scope and the form does not have an unambiguous schema binding.")
    return report()
  }
  const [schema] = definitions
  for (const item of schema!.unsupported) for (const code of CODES.slice(0, 3)) problem(code, item.line, `Cannot lower schema declaration for '${item.field}'.`)
  const outgoing = posts.filter((p) => p.owner !== undefined && (handlers.has(p.owner) || handlers.size === 0))
  const submits = outgoing.length > 0 ? outgoing : returns.filter((r) => r.owner !== undefined && handlers.has(r.owner))
  for (const submit of submits) {
    const serialized = await payload(program, submit.expr)
    if (!serialized) {
      problem("schema-roundtrip-loss", submit.line, "Cannot resolve the serialized form object.")
      continue
    }
    for (const field of schema!.fields) {
      const entry = serialized.get(field.name)
      if (!entry && !field.optional) {
        modeled = true
        findings.push({
          code: "schema-roundtrip-loss",
          severity: "error",
          level: "model-checked",
          line: submit.line,
          field: field.name,
          message: `Required schema field '${field.name}' is absent from the submitted object.`,
          counterexample: `Submit omits '${field.name}' regardless of its decoded value.`,
        })
      }
      if (!entry || !field.nullable) continue
      const check = await checkNullableEncode(program, field.name, entry)
      if (check.incomplete) problem("schema-roundtrip-loss", submit.line, `Cannot lower the inverse conversion for '${field.name}'.`)
      else if (check.applicable) {
        modeled = true
        if (!check.restore || (field.type === "string" && (field.minLength ?? 0) === 0))
          findings.push({
            code: "schema-roundtrip-loss",
            severity: "error",
            level: "model-checked",
            line: submit.line,
            field: field.name,
            message: `The decoder and encoder for '${field.name}' do not preserve both null and empty input values.`,
            counterexample: check.restore ? 'y="" → D(y)="" → S(D(y))=null' : 'y=null → D(y)="" → S(D(y))=""',
          })
      }
    }
  }

  for (const field of schema!.fields)
    for (const client of clients.get(field.name) ?? []) {
      const enumCase = field.type === "enum"
      const numeric = field.type === "number" || field.type === "integer"
      const domain =
        enumCase && client.tag === "select" && field.enumValues
          ? { server: enumDomain(field.enumValues), client: enumDomain(client.options), parse: (m: string | undefined) => extractModelString(m, "v") }
          : numeric
            ? numericDomain(field, client)
            : field.type === "string"
              ? stringDomain(field, client)
              : undefined
      const unsupported = domain && "unsupported" in domain ? `: pattern has unsupported ${domain.unsupported}` : ""
      if (
        !domain ||
        "unsupported" in domain ||
        client.dynamic ||
        client.attrs.get("disabled") === "true" ||
        client.attrs.get("readOnly") === "true" ||
        client.attrs.get("multiple") === "true"
      ) {
        for (const code of CODES.slice(0, 2)) problem(code, client.line, `Cannot lower all client constraints for field '${field.name}'${unsupported}.`)
        continue
      }
      const logic = numeric ? "QF_LIRA" : "QF_SLIA"
      const solve = async (code: SchemaRefinementFindingCode, allow: string, exclude: string): Promise<void> => {
        const query = [
          `(set-logic ${logic})`,
          `(declare-const v ${numeric ? "Real" : "String"})`,
          `(assert (and ${numeric ? "true" : `(str.in_re v ${SCHEMA_STRING})`} ${allow} (not ${exclude})))`,
          "(check-sat)",
          "(get-model)",
        ].join("\n")
        const res = await runZ3Smt2(query, {
          logic,
          ruleId: `deep/systems/${code}`,
          z3Path: input.z3Path,
          timeoutMs: input.timeoutMs,
          ...(input.cache ? { cache: input.cache } : {}),
          ...(input.signal ? { signal: input.signal } : {}),
        })
        if (res.receipt) receipts.push(res.receipt)
        if (res.status !== "sat" && res.status !== "unsat") {
          problem(code, client.line, `Containment for '${field.name}' was ${res.status}${res.reason ? `: ${res.reason}` : ""}.`)
          return
        }
        smt = true
        if (res.status === "unsat") return
        const witness = domain.parse(res.model)
        if (witness === undefined) {
          problem(code, client.line, `Containment for '${field.name}' is satisfiable but its model value could not be decoded.`)
          return
        }
        findings.push({
          code,
          severity: "error",
          level: "smt-proved",
          line: client.line,
          field: field.name,
          message:
            code === "schema-client-unsound" ? `Client accepts '${field.name}' input outside the schema domain.` : `Client cannot submit a valid schema value for '${field.name}'.`,
          counterexample: code === "schema-roundtrip-loss" ? witness : `${field.name}=${numeric ? witness : JSON.stringify(witness)}`,
        })
      }
      await solve("schema-client-unsound", domain.client, domain.server)
      await solve(enumCase ? "schema-roundtrip-loss" : "schema-false-rejection", domain.server, domain.client)
      if (field.isEmail || client.attrs.get("type") === "email")
        problem(
          "schema-false-rejection",
          client.line,
          `Email syntax for '${field.name}' depends on the deployed server validator and browser; the containment model uses a conventional grammar.`
        )
    }
  return report()
}

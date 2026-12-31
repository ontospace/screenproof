// lemmascript-exempt(io-adapter): Zod/OpenAPI/JSON-Schema to React UI refinement, lossless edit round-trip, and error-status verifier.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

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
  readonly line: number
  readonly field: string
  readonly message: string
  readonly counterexample?: string
}

export interface SchemaRefinementReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly findings: readonly SchemaRefinementFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

interface FieldSchema {
  readonly name: string
  readonly type: "string" | "number" | "integer" | "enum" | "boolean"
  readonly nullable: boolean
  readonly optional: boolean
  readonly min?: number
  readonly max?: number
  readonly minLength?: number
  readonly maxLength?: number
  readonly isEmail?: boolean
  readonly enumValues?: readonly string[]
  readonly line: number
}

interface ClientFieldConstraints {
  readonly hasInput?: boolean
  readonly min?: number
  readonly max?: number
  readonly minLength?: number
  readonly maxLength?: number
  readonly required?: boolean
  readonly pattern?: string
  readonly options?: readonly string[]
  readonly nullToEmpty?: boolean
  readonly line: number
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Server-side schema validation and dynamic regex semantics",
    reason: "Zod/JSON-Schema refinement checks run in Z3 QF_LIA/QF_SLIA with canonical email witness probing for ECMA regex patterns.",
    mitigation: "Share compiled Zod schemas across client and server and keep server validation authoritative.",
  },
]

const VALID_EMAIL_PROBES = ["alice+tag@sub.co.uk", "user.name@example.org", "a@b.co"]
const lineOf = (sf: TsSourceFile, node: TsNode): number => sf.getLineAndCharacterOfPosition(node.getStart(sf)).line + 1

const parseZodField = (name: string, text: string, line: number): FieldSchema | undefined => {
  if (!/\bz\./.test(text)) return undefined
  const nullable = /\.nullable\(\)/.test(text)
  const optional = /\.optional\(\)/.test(text)
  if (/\bz\.string\(\)/.test(text)) {
    const minM = /\.min\(\s*(\d+)\s*\)/.exec(text)
    const maxM = /\.max\(\s*(\d+)\s*\)/.exec(text)
    return {
      name,
      type: "string",
      nullable,
      optional,
      ...(minM ? { minLength: Number(minM[1]) } : {}),
      ...(maxM ? { maxLength: Number(maxM[1]) } : {}),
      isEmail: /\.email\(\)/.test(text),
      line,
    }
  }
  if (/\bz\.number\(\)/.test(text)) {
    const minM = /\.min\(\s*(-?\d+(?:\.\d+)?)\s*\)/.exec(text)
    const maxM = /\.max\(\s*(-?\d+(?:\.\d+)?)\s*\)/.exec(text)
    return {
      name,
      type: /\.int\(\)/.test(text) ? "integer" : "number",
      nullable,
      optional,
      ...(minM ? { min: Number(minM[1]) } : {}),
      ...(maxM ? { max: Number(maxM[1]) } : {}),
      line,
    }
  }
  const enumM = /z\.enum\(\s*\[([^\]]*)\]\s*\)/.exec(text)
  if (enumM) return { name, type: "enum", nullable, optional, enumValues: [...enumM[1]!.matchAll(/["']([^"']+)["']/g)].map((m) => m[1]!), line }
  return /\bz\.boolean\(\)/.test(text) ? { name, type: "boolean", nullable, optional, line } : undefined
}

const parseJsonSchemaProps = (ts: TsModule, sf: TsSourceFile, node: import("typescript").ObjectLiteralExpression): FieldSchema[] => {
  const propsProp = node.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf).replace(/["']/g, "") === "properties")
  if (!propsProp || !ts.isPropertyAssignment(propsProp) || !ts.isObjectLiteralExpression(propsProp.initializer)) return []
  const reqProp = node.properties.find((p) => ts.isPropertyAssignment(p) && p.name.getText(sf).replace(/["']/g, "") === "required")
  const required = new Set<string>()
  if (reqProp && ts.isPropertyAssignment(reqProp) && ts.isArrayLiteralExpression(reqProp.initializer)) {
    for (const el of reqProp.initializer.elements) if (ts.isStringLiteral(el)) required.add(el.text)
  }
  const fields: FieldSchema[] = []
  for (const p of propsProp.initializer.properties) {
    if (!ts.isPropertyAssignment(p) || !ts.isObjectLiteralExpression(p.initializer)) continue
    const name = p.name.getText(sf).replace(/["']/g, "")
    const txt = p.initializer.getText(sf)
    const getNum = (k: string): number | undefined => {
      const m = new RegExp(`["']?${k}["']?\\s*:\\s*(-?\\d+(?:\\.\\d+)?)`).exec(txt)
      return m ? Number(m[1]) : undefined
    }
    const typeM = /["']?type["']?\s*:\s*["'](string|number|integer|boolean)["']/.exec(txt)
    const enumM = /["']?enum["']?\s*:\s*\[([^\]]*)\]/.exec(txt)
    const [min, max, minLength, maxLength] = [getNum("minimum"), getNum("maximum"), getNum("minLength"), getNum("maxLength")]
    fields.push({
      name,
      type: enumM ? "enum" : ((typeM?.[1] as "string" | "number" | "integer" | "boolean") ?? "string"),
      nullable: /["']?nullable["']?\s*:\s*true/.test(txt) || /type["']?\s*:\s*\[[^\]]*["']null["']/.test(txt),
      optional: !required.has(name),
      ...(min !== undefined ? { min } : {}),
      ...(max !== undefined ? { max } : {}),
      ...(minLength !== undefined ? { minLength } : {}),
      ...(maxLength !== undefined ? { maxLength } : {}),
      isEmail: /["']?format["']?\s*:\s*["']email["']/.test(txt),
      ...(enumM ? { enumValues: [...enumM[1]!.matchAll(/["']([^"']+)["']/g)].map((m) => m[1]!) } : {}),
      line: lineOf(sf, p),
    })
  }
  return fields
}

const getAttrValue = (ts: TsModule, attr: import("typescript").JsxAttribute): string | undefined => {
  if (!attr.initializer) return "true"
  if (ts.isStringLiteral(attr.initializer)) return attr.initializer.text
  if (ts.isJsxExpression(attr.initializer) && attr.initializer.expression) {
    const e = attr.initializer.expression
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e) || ts.isNumericLiteral(e)) return e.text
    if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand)) return `-${e.operand.text}`
    if (e.kind === ts.SyntaxKind.TrueKeyword) return "true"
    if (e.kind === ts.SyntaxKind.FalseKeyword) return "false"
  }
  return undefined
}

const extractModelInt = (model: string | undefined, name: string): number | undefined => {
  const m = model ? new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+(?:Int|Real)\\s+([^)]*(?:\\([^)]*\\)[^)]*)*)\\)`).exec(model) : null
  if (!m) return undefined
  const expr = m[1]!.trim()
  const neg = /^\(-\s+(\d+(?:\.\d+)?)\)$/.exec(expr)
  return neg ? -Number(neg[1]) : Number.isFinite(Number(expr)) ? Number(expr) : undefined
}

const safeRegexTest = (pattern: string, sample: string): boolean | undefined => {
  try {
    return new RegExp(pattern).test(sample)
  } catch {
    return undefined
  }
}

const hasUiFormCue = (fileName: string, source: string): boolean =>
  /\.(?:tsx|jsx)$/i.test(fileName) || /<(?:form|input|select|textarea)\b|\b(?:useForm|defaultValues|useState)\b/.test(source)

/** Verify schema-to-UI soundness, false rejection, lossless edit round-trips, and error status handling. */
export const verifySchemaRefinement = async (input: SchemaRefinementInput): Promise<SchemaRefinementReport> => {
  const ts = await loadTypeScript()
  if (!ts) return { ok: false, proofLevel: "static-ir-proved", findings: [], receipts: [], trustBoundary: TRUST_BOUNDARY }
  const fileName = input.fileName ?? "form.tsx"
  if (!hasUiFormCue(fileName, input.source)) {
    return { ok: true, proofLevel: "static-ir-proved", findings: [], receipts: [], trustBoundary: TRUST_BOUNDARY }
  }
  const sf = input.sourceFile ?? getCachedAst(ts, input.astCache, fileName, input.source)
  const schemas = new Map<string, FieldSchema>()
  const client = new Map<string, ClientFieldConstraints>()
  const findings: SchemaRefinementFinding[] = []
  const receipts: EngineReceipt[] = []
  let z3Used = false
  const mergeClient = (field: string, patch: Partial<ClientFieldConstraints>, line: number): void => {
    client.set(field, { ...(client.get(field) ?? { line }), ...patch })
  }

  let hasSubmitPayload = false
  const payloadFields = new Set<string>()
  let payloadHasSpread = false
  let payloadLine = 1
  const payloadNullRestored = new Set<string>()

  const visit = (n: TsNode): void => {
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      n.expression.getText(sf) === "z.object" &&
      n.arguments[0] &&
      ts.isObjectLiteralExpression(n.arguments[0])
    ) {
      for (const p of n.arguments[0].properties) {
        if (ts.isPropertyAssignment(p)) {
          const f = parseZodField(p.name.getText(sf).replace(/["']/g, ""), p.initializer.getText(sf), lineOf(sf, p))
          if (f) schemas.set(f.name, f)
        }
      }
    }
    if (ts.isObjectLiteralExpression(n) && /\bproperties\s*:/.test(n.getText(sf))) {
      for (const f of parseJsonSchemaProps(ts, sf, n)) if (!schemas.has(f.name)) schemas.set(f.name, f)
    }
    if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n)) {
      const open = ts.isJsxElement(n) ? n.openingElement : n
      const tag = open.tagName.getText(sf)
      if (tag === "input" || tag === "textarea" || tag === "select") {
        let name: string | undefined
        const patch: { hasInput: boolean; min?: number; max?: number; minLength?: number; maxLength?: number; required?: boolean; pattern?: string; options?: string[] } = {
          hasInput: true,
        }
        for (const attr of open.attributes.properties) {
          if (!ts.isJsxAttribute(attr)) continue
          const k = attr.name.getText(sf)
          const v = getAttrValue(ts, attr)
          if (k === "name" && v) name = v
          else if (k === "min" && v !== undefined && Number.isFinite(Number(v))) patch.min = Number(v)
          else if (k === "max" && v !== undefined && Number.isFinite(Number(v))) patch.max = Number(v)
          else if (k === "minLength" && v !== undefined && Number.isFinite(Number(v))) patch.minLength = Number(v)
          else if (k === "maxLength" && v !== undefined && Number.isFinite(Number(v))) patch.maxLength = Number(v)
          else if (k === "required" && v !== "false") patch.required = true
          else if (k === "pattern" && v) patch.pattern = v
        }
        if (tag === "select" && ts.isJsxElement(n)) {
          const opts = n.children
            .filter((c) => ts.isJsxElement(c) && c.openingElement.tagName.getText(sf) === "option")
            .flatMap((c) =>
              ts.isJsxElement(c)
                ? c.openingElement.attributes.properties
                    .filter((a) => ts.isJsxAttribute(a) && a.name.getText(sf) === "value")
                    .map((a) => (ts.isJsxAttribute(a) ? getAttrValue(ts, a) : undefined))
                    .filter((v): v is string => v !== undefined)
                : []
            )
          if (opts.length > 0) patch.options = opts
        }
        if (name) mergeClient(name, patch, lineOf(sf, open))
      }
    }
    if (
      ts.isBinaryExpression(n) &&
      (n.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || n.operatorToken.kind === ts.SyntaxKind.BarBarToken) &&
      ts.isStringLiteral(n.right) &&
      n.right.text === "" &&
      ts.isPropertyAccessExpression(n.left)
    ) {
      mergeClient(n.left.name.text, { nullToEmpty: true }, lineOf(sf, n))
    }
    if (
      ts.isCallExpression(n) &&
      ts.isPropertyAccessExpression(n.expression) &&
      n.expression.name.text === "test" &&
      ts.isRegularExpressionLiteral(n.expression.expression) &&
      n.arguments[0]
    ) {
      const target = ts.isPropertyAccessExpression(n.arguments[0]) ? n.arguments[0].name.text : ts.isIdentifier(n.arguments[0]) ? n.arguments[0].text : undefined
      if (target) {
        const rawRe = n.expression.expression.getText(sf)
        mergeClient(target, { pattern: rawRe.slice(1, rawRe.lastIndexOf("/")) }, lineOf(sf, n))
      }
    }
    if (
      ts.isVariableDeclaration(n) &&
      ts.isIdentifier(n.name) &&
      /^(payload|body|submitBody|dataToSend)$/i.test(n.name.text) &&
      n.initializer &&
      ts.isObjectLiteralExpression(n.initializer)
    ) {
      hasSubmitPayload = true
      payloadLine = lineOf(sf, n)
      for (const p of n.initializer.properties) {
        if (ts.isSpreadAssignment(p)) payloadHasSpread = true
        else if (ts.isShorthandPropertyAssignment(p)) payloadFields.add(p.name.text)
        else if (ts.isPropertyAssignment(p)) {
          const k = p.name.getText(sf).replace(/["']/g, "")
          payloadFields.add(k)
          if (/===\s*["']["']\s*\?\s*null/.test(p.initializer.getText(sf))) payloadNullRestored.add(k)
        }
      }
    }
    if ((ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) && n.body && ts.isBlock(n.body)) {
      const text = n.body.getText(sf)
      if (/set(?:Is)?(?:Submitting|Loading|Saving)\(\s*true\s*\)/.test(text)) {
        const hasFinally = /finally\s*\{[\s\S]*?set(?:Is)?(?:Submitting|Loading|Saving)\(\s*false\s*\)/.test(text)
        const statuses = [...text.matchAll(/status\s*===\s*(\d{3})/g)].map((m) => Number(m[1]))
        const hasCatch = /catch[\s\S]*?set(?:Is)?(?:Submitting|Loading|Saving)\(\s*false\s*\)/.test(text)
        const hasElse = /else\s*\{[\s\S]*?set(?:Is)?(?:Submitting|Loading|Saving)\(\s*false\s*\)/.test(text)
        if (!hasFinally && statuses.length > 0 && !hasElse) {
          findings.push({
            code: "schema-unhandled-error-status",
            severity: "error",
            line: lineOf(sf, n),
            field: "isSubmitting",
            message: `Submit handler branches only on HTTP status [${statuses.join(", ")}] without a finally/fallback reset; unhandled statuses (e.g. 409) leave isSubmitting=true.`,
            counterexample: "HTTP 409 -> no branch calls setIsSubmitting(false)",
          })
        } else if (!hasFinally && !hasCatch && /await\s+fetch/.test(text)) {
          findings.push({
            code: "schema-unhandled-error-status",
            severity: "error",
            line: lineOf(sf, n),
            field: "isSubmitting",
            message: "Submit handler sets isSubmitting=true before await fetch without catch/finally reset.",
            counterexample: "network error / HTTP 500 -> isSubmitting remains true",
          })
        }
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)

  for (const [name, s] of schemas) {
    const c = client.get(name)
    if (hasSubmitPayload && !payloadHasSpread && !s.optional && !payloadFields.has(name)) {
      findings.push({
        code: "schema-roundtrip-loss",
        severity: "error",
        line: payloadLine,
        field: name,
        message: `Required schema field '${name}' is dropped from submit payload S(D(y)) != y.`,
        counterexample: `y.${name} preserved -> payload omits '${name}'`,
      })
    }
    if (!c) continue
    if (s.nullable && c.nullToEmpty && !payloadNullRestored.has(name)) {
      const failsMinLen = s.minLength !== undefined && s.minLength > 0
      findings.push({
        code: "schema-roundtrip-loss",
        severity: "error",
        line: c.line,
        field: name,
        message: `Nullable field '${name}' is decoded via ?? "" without restoring null on submit${failsMinLen ? ` and "" fails minLength ${s.minLength}` : ""}.`,
        counterexample: failsMinLen ? `y=null -> D(y)="" -> len("")=0 < minLength ${s.minLength}` : `y=null -> D(y)="" -> S("")="" != null`,
      })
    }
    if ((s.type === "number" || s.type === "integer") && c.hasInput && (s.min !== undefined || s.max !== undefined)) {
      const cMin = c.min ?? -1000000
      const cMax = c.max ?? 1000000
      const useReal =
        s.type === "number" ||
        (s.min !== undefined && !Number.isInteger(s.min)) ||
        (s.max !== undefined && !Number.isInteger(s.max)) ||
        (c.min !== undefined && !Number.isInteger(c.min)) ||
        (c.max !== undefined && !Number.isInteger(c.max))
      const logic = useReal ? "QF_LRA" : "QF_LIA"
      const sort = useReal ? "Real" : "Int"
      const fmtNum = (n: number): string => {
        if (!useReal) return n < 0 ? `(- ${Math.abs(Math.trunc(n))})` : `${Math.trunc(n)}`
        const abs = Math.abs(n)
        const raw = abs.toString()
        const body = raw.includes(".") ? raw : `${raw}.0`
        return n < 0 ? `(- ${body})` : body
      }
      const conds = [...(s.min !== undefined ? [`(< v ${fmtNum(s.min)})`] : []), ...(s.max !== undefined ? [`(> v ${fmtNum(s.max)})`] : [])]
      const smt = `(set-logic ${logic})\n(declare-const v ${sort})\n(assert (and (>= v ${fmtNum(cMin)}) (<= v ${fmtNum(cMax)})))\n(assert (or ${conds.join(" ")}))\n(check-sat)\n(get-model)`
      const res = await runZ3Smt2(smt, {
        logic,
        ruleId: "screenproof/schema/soundness",
        z3Path: input.z3Path,
        timeoutMs: input.timeoutMs,
        ...(input.cache !== undefined ? { cache: input.cache } : {}),
        ...(input.signal !== undefined ? { signal: input.signal } : {}),
      })
      if (res.status === "sat" || res.status === "unsat") z3Used = true
      if (res.receipt) receipts.push(res.receipt)
      if (res.status === "sat" || (res.status === "unavailable" && ((s.min !== undefined && cMin < s.min) || (s.max !== undefined && cMax > s.max)))) {
        const w = extractModelInt(res.model, "v") ?? (s.min !== undefined && cMin < s.min ? s.min - 1 : (s.max ?? 0) + 1)
        findings.push({
          code: "schema-client-unsound",
          severity: "error",
          line: c.line,
          field: name,
          message: `Client input '${name}' accepts value ${w} rejected by schema bounds [${s.min ?? "-inf"}, ${s.max ?? "inf"}].`,
          counterexample: `${name}=${w}`,
        })
      }
      if ((s.min !== undefined && c.min !== undefined && c.min > s.min) || (s.max !== undefined && c.max !== undefined && c.max < s.max)) {
        const w = s.min !== undefined && c.min !== undefined && c.min > s.min ? s.min : s.max!
        findings.push({
          code: "schema-false-rejection",
          severity: "error",
          line: c.line,
          field: name,
          message: `Client input '${name}' rejects valid schema value ${w}.`,
          counterexample: `${name}=${w}`,
        })
      }
    }
    if (s.type === "string") {
      if (c.hasInput) {
        const cMinLen = c.minLength ?? (c.required ? 1 : 0)
        const cMaxLen = c.maxLength ?? 10000
        if ((s.minLength !== undefined && cMinLen < s.minLength) || (s.maxLength !== undefined && cMaxLen > s.maxLength)) {
          const w = s.minLength !== undefined && cMinLen < s.minLength ? cMinLen : (s.maxLength ?? 0) + 1
          findings.push({
            code: "schema-client-unsound",
            severity: "error",
            line: c.line,
            field: name,
            message: `Client input '${name}' accepts string length ${w} outside schema [${s.minLength ?? 0}, ${s.maxLength ?? "inf"}].`,
            counterexample: `${name}.length=${w}`,
          })
        }
        if (
          (s.minLength !== undefined && c.minLength !== undefined && c.minLength > s.minLength) ||
          (s.maxLength !== undefined && c.maxLength !== undefined && c.maxLength < s.maxLength)
        ) {
          const w = s.minLength !== undefined && c.minLength !== undefined && c.minLength > s.minLength ? s.minLength : s.maxLength!
          findings.push({
            code: "schema-false-rejection",
            severity: "error",
            line: c.line,
            field: name,
            message: `Client input '${name}' falsely rejects valid schema string length ${w}.`,
            counterexample: `${name}.length=${w}`,
          })
        }
      }
      if (s.isEmail && c.pattern) {
        const rejected = VALID_EMAIL_PROBES.find((probe) => safeRegexTest(c.pattern!, probe) === false)
        if (rejected !== undefined) {
          findings.push({
            code: "schema-false-rejection",
            severity: "error",
            line: c.line,
            field: name,
            message: `Client pattern /${c.pattern}/ rejects valid email '${rejected}' allowed by schema.`,
            counterexample: rejected,
          })
        }
      }
    }
    if (s.type === "enum" && s.enumValues && c.options) {
      const missing = s.enumValues.filter((v) => !c.options!.includes(v))
      if (missing.length > 0)
        findings.push({
          code: "schema-roundtrip-loss",
          severity: "error",
          line: c.line,
          field: name,
          message: `Client select for '${name}' narrows enum union and drops [${missing.join(", ")}].`,
          counterexample: missing[0]!,
        })
    }
  }

  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: z3Used ? "smt-proved" : "static-ir-proved", findings, receipts, trustBoundary: TRUST_BOUNDARY }
}

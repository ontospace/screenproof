// Zod/TypeBox/Valibot/JSON-Schema to UI refinement verifier using Z3 QF_LIRA and QF_S containment queries.
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import {
  EMAIL_RE_SMT,
  extractModelNum,
  extractModelString,
  fmtNum,
  lineOf,
  parseJsonSchemaProps,
  parseSchemaObjectCall,
  safeRegexTest,
  smtStr,
  VALID_EMAIL_PROBES,
  type ClientFieldConstraints,
  type FieldSchema,
} from "./schema-refinement-smt"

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

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Server-side schema validation and dynamic regex semantics",
    reason: "Zod/TypeBox/Valibot/JSON-Schema containment queries run in Z3 QF_LIRA and QF_S with canonical email witness probing for ECMA regex patterns.",
    mitigation: "Share compiled schemas across client and server and keep server validation authoritative.",
  },
]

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

const hasUiFormCue = (fileName: string, source: string): boolean =>
  /\.(?:tsx|jsx)$/i.test(fileName) || /<(?:form|input|select|textarea)\b|\b(?:useForm|defaultValues|useState)\b/.test(source)

/** Verify Zod/TypeBox/Valibot/JSON-Schema to UI refinement, lossless round-trips, and error status handling via Z3. */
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
  const runZ3 = async (smt: string, logic: "QF_LIRA" | "QF_S", ruleId: string) => {
    const res = await runZ3Smt2(smt, {
      logic,
      ruleId,
      z3Path: input.z3Path,
      timeoutMs: input.timeoutMs,
      ...(input.cache !== undefined ? { cache: input.cache } : {}),
      ...(input.signal !== undefined ? { signal: input.signal } : {}),
    })
    if (res.status === "sat" || res.status === "unsat") z3Used = true
    if (res.receipt) receipts.push(res.receipt)
    return res
  }

  let hasSubmitPayload = false
  const payloadFields = new Set<string>()
  let payloadHasSpread = false
  let payloadLine = 1
  const payloadNullRestored = new Set<string>()

  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) parseSchemaObjectCall(ts, sf, n, schemas)
    if (ts.isObjectLiteralExpression(n) && /\bproperties\s*:/.test(n.getText(sf))) {
      for (const f of parseJsonSchemaProps(ts, sf, n)) if (!schemas.has(f.name)) schemas.set(f.name, f)
    }
    if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n)) {
      const open = ts.isJsxElement(n) ? n.openingElement : n
      const tag = open.tagName.getText(sf)
      if (tag === "input" || tag === "textarea" || tag === "select") {
        let name: string | undefined
        const patch: {
          hasInput: boolean
          inputType?: string
          min?: number
          max?: number
          minLength?: number
          maxLength?: number
          required?: boolean
          pattern?: string
          options?: string[]
        } = {
          hasInput: true,
        }
        for (const attr of open.attributes.properties) {
          if (!ts.isJsxAttribute(attr)) continue
          const k = attr.name.getText(sf)
          const v = getAttrValue(ts, attr)
          if (k === "name" && v) name = v
          else if (k === "type" && v) patch.inputType = v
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
      const useReal = s.type === "number" || [s.min, s.max, c.min, c.max].some((x) => x !== undefined && !Number.isInteger(x))
      const sort = useReal ? "Real" : "Int"
      const cBounds = [...(c.min !== undefined ? [`(>= v ${fmtNum(c.min, useReal)})`] : []), ...(c.max !== undefined ? [`(<= v ${fmtNum(c.max, useReal)})`] : [])]
      const sReject = [
        ...(s.min !== undefined ? [`(${s.exMin ? "<=" : "<"} v ${fmtNum(s.min, useReal)})`] : []),
        ...(s.max !== undefined ? [`(${s.exMax ? ">=" : ">"} v ${fmtNum(s.max, useReal)})`] : []),
      ]
      const smtUnsound = `(set-logic QF_LIRA)\n(declare-const v ${sort})\n${cBounds.length > 0 ? `(assert (and ${cBounds.join(" ")}))\n` : ""}(assert (or ${sReject.join(" ")}))\n(check-sat)\n(get-model)`
      const r1 = await runZ3(smtUnsound, "QF_LIRA", "screenproof/schema/soundness")
      if (
        r1.status === "sat" ||
        (r1.status === "unavailable" && ((s.min !== undefined && (c.min === undefined || c.min < s.min)) || (s.max !== undefined && (c.max === undefined || c.max > s.max))))
      ) {
        const w = extractModelNum(r1.model, "v") ?? (s.min !== undefined && (c.min === undefined || c.min < s.min) ? s.min - 1 : (s.max ?? 0) + 1)
        findings.push({
          code: "schema-client-unsound",
          severity: "error",
          line: c.line,
          field: name,
          message: `Client input '${name}' accepts value ${w} rejected by schema bounds ${s.exMin ? "(" : "["}${s.min ?? "-inf"}, ${s.max ?? "inf"}${s.exMax ? ")" : "]"}.`,
          counterexample: `${name}=${w}`,
        })
      }
      if (c.min !== undefined || c.max !== undefined) {
        const sBounds = [
          ...(s.min !== undefined ? [`(${s.exMin ? ">" : ">="} v ${fmtNum(s.min, useReal)})`] : []),
          ...(s.max !== undefined ? [`(${s.exMax ? "<" : "<="} v ${fmtNum(s.max, useReal)})`] : []),
        ]
        const cReject = [...(c.min !== undefined ? [`(< v ${fmtNum(c.min, useReal)})`] : []), ...(c.max !== undefined ? [`(> v ${fmtNum(c.max, useReal)})`] : [])]
        const smtFalseRej = `(set-logic QF_LIRA)\n(declare-const v ${sort})\n${sBounds.length > 0 ? `(assert (and ${sBounds.join(" ")}))\n` : ""}(assert (or ${cReject.join(" ")}))\n(check-sat)\n(get-model)`
        const r2 = await runZ3(smtFalseRej, "QF_LIRA", "screenproof/schema/completeness")
        if (r2.status === "sat") {
          const w = extractModelNum(r2.model, "v") ?? (c.min !== undefined && s.min !== undefined && c.min > s.min ? s.min : (s.max ?? c.max ?? 0))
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
    }
    if (s.type === "string") {
      if (c.hasInput && (s.minLength !== undefined || s.maxLength !== undefined || (s.isEmail && c.inputType !== "email" && !c.pattern))) {
        const cMinLen = c.minLength ?? (c.required ? 1 : 0)
        const cBounds = [`(>= (str.len s) ${cMinLen})`, ...(c.maxLength !== undefined ? [`(<= (str.len s) ${c.maxLength})`] : [])]
        const sReject = [
          ...(s.minLength !== undefined ? [`(< (str.len s) ${s.minLength})`] : []),
          ...(s.maxLength !== undefined ? [`(> (str.len s) ${s.maxLength})`] : []),
          ...(s.isEmail && c.inputType !== "email" && !c.pattern ? [`(not (str.in_re s ${EMAIL_RE_SMT}))`] : []),
        ]
        if (sReject.length > 0) {
          const smtStrUnsound = `(set-logic QF_S)\n(declare-const s String)\n(assert (str.in_re s (re.* (re.range "a" "z"))))\n(assert (and ${cBounds.join(" ")}))\n(assert (or ${sReject.join(" ")}))\n(check-sat)\n(get-model)`
          const r1 = await runZ3(smtStrUnsound, "QF_S", "screenproof/schema/string-soundness")
          if (
            r1.status === "sat" ||
            (r1.status === "unavailable" &&
              ((s.minLength !== undefined && cMinLen < s.minLength) || (s.maxLength !== undefined && (c.maxLength === undefined || c.maxLength > s.maxLength))))
          ) {
            const witness = extractModelString(r1.model, "s") ?? "x".repeat(s.minLength !== undefined && cMinLen < s.minLength ? cMinLen : (s.maxLength ?? 0) + 1)
            findings.push({
              code: "schema-client-unsound",
              severity: "error",
              line: c.line,
              field: name,
              message: `Client input '${name}' accepts invalid string ${JSON.stringify(witness)} (length ${witness.length}) rejected by schema.`,
              counterexample: `${name}=${JSON.stringify(witness)}`,
            })
          }
        }
        if (c.minLength !== undefined || c.maxLength !== undefined) {
          const sBounds = [
            ...(s.minLength !== undefined ? [`(>= (str.len s) ${s.minLength})`] : []),
            ...(s.maxLength !== undefined ? [`(<= (str.len s) ${s.maxLength})`] : []),
            ...(s.isEmail ? [`(str.in_re s ${EMAIL_RE_SMT})`] : []),
          ]
          const cReject = [...(c.minLength !== undefined ? [`(< (str.len s) ${c.minLength})`] : []), ...(c.maxLength !== undefined ? [`(> (str.len s) ${c.maxLength})`] : [])]
          const smtStrRej = `(set-logic QF_S)\n(declare-const s String)\n${sBounds.length > 0 ? `(assert (and ${sBounds.join(" ")}))\n` : ""}(assert (or ${cReject.join(" ")}))\n(check-sat)\n(get-model)`
          const r2 = await runZ3(smtStrRej, "QF_S", "screenproof/schema/string-completeness")
          if (r2.status === "sat") {
            const witness = extractModelString(r2.model, "s") ?? "x".repeat(s.minLength ?? 0)
            findings.push({
              code: "schema-false-rejection",
              severity: "error",
              line: c.line,
              field: name,
              message: `Client input '${name}' falsely rejects valid schema string ${JSON.stringify(witness)} (length ${witness.length}).`,
              counterexample: `${name}=${JSON.stringify(witness)}`,
            })
          }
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
    if (s.type === "enum" && s.enumValues && s.enumValues.length > 0 && c.options && c.options.length > 0) {
      const sOr = `(or ${s.enumValues.map((v) => `(= v ${smtStr(v)})`).join(" ")})`
      const cOr = `(or ${c.options.map((v) => `(= v ${smtStr(v)})`).join(" ")})`
      const rDrop = await runZ3(
        `(set-logic QF_S)\n(declare-const v String)\n(assert ${sOr})\n(assert (not ${cOr}))\n(check-sat)\n(get-model)`,
        "QF_S",
        "screenproof/schema/union-coverage"
      )
      if (rDrop.status === "sat" || (rDrop.status === "unavailable" && s.enumValues.some((v) => !c.options!.includes(v)))) {
        const missing = s.enumValues.filter((v) => !c.options!.includes(v))
        const witness = extractModelString(rDrop.model, "v") ?? missing[0] ?? ""
        findings.push({
          code: "schema-roundtrip-loss",
          severity: "error",
          line: c.line,
          field: name,
          message: `Client select for '${name}' narrows enum union and drops [${missing.join(", ")}].`,
          counterexample: witness,
        })
      }
      const rExtra = await runZ3(
        `(set-logic QF_S)\n(declare-const v String)\n(assert ${cOr})\n(assert (not ${sOr}))\n(check-sat)\n(get-model)`,
        "QF_S",
        "screenproof/schema/union-soundness"
      )
      if (rExtra.status === "sat") {
        const witness = extractModelString(rExtra.model, "v") ?? c.options.find((v) => !s.enumValues!.includes(v)) ?? c.options[0]!
        findings.push({
          code: "schema-client-unsound",
          severity: "error",
          line: c.line,
          field: name,
          message: `Client select for '${name}' accepts invalid option '${witness}' rejected by schema union.`,
          counterexample: `${name}=${JSON.stringify(witness)}`,
        })
      }
    }
  }

  return { ok: findings.every((f) => f.severity !== "error"), proofLevel: z3Used ? "smt-proved" : "static-ir-proved", findings, receipts, trustBoundary: TRUST_BOUNDARY }
}

import { forEachChildAsync } from "../../../lang/ts/async"
import type { EngineReceipt, ProofLevel, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { lineOf, loadTypeScript, unwrapExpr, type SharedAstCache, type TsExpression, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import { createDataflowProgram, type DataflowProgram } from "../../ts-dataflow"
import { missingSystemEvidence } from "./evidence"
import { createFinancialModel, dataEquals, knownGlobal, owningFunction, ZERO, type FinancialFunction } from "./financial-model"
import { checkRoundingWitness } from "./financial-rounding"

export interface FinancialBmcInput {
  readonly source: string
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly astCache?: SharedAstCache
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export type FinancialBmcFindingCode =
  | "financial-negative-total"
  | "financial-display-payload-toctou"
  | "financial-float-arithmetic"
  | "checkout-non-stable-idempotency-key"
  | "crdt-merge-non-commutative"
  | "reducer-lossy-undo"

export interface FinancialBmcFinding {
  readonly code: FinancialBmcFindingCode
  readonly severity: "error" | "warning"
  readonly level: ProofLevel
  readonly line: number
  readonly subject: string
  readonly message: string
  readonly counterexample?: string
}

export interface FinancialBmcReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly checked: boolean
  readonly findings: readonly FinancialBmcFinding[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const CODES = [
  "financial-negative-total",
  "financial-display-payload-toctou",
  "financial-float-arithmetic",
  "checkout-non-stable-idempotency-key",
  "crdt-merge-non-commutative",
  "reducer-lossy-undo",
] as const
const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Server-side payments, input contracts and pipeline scope",
    reason:
      "Financial predicates compare JavaScript binary64 values and typed, plain immutable records. Pricing uses all typed inputs, with guards taken from the source. The rounding comparison checks rational intended decimal calculations and concrete binary64 evaluations. The checkout model covers statically linked JSX displays and fetch payloads or keys in the same source unit.",
    mitigation: "Validate posted amounts and idempotency keys on the server. Inspect each reported input model and form data flow.",
  },
]

const PRICE_FN = /(?:total|price|pricing|discount|coupon|^checkout(?:amount|cost)$)/i
const PRICE_VAR = /(?:price|subtotal|discount|coupon|tax|fee|amount|cost|balance|cents|total)/i
const MONEY_CONTEXT = /(?:price|pricing|discount|coupon|tax|fee|currency|ledger|wallet|cents|invoice|payment|checkout)/i
const CHECKOUT_ENDPOINT = /(?:checkout|pay|order|charge|purchase)/i
const PAYLOAD_TOTAL = /^(?:total|amount|price|totalCents|amountCents|checkoutTotal)$/i
const KEY_NAME = /^(?:x-)?idempotency(?:-?key)?$/i

type Expr = TsExpression
type Property = import("../../../lang/ts").PropertyAssignment | import("../../../lang/ts").ShorthandPropertyAssignment
type Call = import("../../../lang/ts").CallExpression
type Scope = ReturnType<typeof owningFunction>

const objectFields = async (prog: DataflowProgram, expr: Expr): Promise<Map<string, Property> | undefined> => {
  const { ts } = prog
  const props = new Map<string, Property>()
  const object = await resolveConst(prog, expr)
  if (!ts.isObjectLiteralExpression(object)) return undefined
  for (const p of object.properties) {
    if (ts.isSpreadAssignment(p)) {
      const nested = await objectFields(prog, p.expression)
      if (!nested) return undefined
      for (const [key, value] of nested) props.set(key, value)
      continue
    }
    if ((!ts.isPropertyAssignment(p) && !ts.isShorthandPropertyAssignment(p)) || (!ts.isIdentifier(p.name) && !ts.isStringLiteral(p.name))) return undefined
    props.set(p.name.text, p)
  }
  return props
}
const propValue = (prog: DataflowProgram, property: Property): Expr => (prog.ts.isPropertyAssignment(property) ? property.initializer : property.name)

const constDecl = async (prog: DataflowProgram, expr: import("../../../lang/ts").Identifier) => {
  const { ts } = prog
  const parent = expr.parent
  const sym = parent && ts.isShorthandPropertyAssignment(parent) ? await prog.checker.getShorthandAssignmentValueSymbol(parent) : await prog.symbolOf(expr)
  const dec = sym?.valueDeclaration
  return dec && ts.isVariableDeclaration(dec) && dec.initializer && dec.getEnd() <= expr.getStart() && (dec.parent.flags & ts.NodeFlags.Const) !== 0 ? dec : undefined
}
const resolveConst = async (prog: DataflowProgram, raw: Expr, depth = 0): Promise<Expr> => {
  const expr = unwrapExpr(prog.ts, raw)
  if (depth >= 32 || !prog.ts.isIdentifier(expr)) return expr
  const dec = await constDecl(prog, expr)
  return dec?.initializer ? await resolveConst(prog, dec.initializer, depth + 1) : expr
}

const ancestorScope = (prog: DataflowProgram, node: Scope, target: Scope): boolean => {
  for (let scope = node; scope !== undefined; scope = owningFunction(prog, scope)) if (scope === target) return true
  return node === undefined && target === undefined
}

const stableKey = async (prog: DataflowProgram, raw: Expr, sender: Scope): Promise<"fresh" | "caller" | "module" | "unknown"> => {
  const { ts } = prog
  const expr = await resolveConst(prog, raw)
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return "module"
  if (ts.isIdentifier(expr)) {
    const dec = (await prog.symbolOf(expr))?.valueDeclaration
    return dec && ts.isParameter(dec) ? "caller" : "unknown"
  }
  if (!ts.isCallExpression(expr)) return "unknown"
  const callee = await resolveConst(prog, expr.expression)
  const cryptoMethod =
    ts.isPropertyAccessExpression(callee) && callee.name.text === "randomUUID" && ts.isIdentifier(callee.expression) && (await knownGlobal(prog, callee.expression, "crypto"))
  const imported =
    ts.isIdentifier(callee) &&
    ((await prog.symbolOf(callee))?.declarations ?? []).some(
      (decl) =>
        ts.isImportSpecifier(decl) &&
        ts.isImportDeclaration(decl.parent.parent.parent) &&
        ts.isStringLiteral(decl.parent.parent.parent.moduleSpecifier) &&
        (decl.parent.parent.parent.moduleSpecifier.text === "nanoid" ||
          decl.parent.parent.parent.moduleSpecifier.text === "uuid" ||
          ((decl.parent.parent.parent.moduleSpecifier.text === "node:crypto" || decl.parent.parent.parent.moduleSpecifier.text === "crypto") &&
            (decl.propertyName ?? decl.name).text === "randomUUID"))
    )
  if (!cryptoMethod && !imported) return "unknown"
  const owner = owningFunction(prog, expr)
  return owner === sender ? "fresh" : owner === undefined ? "module" : "unknown"
}

const straightline = (prog: DataflowProgram, point: TsNode, scope: Scope): boolean => {
  const { ts } = prog
  const plain = (s: import("../../../lang/ts").Statement): boolean =>
    ts.isVariableStatement(s) ||
    ts.isExpressionStatement(s) ||
    ts.isFunctionDeclaration(s) ||
    ts.isTypeAliasDeclaration(s) ||
    ts.isInterfaceDeclaration(s) ||
    ts.isEmptyStatement(s)
  for (let node = point; node.parent && node.parent !== scope; node = node.parent) {
    const parent = node.parent
    if (
      ts.isConditionalExpression(parent) ||
      ts.isIfStatement(parent) ||
      ts.isSwitchStatement(parent) ||
      ts.isForStatement(parent) ||
      ts.isForOfStatement(parent) ||
      ts.isForInStatement(parent) ||
      ts.isWhileStatement(parent) ||
      ts.isDoStatement(parent)
    )
      return false
    if (ts.isBlock(parent) && !parent.statements.slice(0, parent.statements.indexOf(node as import("../../../lang/ts").Statement)).every(plain)) return false
  }
  return true
}

const fetchOptions = async (prog: DataflowProgram, call: Call): Promise<Map<string, Property> | undefined> => {
  const endpoint = call.arguments[0] && (await resolveConst(prog, call.arguments[0]))
  const callee = await resolveConst(prog, call.expression)
  return endpoint &&
    prog.ts.isStringLiteral(endpoint) &&
    CHECKOUT_ENDPOINT.test(endpoint.text) &&
    prog.ts.isIdentifier(callee) &&
    (await knownGlobal(prog, callee, "fetch")) &&
    call.arguments[1]
    ? await objectFields(prog, call.arguments[1])
    : undefined
}

const payloadFields = async (prog: DataflowProgram, body: Property): Promise<Map<string, Property> | undefined> => {
  const expr = await resolveConst(prog, propValue(prog, body))
  const { ts } = prog
  if (
    !ts.isCallExpression(expr) ||
    !ts.isPropertyAccessExpression(expr.expression) ||
    expr.expression.name.text !== "stringify" ||
    !ts.isIdentifier(expr.expression.expression) ||
    !(await knownGlobal(prog, expr.expression.expression, "JSON")) ||
    expr.arguments.length !== 1
  )
    return undefined
  return await objectFields(prog, expr.arguments[0]!)
}

/** Verify pricing, posted totals, merge commutativity, and undo on values lowered from TypeScript. */
export const verifyFinancialBmc = async (input: FinancialBmcInput): Promise<FinancialBmcReport> => {
  const fileName = input.fileName ?? "checkout.tsx"
  const findings: FinancialBmcFinding[] = []
  const incomplete: ReceiptFinding[] = []
  const receipts: EngineReceipt[] = []
  let smt = false
  let modelChecked = false
  const problem = (code: FinancialBmcFindingCode, line: number, message: string): void => {
    incomplete.push(missingSystemEvidence(fileName, line, code, message))
  }
  const report = (): FinancialBmcReport => ({
    ok: findings.every((f) => f.severity !== "error"),
    checked: smt || modelChecked,
    proofLevel: modelChecked ? "bounded-model-checked" : smt ? "smt-proved" : "unverified",
    findings,
    incomplete,
    receipts,
    trustBoundary: TRUST_BOUNDARY,
  })
  const ts = await loadTypeScript()
  if (!ts) {
    for (const code of CODES) problem(code, 1, "TypeScript source parser is unavailable.")
    return report()
  }
  const program = await createDataflowProgram(ts, [{ path: fileName, code: input.source }])
  const sf = program.getSourceFile(fileName)
  if (!sf) return report()
  const functions: { name: string; fn: FinancialFunction }[] = []
  const displays: Expr[] = []
  const calls: Call[] = []
  const visit = async (node: TsNode): Promise<void> => {
    if ((ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node)) && node.name && ts.isIdentifier(node.name)) functions.push({ name: node.name.text, fn: node })
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer) {
      if (ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer)) functions.push({ name: node.name.text, fn: node.initializer })
      else if (PRICE_VAR.test(node.name.text) && (MONEY_CONTEXT.test(node.name.text) || MONEY_CONTEXT.test(owningFunction(program, node)?.getText(sf) ?? ""))) {
        const rounding = await checkRoundingWitness(program, node.initializer)
        if (rounding.applicable) {
          const line = lineOf(sf, node)
          if (!straightline(program, node, owningFunction(program, node))) {
            problem("financial-float-arithmetic", line, `Cannot derive feasible input paths to monetary calculation ${node.name.text}.`)
          } else if (rounding.witness) {
            modelChecked = true
            findings.push({
              code: "financial-float-arithmetic",
              severity: "warning",
              level: "bounded-model-checked",
              line,
              subject: node.name.text,
              message: `Binary64 evaluation of '${node.name.text}' disagrees with exact decimal arithmetic.`,
              counterexample: rounding.witness,
            })
          } else if (rounding.complete) modelChecked = true
          else problem("financial-float-arithmetic", line, `Bounded decimal comparison did not establish exact rounding for '${node.name.text}' on all inputs.`)
        }
      }
    }
    if (ts.isJsxExpression(node) && node.expression && ts.isJsxElement(node.parent)) displays.push(node.expression)
    if (ts.isCallExpression(node)) calls.push(node)
    await forEachChildAsync(node, visit)
  }
  await visit(sf)
  const solve = async (
    code: FinancialBmcFindingCode,
    node: TsNode,
    subject: string,
    message: string,
    model: ReturnType<typeof createFinancialModel>,
    violation: string | undefined,
    sampleFirst = false
  ): Promise<void> => {
    const line = lineOf(sf, node)
    if (violation === undefined || violation.length > 250_000) {
      problem(code, line, `Cannot lower all expressions, bindings, and return paths for '${subject}'.`)
      return
    }
    const query = (restrictions: readonly string[]) =>
      ["(set-logic ALL)", ...model.declarations(), `(assert (and ${violation} ${restrictions.join(" ")}))`, "(check-sat)", "(get-model)"].join("\n")
    const invoke = (conditions: readonly string[]) =>
      runZ3Smt2(query(conditions), {
        logic: "ALL",
        ruleId: `deep/systems/${code}`,
        z3Path: input.z3Path,
        timeoutMs: input.timeoutMs,
        skipVacuityCheck: !model.hasInput(),
        ...(input.cache ? { cache: input.cache } : {}),
        ...(input.signal ? { signal: input.signal } : {}),
      })
    const samples = sampleFirst ? model.numericSamples() : []
    const restricted = samples.length > 0 ? await invoke(samples) : undefined
    const res = restricted?.status === "sat" || restricted?.status === "unavailable" ? restricted : await invoke([])
    if (res.receipt) receipts.push(res.receipt)
    if (res.status === "sat" || res.status === "unsat") smt = true
    else problem(code, line, `Solver could not decide '${subject}' (${res.status}${res.reason ? `: ${res.reason}` : ""}).`)
    if (res.status === "sat") {
      const counterexample = model.modelText(res.model)
      if (!counterexample && model.hasInput()) {
        problem(code, line, `Cannot decode the input model for '${subject}'.`)
        return
      }
      findings.push({
        code,
        severity: "error",
        level: "smt-proved",
        line,
        subject,
        message,
        counterexample: counterexample ?? "No input assignments; the violation follows from the literal values.",
      })
    }
  }

  for (const { name, fn } of functions) {
    if (!fn.body) continue
    if (
      PRICE_FN.test(name) &&
      (!ts.isBlock(fn.body) || !fn.body.statements.some((stmt) => ts.isReturnStatement(stmt) && stmt.expression && ts.isJsxElement(unwrapExpr(ts, stmt.expression))))
    ) {
      const model = createFinancialModel(program)
      const args = await model.params(fn)
      const v = args && (await model.fnValue(fn, args))
      if (v && v.sort !== "number" && v.sort !== "bigint") continue
      const bad = v?.sort === "number" ? `(fp.lt ${v.term} ${ZERO})` : v?.sort === "bigint" ? `(< ${v.term} 0)` : undefined
      await solve("financial-negative-total", fn, name, `Pricing function '${name}' can return a negative amount.`, model, bad, true)
    }
    if (/merge/i.test(name) && fn.parameters.length === 2) {
      const model = createFinancialModel(program)
      const args = await model.params(fn)
      const ab = args && (await model.fnValue(fn, args))
      const ba = args && (await model.fnValue(fn, [...args].reverse()))
      const equals = ab && ba ? dataEquals(ab, ba) : undefined
      await solve(
        "crdt-merge-non-commutative",
        fn,
        name,
        `Merge '${name}' can return different state when the replicas are swapped.`,
        model,
        equals && `(not ${equals})`,
        equals !== "true"
      )
    }
  }
  const doAction = functions.find(({ name }) => /^(?:doAction|apply|applyDelta)$/.test(name))
  const undo = functions.find(({ name }) => /^(?:undo|undoAction)$/.test(name))
  if (doAction && undo) {
    const model = createFinancialModel(program)
    const args = await model.params(doAction.fn)
    const applied = args && (await model.fnValue(doAction.fn, args))
    const reversed = args && applied && (await model.fnValue(undo.fn, [applied, ...args.slice(1, undo.fn.parameters.length)]))
    const equal = reversed && args?.[0] ? dataEquals(reversed, args[0]) : undefined
    await solve(
      "reducer-lossy-undo",
      doAction.fn,
      "undo(do(s, a))",
      `Undo '${undo.name}' does not restore state returned by reversing '${doAction.name}'.`,
      model,
      equal && `(not ${equal})`,
      true
    )
  }
  for (const call of calls) {
    const options = await fetchOptions(program, call)
    if (!options) continue
    const sender = owningFunction(program, call)
    const headers = options.get("headers")
    const entries = headers && (await objectFields(program, propValue(program, headers)))
    const key = entries && [...entries].find(([name]) => KEY_NAME.test(name))
    if (key) {
      const stability = await stableKey(program, propValue(program, key[1]), sender)
      const line = lineOf(sf, key[1])
      if (stability === "caller")
        problem("checkout-non-stable-idempotency-key", line, "The caller supplies the transmitted idempotency key; reuse across retries is outside this source model.")
      else if (stability === "unknown" || !straightline(program, call, sender))
        problem("checkout-non-stable-idempotency-key", line, "Cannot lower the transmitted idempotency key and request reachability across two submit attempts.")
      else {
        modelChecked = true
        const keys = [1, 2].map((attempt) => (stability === "fresh" ? attempt : 0))
        if (keys[0] !== keys[1])
          findings.push({
            code: "checkout-non-stable-idempotency-key",
            severity: "error",
            level: "bounded-model-checked",
            line,
            subject: key[0],
            message: "The transmitted idempotency key can change on a retry of the same submit operation.",
            counterexample: `First request sends generated key #${keys[0]}; retry sends generated key #${keys[1]}.`,
          })
      }
    }
    const body = options.get("body")
    const payload = body && (await payloadFields(program, body))
    for (const [name, property] of payload ?? []) {
      if (!PAYLOAD_TOTAL.test(name)) continue
      for (const display of displays) {
        if (!ancestorScope(program, sender, owningFunction(program, display))) continue
        const model = createFinancialModel(program)
        const ui = await model.lower(display)
        const dto = ts.isShorthandPropertyAssignment(property) ? await model.shorthand(property, new Map()) : await model.lower(property.initializer)
        if (ui?.sort !== "number" || dto?.sort !== "number") continue
        const uiArgs = new Set(ui.term.match(/input_[\w]+/g))
        const dtoArgs = new Set(dto.term.match(/input_[\w]+/g))
        if (uiArgs.size !== dtoArgs.size || [...uiArgs].some((arg) => !dtoArgs.has(arg))) continue
        if (!straightline(program, call, sender) || !straightline(program, display, owningFunction(program, display))) {
          problem("financial-display-payload-toctou", lineOf(sf, property), "Cannot establish that the compared amount is displayed and posted on a feasible checkout path.")
          continue
        }
        const finite = (v: string): string => `(and (not (fp.isNaN ${v})) (not (fp.isInfinite ${v})))`
        const violation = `(and ${finite(ui.term)} ${finite(dto.term)} (not (fp.eq ${ui.term} ${dto.term})))`
        await solve(
          "financial-display-payload-toctou",
          property,
          name,
          `Displayed amount and posted '${name}' can differ on the same checkout input.`,
          model,
          violation,
          ui.term !== dto.term
        )
      }
    }
  }
  return report()
}

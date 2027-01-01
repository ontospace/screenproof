// Key-expression Z3 2-safety SMT lowering, witness formatting, and nullability helpers for identity-leak checks.
import type { ProofLevel } from "../../../receipt"
import { fastCalleeName, type ReactTreeDeepFinding } from "./index"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

export interface PropSeededHook {
  readonly hook: "useState" | "useReducer" | "useRef"
  readonly stateVar: string
  readonly initExpr: string
  readonly propDeps: readonly string[]
  readonly resetByEffect: boolean
  readonly line: number
}
export interface ChildCallSite {
  readonly childComp: string
  readonly file: string
  readonly line: number
  readonly keyVars: ReadonlySet<string>
  readonly hasKey: boolean
  readonly keyText?: string
  readonly keyExpr?: TsExpression
  readonly passedProps: ReadonlyMap<string, readonly string[]>
}
export interface CompIdentityInfo {
  readonly name: string
  readonly file: string
  readonly line: number
  readonly props: ReadonlySet<string>
  readonly routeParams: ReadonlySet<string>
  readonly identityLocalVars: ReadonlySet<string>
  readonly seededHooks: readonly PropSeededHook[]
  readonly childSites: readonly ChildCallSite[]
}
export interface KeySiteStep {
  readonly site: ChildCallSite
  readonly names: readonly string[]
}
export interface IdentityObligation {
  readonly comp: CompIdentityInfo
  readonly hook: PropSeededHook
  readonly primaryId: string
  readonly path: readonly string[]
  readonly targetFile: string
  readonly targetLine: number
  readonly fallbackKeyed: boolean
  readonly smt2: string
  readonly logic: "QF_LIA" | "QF_NIA" | "QF_UFLIA" | "QF_UFNIA"
}

const NON_IDENTITY_SUFFIX_RE =
  /(?:Color|Style|Opacity|Width|Height|Size|Index|Offset|Count|State|Target|Label|Title|Text|Icon|Class|ClassName|Visible|Open|Enabled|Disabled|Loading|Pending|Error|Focus|Focused|Hovered|Pressed)$/
export { lineOf } from "../../ast-utils"
const INJECTIVE_KEY_CALLS = new Set(["String", "Number", "encodeURIComponent", "encodeURI"])
export const isComponentName = (name: string): boolean => /^[A-Z][A-Za-z0-9_]*$/.test(name)
export const isIdentityName = (name: string): boolean =>
  name !== "key" && !NON_IDENTITY_SUFFIX_RE.test(name) && /^(?:id|selected[A-Z]\w*|active[A-Z]\w*|current[A-Z]\w*|.*Id|.*Key)$/.test(name)
const isBoolCompareOp = (ts: TsModule, k: import("typescript").SyntaxKind): boolean =>
  k === ts.SyntaxKind.EqualsEqualsEqualsToken ||
  k === ts.SyntaxKind.ExclamationEqualsEqualsToken ||
  k === ts.SyntaxKind.EqualsEqualsToken ||
  k === ts.SyntaxKind.ExclamationEqualsToken
export const isBooleanSeedExpr = (ts: TsModule, e: TsExpression): boolean =>
  (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) ||
  (ts.isCallExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === "Boolean") ||
  (ts.isBinaryExpression(e) && isBoolCompareOp(ts, e.operatorToken.kind))
const isFnNode = (ts: TsModule, n: TsNode): boolean => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)

export const collectRenderSyncedSetters = (ts: TsModule, body: TsNode): Set<string> => {
  const synced = new Set<string>()
  const visit = (n: TsNode, inIf: boolean): void => {
    if (n !== body && isFnNode(ts, n)) return
    if (inIf && ts.isCallExpression(n) && ts.isIdentifier(n.expression)) synced.add(n.expression.text)
    ts.forEachChild(n, (c) => visit(c, inIf || ts.isIfStatement(n)))
  }
  visit(body, false)
  return synced
}
export const collectIdents = (ts: TsModule, node: TsNode): string[] => {
  const out: string[] = []
  const visit = (n: TsNode): void => {
    if (ts.isIdentifier(n) && !(ts.isPropertyAccessExpression(n.parent) && n.parent.name === n)) out.push(n.text)
    ts.forEachChild(n, visit)
  }
  visit(node)
  return out
}
export const extractTypeNullability = (ts: TsModule, sf: TsSourceFile): ReadonlyMap<string, boolean> => {
  const map = new Map<string, boolean>()
  const isNullableType = (t: import("typescript").TypeNode | undefined): boolean =>
    t !== undefined && (t.kind === ts.SyntaxKind.UndefinedKeyword || t.kind === ts.SyntaxKind.NullKeyword || (ts.isUnionTypeNode(t) && t.types.some(isNullableType)))
  const visit = (n: TsNode): void => {
    if (ts.isInterfaceDeclaration(n) || ts.isTypeLiteralNode(n)) {
      for (const m of n.members) {
        if (!ts.isPropertySignature(m) || !m.name) continue
        const p = m.name.getText(sf)
        if (m.questionToken !== undefined || isNullableType(m.type)) map.set(p, true)
        else if (!map.has(p)) map.set(p, false)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return map
}
export const isExprNullable = (
  ts: TsModule,
  sf: TsSourceFile,
  expr: TsExpression,
  nullableState: ReadonlySet<string>,
  nullableProps: ReadonlyMap<string, boolean>
): string | undefined => {
  const e = ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) ? expr.expression : expr
  if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e) || ts.isNumericLiteral(e)) return undefined
  if (ts.isBinaryExpression(e)) {
    if (e.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || e.operatorToken.kind === ts.SyntaxKind.BarBarToken)
      return isExprNullable(ts, sf, e.right, nullableState, nullableProps)
    if (e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) return `${e.getText(sf).trim()} can short-circuit to falsy/undefined`
  }
  if (ts.isCallExpression(e) && e.expression.getText(sf) === "String") return undefined
  if (ts.isConditionalExpression(e)) return isExprNullable(ts, sf, e.whenTrue, nullableState, nullableProps) ?? isExprNullable(ts, sf, e.whenFalse, nullableState, nullableProps)
  if (e.kind === ts.SyntaxKind.UndefinedKeyword || e.kind === ts.SyntaxKind.NullKeyword) return `literal ${e.getText(sf)}`
  if (ts.isPropertyAccessChain(e) || ts.isElementAccessChain(e) || (ts.isPropertyAccessExpression(e) && e.questionDotToken !== undefined))
    return `optional chain "${e.getText(sf).trim()}" may evaluate to undefined`
  if (ts.isPropertyAccessExpression(e)) {
    if (e.getText(sf).includes("?.")) return `optional chain "${e.getText(sf).trim()}" may evaluate to undefined`
    if (nullableProps.get(e.name.text) === true) return `property "${e.getText(sf).trim()}" is optional/nullable`
  }
  if (ts.isIdentifier(e)) {
    if (nullableState.has(e.text)) return `state "${e.text}" may be undefined/null`
    if (nullableProps.get(e.text) === true) return `prop "${e.text}" is optional/nullable`
  }
  return undefined
}

const strHash = (s: string): number => {
  let h = 2166136261
  for (let i = 0; i < s.length; i += 1) h = Math.imul(h ^ s.charCodeAt(i), 16777619)
  return ((h >>> 0) % 100_000) + 1
}
const safeSmtIdent = (raw: string): string => {
  const c = raw.replace(/[^A-Za-z0-9_]/g, "_")
  return c.length > 0 && !/^\d/.test(c) ? c : `v_${c}`
}

interface KeyLoweringCtx {
  readonly ts: TsModule
  readonly envConsts: Set<string>
  readonly ufDecls: Map<string, number>
  usesUf: boolean
  usesNia: boolean
}
const lowerKeyExprToSmtTerms = (expr: TsExpression | undefined, idNames: ReadonlySet<string>, ctx: KeyLoweringCtx): string[] => {
  const { ts } = ctx
  if (expr === undefined) return ["0"]
  const e = ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr) ? expr.expression : expr
  if (ts.isNumericLiteral(e)) return [Number.isFinite(Number(e.text)) ? String(Math.trunc(Number(e.text))) : String(strHash(e.text))]
  if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return [String(strHash(e.text))]
  if (e.kind === ts.SyntaxKind.TrueKeyword) return ["1"]
  if (e.kind === ts.SyntaxKind.FalseKeyword || e.kind === ts.SyntaxKind.NullKeyword || e.kind === ts.SyntaxKind.UndefinedKeyword) return ["0"]
  if (ts.isIdentifier(e)) {
    if (idNames.has(e.text)) return ["id"]
    const c = `env_${safeSmtIdent(e.text)}`
    ctx.envConsts.add(c)
    return [c]
  }
  if (ts.isPropertyAccessExpression(e)) {
    if (ts.isIdentifier(e.expression) && (idNames.has(e.expression.text) || (e.name.text === "id" && idNames.has(`${e.expression.text}.id`)))) return ["id"]
    const c = `env_${safeSmtIdent(`${e.expression.getText()}_${e.name.text}`)}`
    ctx.envConsts.add(c)
    return [c]
  }
  if (ts.isTemplateExpression(e)) {
    const terms = e.templateSpans.flatMap((sp) => lowerKeyExprToSmtTerms(sp.expression, idNames, ctx))
    return terms.length > 0 ? terms : [String(strHash(e.head.text))]
  }
  if (ts.isCallExpression(e)) {
    if (ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "toString" && e.arguments.length === 0)
      return lowerKeyExprToSmtTerms(e.expression.expression, idNames, ctx)
    const cname = fastCalleeName(ts, e.expression)
    if (INJECTIVE_KEY_CALLS.has(cname) && e.arguments[0] !== undefined) return lowerKeyExprToSmtTerms(e.arguments[0], idNames, ctx)
    const args = e.arguments.map((a) => lowerKeyExprToSmtTerms(a, idNames, ctx)[0] ?? "0")
    const uf = `uf_${safeSmtIdent(cname || "fn")}`
    ctx.ufDecls.set(uf, args.length)
    ctx.usesUf = true
    return [args.length > 0 ? `(${uf} ${args.join(" ")})` : uf]
  }
  if (ts.isBinaryExpression(e)) {
    const [l, r, k] = [lowerKeyExprToSmtTerms(e.left, idNames, ctx)[0] ?? "0", lowerKeyExprToSmtTerms(e.right, idNames, ctx)[0] ?? "0", e.operatorToken.kind]
    if (k === ts.SyntaxKind.PlusToken) return ts.isStringLiteral(e.left) ? [r] : ts.isStringLiteral(e.right) ? [l] : [`(+ ${l} ${r})`]
    if (k === ts.SyntaxKind.MinusToken) return [`(- ${l} ${r})`]
    if (k === ts.SyntaxKind.AsteriskToken) {
      if (!/^-?\d+$/.test(l) && !/^-?\d+$/.test(r)) ctx.usesNia = true
      return [`(* ${l} ${r})`]
    }
    if (k === ts.SyntaxKind.PercentToken) {
      if (/^[1-9]\d*$/.test(r)) return [`(mod ${l} ${r})`]
      ctx.usesNia = true
      return [`(mod ${l} (ite (= ${r} 0) 1 ${r}))`]
    }
    if (k === ts.SyntaxKind.SlashToken) {
      if (/^[1-9]\d*$/.test(r)) return [`(div ${l} ${r})`]
      ctx.usesNia = true
      return [`(div ${l} (ite (= ${r} 0) 1 ${r}))`]
    }
    if (k === ts.SyntaxKind.QuestionQuestionToken || k === ts.SyntaxKind.BarBarToken) return [l]
  }
  if (ts.isConditionalExpression(e)) {
    ctx.envConsts.add("env_cond")
    return [`(ite (> env_cond 0) ${lowerKeyExprToSmtTerms(e.whenTrue, idNames, ctx)[0] ?? "0"} ${lowerKeyExprToSmtTerms(e.whenFalse, idNames, ctx)[0] ?? "0"})`]
  }
  ctx.envConsts.add("env_opaque")
  return ["env_opaque"]
}

export const buildIdentity2SafetySmt = (ts: TsModule, steps: readonly KeySiteStep[]): { readonly smt2: string; readonly logic: "QF_LIA" | "QF_NIA" | "QF_UFLIA" | "QF_UFNIA" } => {
  const ctx: KeyLoweringCtx = { ts, envConsts: new Set(), ufDecls: new Map(), usesUf: false, usesNia: false }
  const defs: string[] = []
  const eqs: string[] = []
  let idx = 0
  for (const st of steps) {
    const idNames = new Set(st.names)
    for (const term of st.site.hasKey ? lowerKeyExprToSmtTerms(st.site.keyExpr, idNames, ctx) : ["0"]) {
      const fn = `keyAt_${idx++}`
      defs.push(`(define-fun ${fn} ((id Int)) Int ${term})`)
      eqs.push(`(= (${fn} userA) (${fn} userB))`)
    }
  }
  if (eqs.length === 0) {
    defs.push("(define-fun keyAt_0 ((id Int)) Int 0)")
    eqs.push("(= (keyAt_0 userA) (keyAt_0 userB))")
  }
  const logic = ctx.usesUf ? (ctx.usesNia ? "QF_UFNIA" : "QF_UFLIA") : ctx.usesNia ? "QF_NIA" : "QF_LIA"
  const ufLines = [...ctx.ufDecls.entries()].map(([u, arity]) =>
    arity === 0 ? `(declare-const ${u} Int)` : `(declare-fun ${u} (${Array.from({ length: arity }, () => "Int").join(" ")}) Int)`
  )
  return {
    logic,
    smt2: [
      `(set-logic ${logic})`,
      "(declare-const userA Int)",
      "(declare-const userB Int)",
      ...[...ctx.envConsts].map((c) => `(declare-const ${c} Int)`),
      ...ufLines,
      ...defs,
      "(assert (not (= userA userB)))",
      `(assert ${eqs.length === 1 ? eqs[0]! : `(and ${eqs.join(" ")})`})`,
      "(check-sat)",
      "(get-model)",
    ].join("\n"),
  }
}

const parseSmtInt = (model: string | undefined, name: string): number | undefined => {
  if (model === undefined) return undefined
  const m = new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+Int\\s+(?:\\(-\\s*(\\d+)\\)|(-?\\d+))\\)`).exec(model)
  return m === null ? undefined : m[1] !== undefined ? -Number(m[1]) : Number(m[2])
}

export const makeLeakFinding = (ob: IdentityObligation, level: ProofLevel, model?: string): ReactTreeDeepFinding => {
  const [a, b] = [parseSmtInt(model, "userA"), parseSmtInt(model, "userB")]
  const pairDesc = a !== undefined && b !== undefined ? `userA=${a} (e.g. "alice") and userB=${b} (e.g. "bob")` : `${ob.primaryId}="alice" and ${ob.primaryId}="bob"`
  const [first, second] = pairDesc.split(" and ")
  return {
    code: "identity-leak-missing-key",
    severity: "error",
    check: "identity-leak",
    component: ob.comp.name,
    file: ob.targetFile,
    line: ob.targetLine,
    level,
    message: `Missing key={${ob.primaryId}} along [${ob.path.join(" -> ")}]: ${ob.comp.name}.${ob.hook.hook}(${ob.hook.initExpr}) retains stale "${ob.hook.stateVar}" state across identity changes.`,
    counterexample: `Identity collision witness: ${pairDesc} produce the same fiber key along [${ob.path.join(" -> ")}], so React reuses the fiber and retains stale "${ob.hook.stateVar}" state (add key={${ob.primaryId}} at ${ob.targetFile}:${ob.targetLine}).`,
    witness: [
      `Mount(${first}): ${ob.comp.name} initializes "${ob.hook.stateVar}" via ${ob.hook.hook}(${ob.hook.initExpr})`,
      `User edits "${ob.hook.stateVar}" inside ${ob.comp.name}`,
      `Switch identity to ${second} along ${ob.path.join(" -> ")}`,
      `All fiber keys along the path match -> React reuses the fiber and leaks stale state`,
      `Fix: add key={${ob.primaryId}} on <${ob.comp.name} ... /> at ${ob.targetFile}:${ob.targetLine}`,
    ],
  }
}

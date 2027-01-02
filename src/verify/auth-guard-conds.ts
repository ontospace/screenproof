// Auth facts, lattice operations, and type-directed branch-condition implication for the auth-guard dominance analysis.
import { everyAsync, filterAsync } from "../lang/ts/async"
import type * as tsModule from "../lang/ts"
import { unwrapExpr, type TsExpression, type TsNode } from "./ast-utils"
import type { DataflowProgram } from "./ts-dataflow"

export type AuthSourceKind = "known" | "unknown" | "non-auth"
export interface AuthCallInfo {
  readonly kind: AuthSourceKind
  readonly throwing: boolean
  readonly labels: readonly string[]
}

/** Auth level: 0 = no auth on some path, 1 = only unrecognized sources, 2 = known auth on every path. */
export interface AuthImpl {
  readonly level: number
  readonly labels: readonly string[]
}
export interface SymAuth extends AuthImpl {
  readonly origins: readonly string[]
}
export interface AuthSnapshot extends AuthImpl {
  readonly syms: ReadonlyMap<string, SymAuth>
}
export interface AuthFact extends AuthSnapshot {
  readonly dead: boolean
  readonly tryLow: AuthSnapshot | undefined
}

export const NO_AUTH: AuthImpl = { level: 0, labels: [] }
export const IMPOSSIBLE: AuthImpl = { level: 2, labels: [] }
export const INITIAL_AUTH_FACT: AuthFact = { dead: false, level: 0, labels: [], syms: new Map(), tryLow: undefined }

const uniq = (xs: readonly string[]): string[] => [...new Set(xs)].sort()
export const kindLevel = (kind: AuthSourceKind): number => (kind === "known" ? 2 : kind === "unknown" ? 1 : 0)
export const implOf = (info: AuthCallInfo): AuthImpl => ({ level: kindLevel(info.kind), labels: info.kind === "unknown" ? uniq(info.labels) : [] })

export const minImpl = (a: AuthImpl, b: AuthImpl): AuthImpl =>
  a.level < b.level ? a : b.level < a.level ? b : { level: a.level, labels: a.level === 1 ? uniq([...a.labels, ...b.labels]) : [] }
export const maxImpl = (a: AuthImpl, b: AuthImpl): AuthImpl =>
  a.level > b.level ? a : b.level > a.level ? b : { level: a.level, labels: a.level === 1 ? uniq([...a.labels, ...b.labels]) : [] }

const meetSyms = (a: ReadonlyMap<string, SymAuth>, b: ReadonlyMap<string, SymAuth>): Map<string, SymAuth> => {
  const out = new Map<string, SymAuth>()
  for (const [k, v] of a) {
    const w = b.get(k)
    if (w !== undefined) out.set(k, { ...minImpl(v, w), origins: uniq([...v.origins, ...w.origins]) })
  }
  return out
}
export const meetSnapshot = (a: AuthSnapshot, b: AuthSnapshot): AuthSnapshot => ({ ...minImpl(a, b), syms: meetSyms(a.syms, b.syms) })
const snapshotOf = (f: AuthFact): AuthSnapshot => ({ level: f.level, labels: f.labels, syms: f.syms })

/** Lattice meet over paths; a dead (terminated) path is the identity. */
export const joinAuthFacts = (a: AuthFact, b: AuthFact): AuthFact => {
  if (a.dead !== b.dead) return a.dead ? b : a
  const low = a.tryLow !== undefined && b.tryLow !== undefined ? meetSnapshot(a.tryLow, b.tryLow) : (a.tryLow ?? b.tryLow)
  return { ...meetSnapshot(a, b), dead: a.dead, tryLow: low }
}

const implEq = (a: AuthImpl, b: AuthImpl): boolean => a.level === b.level && a.labels.join("\0") === b.labels.join("\0")
const snapEq = (a: AuthSnapshot, b: AuthSnapshot): boolean => {
  if (!implEq(a, b) || a.syms.size !== b.syms.size) return false
  for (const [k, v] of a.syms) {
    const w = b.syms.get(k)
    if (w === undefined || !implEq(v, w) || v.origins.join("\0") !== w.origins.join("\0")) return false
  }
  return true
}
export const authFactsEqual = (a: AuthFact, b: AuthFact): boolean =>
  a.dead === b.dead && snapEq(a, b) && (a.tryLow === undefined ? b.tryLow === undefined : b.tryLow !== undefined && snapEq(a.tryLow, b.tryLow))

/** Raise the path auth level after a dominating guard. */
export const raiseAuth = (f: AuthFact, imp: AuthImpl): AuthFact => {
  const next = maxImpl(f, imp)
  return next.level === f.level && next.labels === f.labels ? f : { ...f, level: next.level, labels: next.labels }
}

/** Record the pre-op state as a possible throw point when inside a `try`, or reset it outside. */
export const noteThrowPoint = (f: AuthFact, inTry: boolean): AuthFact =>
  inTry ? { ...f, tryLow: f.tryLow === undefined ? snapshotOf(f) : meetSnapshot(f.tryLow, snapshotOf(f)) } : f.tryLow === undefined ? f : { ...f, tryLow: undefined }

/** State entering a `catch` handler: the meet of every throw point inside the protected region. */
export const catchEntryFact = (f: AuthFact): AuthFact => {
  const low = f.tryLow === undefined ? snapshotOf(f) : meetSnapshot(f.tryLow, snapshotOf(f))
  return { ...low, dead: false, tryLow: f.tryLow }
}

type LitInfo = { readonly kind: "null" | "undefined" | "bool" | "str" | "num"; readonly value: string }

const literalOf = (prog: DataflowProgram, raw: TsExpression): LitInfo | undefined => {
  const { ts } = prog
  const e = unwrapExpr(ts, raw)
  if (e.kind === ts.SyntaxKind.NullKeyword) return { kind: "null", value: "null" }
  if (ts.isIdentifier(e) && e.text === "undefined") return { kind: "undefined", value: "undefined" }
  if (ts.isVoidExpression(e)) return { kind: "undefined", value: "undefined" }
  if (e.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: "true" }
  if (e.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: "false" }
  if (ts.isStringLiteralLike(e)) return { kind: "str", value: e.text }
  if (ts.isNumericLiteral(e)) return { kind: "num", value: String(Number(e.text)) }
  return undefined
}

const isLitTruthy = (l: LitInfo): boolean =>
  l.kind === "bool" ? l.value === "true" : l.kind === "str" ? l.value.length > 0 : l.kind === "num" ? l.value !== "0" && l.value !== "NaN" : false

const typeMembers = (t: tsModule.Type): readonly tsModule.Type[] => (t.isUnion() ? t.types : [t])

const memberMatches = async (prog: DataflowProgram, m: tsModule.Type, l: LitInfo): Promise<boolean> => {
  const { ts } = prog
  if (l.kind === "null") return (m.flags & ts.TypeFlags.Null) !== 0
  if (l.kind === "undefined") return (m.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Void)) !== 0
  if (l.kind === "bool") return (m.flags & ts.TypeFlags.BooleanLiteral) !== 0 && (await prog.checker.typeToString(m)) === l.value
  if (l.kind === "str") return m.isStringLiteral() && m.value === l.value
  return m.isNumberLiteral() && String(m.value) === l.value
}

const isNullishMember = (prog: DataflowProgram, m: tsModule.Type): boolean =>
  (m.flags & (prog.ts.TypeFlags.Null | prog.ts.TypeFlags.Undefined | prog.ts.TypeFlags.Void | prog.ts.TypeFlags.Any | prog.ts.TypeFlags.Unknown)) !== 0

const isTruthyMember = async (prog: DataflowProgram, m: tsModule.Type): Promise<boolean> => {
  const { ts } = prog
  if ((m.flags & (ts.TypeFlags.Object | ts.TypeFlags.NonPrimitive)) !== 0) return true
  if ((m.flags & ts.TypeFlags.BooleanLiteral) !== 0) return (await prog.checker.typeToString(m)) === "true"
  if (m.isStringLiteral()) return m.value.length > 0
  return m.isNumberLiteral() && m.value !== 0
}

type Certainty = "truthy" | "nonnull" | "none"

/** What the checker type of `x` guarantees once the literal `excluded` (if any) is ruled out. */
const certaintyAfterExclusion = async (prog: DataflowProgram, x: TsExpression, excluded: LitInfo | undefined, looseNullish: boolean): Promise<Certainty> => {
  const rest = await filterAsync(typeMembers(await prog.checker.getTypeAtLocation(x)), async (m) => {
    if (looseNullish && (m.flags & (prog.ts.TypeFlags.Null | prog.ts.TypeFlags.Undefined | prog.ts.TypeFlags.Void)) !== 0) return false
    return excluded === undefined || !(await memberMatches(prog, m, excluded))
  })
  if (rest.length === 0 || rest.some((m) => isNullishMember(prog, m))) return "none"
  return (await everyAsync(rest, async (m) => await isTruthyMember(prog, m))) ? "truthy" : "nonnull"
}

export interface CondEnv {
  readonly prog: DataflowProgram
  /** Auth level of a value expression (awaited call, header read, or alias of an auth binding). */
  readonly valueAuth: (expr: TsExpression, fact: AuthFact) => Promise<AuthImpl | undefined>
  readonly symAuth: (node: TsNode, fact: AuthFact) => Promise<SymAuth | undefined>
}

/** Auth implied by `x` being `certainty` (truthy, or non-nullish through a property/optional chain). */
const chainImplies = async (env: CondEnv, x: TsExpression, certainty: Certainty, fact: AuthFact): Promise<AuthImpl> => {
  if (certainty === "none") return NO_AUTH
  const { ts } = env.prog
  let cur = unwrapExpr(ts, x)
  let depth = 0
  for (;;) {
    const direct = ts.isIdentifier(cur) ? await env.symAuth(cur, fact) : await env.valueAuth(cur, fact)
    if (direct !== undefined) return depth > 0 || certainty === "truthy" ? direct : NO_AUTH
    if (ts.isPropertyAccessExpression(cur) || ts.isElementAccessExpression(cur) || ts.isCallExpression(cur)) {
      cur = unwrapExpr(ts, cur.expression)
      depth++
      continue
    }
    return NO_AUTH
  }
}

const EQ_KINDS = (ts: DataflowProgram["ts"]): ReadonlySet<tsModule.SyntaxKind> =>
  new Set([ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.EqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsToken])

const eqImplies = async (env: CondEnv, e: tsModule.BinaryExpression, pol: boolean, fact: AuthFact): Promise<AuthImpl> => {
  const { ts } = env.prog
  const op = e.operatorToken.kind
  const loose = op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken
  const isEq = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken
  const rl = literalOf(env.prog, e.right)
  const ll = rl === undefined ? literalOf(env.prog, e.left) : undefined
  const lit = rl ?? ll
  const x = rl !== undefined ? e.left : e.right
  if (lit === undefined) return NO_AUTH
  const nullishLit = lit.kind === "null" || lit.kind === "undefined"
  if (isEq === pol) {
    if (nullishLit) return NO_AUTH
    return await chainImplies(env, x, !loose && isLitTruthy(lit) ? "truthy" : "nonnull", fact)
  }
  const certainty = loose && nullishLit ? await certaintyAfterExclusion(env.prog, x, undefined, true) : loose ? "none" : await certaintyAfterExclusion(env.prog, x, lit, false)
  return await chainImplies(env, x, certainty, fact)
}

/** Auth implied when `cond` evaluates to `pol`; constant conditions that cannot take `pol` are vacuous. */
export const condImplies = async (env: CondEnv, raw: TsExpression, pol: boolean, fact: AuthFact, visiting = new Set<string>()): Promise<AuthImpl> => {
  const { ts } = env.prog
  const e = unwrapExpr(ts, raw)
  const c = await env.prog.isKnownConstantBool(e)
  if (c !== undefined) return c === pol ? NO_AUTH : IMPOSSIBLE
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return await condImplies(env, e.operand, !pol, fact, visiting)
  if (ts.isBinaryExpression(e)) {
    const k = e.operatorToken.kind
    if (k === ts.SyntaxKind.AmpersandAmpersandToken || k === ts.SyntaxKind.BarBarToken) {
      const l = await condImplies(env, e.left, pol, fact, visiting)
      const r = await condImplies(env, e.right, pol, fact, visiting)
      return (k === ts.SyntaxKind.AmpersandAmpersandToken) === pol ? maxImpl(l, r) : minImpl(l, r)
    }
    return EQ_KINDS(ts).has(k) ? await eqImplies(env, e, pol, fact) : NO_AUTH
  }
  if (ts.isCallExpression(e) && ts.isIdentifier(e.expression) && e.expression.text === "Boolean" && e.arguments.length === 1) {
    return await condImplies(env, e.arguments[0]!, pol, fact, visiting)
  }
  if (ts.isIdentifier(e)) {
    const id = await env.prog.symbolId(e)
    const decl = id !== undefined && !visiting.has(id) ? (await env.prog.symbolOf(e))?.valueDeclaration : undefined
    if (
      id !== undefined &&
      decl !== undefined &&
      ts.isVariableDeclaration(decl) &&
      decl.initializer !== undefined &&
      ts.isVariableDeclarationList(decl.parent) &&
      (decl.parent.flags & ts.NodeFlags.Const) !== 0
    ) {
      const direct = await env.symAuth(e, fact)
      if (direct !== undefined) return pol ? direct : NO_AUTH
      visiting.add(id)
      const derived = await condImplies(env, decl.initializer, pol, fact, visiting)
      visiting.delete(id)
      return derived
    }
  }
  return pol ? await chainImplies(env, e, "truthy", fact) : NO_AUTH
}

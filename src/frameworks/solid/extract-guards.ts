// Guard and update AST extraction helpers for SolidJS effect-cycle symbolic lowering.
import { unwrapExpr, type TsModule, type TsNode } from "../../verify/ast-utils"
import type { ReactiveEdge, ReactiveGuard, ReactiveGuardOp, ReactiveGuardRhs, ReactiveUpdate } from "../../verify/symbolic-reactive"
import { identText, type CallExpr, type EffectEdgeInfo, type EffectWrite, type ExtractCtx, type SolidObligation } from "./extract-helpers"

const solidCycleEdges = new WeakMap<SolidObligation, readonly ReactiveEdge[]>()
const solidEdgeMeta = new WeakMap<EffectWrite, { readonly guard?: readonly ReactiveGuard[]; readonly update?: ReactiveUpdate }>()
const solidPairMeta = new WeakMap<EffectEdgeInfo, { readonly guard?: readonly ReactiveGuard[]; readonly update?: ReactiveUpdate }>()

/** Return extracted symbolic reactive edges (with real guard/update predicates) attached to a Solid effect-cycle obligation. */
export const getSolidCycleEdges = (ob: SolidObligation): readonly ReactiveEdge[] | undefined => solidCycleEdges.get(ob)
export const setSolidCycleEdges = (ob: SolidObligation, edges: readonly ReactiveEdge[]): void => {
  solidCycleEdges.set(ob, edges)
}
export const getSolidEdgeMeta = (w: EffectWrite) => solidEdgeMeta.get(w)
export const setSolidEdgeMeta = (w: EffectWrite, meta: { readonly guard?: readonly ReactiveGuard[]; readonly update?: ReactiveUpdate }): void => {
  solidEdgeMeta.set(w, meta)
}
export const getSolidPairMeta = (e: EffectEdgeInfo) => solidPairMeta.get(e)
export const setSolidPairMeta = (e: EffectEdgeInfo, meta: { readonly guard?: readonly ReactiveGuard[]; readonly update?: ReactiveUpdate }): void => {
  solidPairMeta.set(e, meta)
}

const NEGATE_OP: Readonly<Record<ReactiveGuardOp, ReactiveGuardOp>> = {
  "<": ">=",
  "<=": ">",
  ">": "<=",
  ">=": "<",
  "==": "!=",
  "!=": "==",
  truthy: "falsy",
  falsy: "truthy",
}
const SWAP_OP: Readonly<Record<ReactiveGuardOp, ReactiveGuardOp>> = {
  "<": ">",
  "<=": ">=",
  ">": "<",
  ">=": "<=",
  "==": "==",
  "!=": "!=",
  truthy: "truthy",
  falsy: "falsy",
}

const cmpOpOf = (ts: TsModule, k: number): ReactiveGuardOp | undefined => {
  if (k === ts.SyntaxKind.LessThanToken) return "<"
  if (k === ts.SyntaxKind.LessThanEqualsToken) return "<="
  if (k === ts.SyntaxKind.GreaterThanToken) return ">"
  if (k === ts.SyntaxKind.GreaterThanEqualsToken) return ">="
  if (k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken) return "=="
  if (k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken) return "!="
  return undefined
}

export const collectLocalAliases = (ts: TsModule, root: TsNode, getterSet: ReadonlySet<string>): ReadonlyMap<string, string> => {
  const map = new Map<string, string>()
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const init = unwrapExpr(ts, n.initializer)
      if (ts.isCallExpression(init) && init.arguments.length === 0) {
        const g = identText(ts, unwrapExpr(ts, init.expression))
        if (g !== undefined && getterSet.has(g)) map.set(n.name.text, g)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return map
}

const propPathOf = (ts: TsModule, expr: import("../../lang/ts").Expression): string | undefined => {
  const segs: string[] = []
  let cur = unwrapExpr(ts, expr)
  while (ts.isPropertyAccessExpression(cur)) {
    segs.push(cur.name.text)
    cur = unwrapExpr(ts, cur.expression)
  }
  return ts.isIdentifier(cur) && segs.length > 0 ? `${cur.text}.${segs.reverse().join(".")}` : undefined
}

const resolveSolidAtom = (ctx: ExtractCtx, expr: import("../../lang/ts").Expression, aliases: ReadonlyMap<string, string>): ReactiveGuardRhs | undefined => {
  const u = unwrapExpr(ctx.ts, expr)
  if (ctx.ts.isNumericLiteral(u)) return Number.isInteger(Number(u.text)) ? { kind: "int", value: Number(u.text) } : undefined
  if (ctx.ts.isPrefixUnaryExpression(u) && (u.operator === ctx.ts.SyntaxKind.MinusToken || u.operator === ctx.ts.SyntaxKind.PlusToken)) {
    const inner = unwrapExpr(ctx.ts, u.operand)
    if (ctx.ts.isNumericLiteral(inner) && Number.isInteger(Number(inner.text))) {
      return { kind: "int", value: (u.operator === ctx.ts.SyntaxKind.MinusToken ? -1 : 1) * Number(inner.text) }
    }
  }
  if (u.kind === ctx.ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true }
  if (u.kind === ctx.ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false }
  if (u.kind === ctx.ts.SyntaxKind.NullKeyword || (ctx.ts.isIdentifier(u) && u.text === "undefined")) return { kind: "null" }
  if (ctx.ts.isCallExpression(u) && u.arguments.length === 0) {
    const g = identText(ctx.ts, unwrapExpr(ctx.ts, u.expression))
    if (g !== undefined && ctx.env.getters.has(g)) return { kind: "node", name: g }
  }
  const id = identText(ctx.ts, u)
  const aliased = id !== undefined ? aliases.get(id) : undefined
  if (aliased !== undefined) return { kind: "node", name: aliased }
  const prop = propPathOf(ctx.ts, u)
  if (prop !== undefined) {
    const root = prop.split(".")[0]!
    if (!ctx.env.getters.has(root) && !ctx.env.setterToGetter.has(root)) return { kind: "node", name: prop }
  }
  return undefined
}

const parseCondGuards = (ctx: ExtractCtx, expr: import("../../lang/ts").Expression, neg: boolean, aliases: ReadonlyMap<string, string>, out: ReactiveGuard[]): void => {
  const u = unwrapExpr(ctx.ts, expr)
  if (ctx.ts.isPrefixUnaryExpression(u) && u.operator === ctx.ts.SyntaxKind.ExclamationToken) return parseCondGuards(ctx, u.operand, !neg, aliases, out)
  if (ctx.ts.isBinaryExpression(u)) {
    const k = u.operatorToken.kind
    if ((!neg && k === ctx.ts.SyntaxKind.AmpersandAmpersandToken) || (neg && k === ctx.ts.SyntaxKind.BarBarToken)) {
      parseCondGuards(ctx, u.left, neg, aliases, out)
      return parseCondGuards(ctx, u.right, neg, aliases, out)
    }
    const rawOp = cmpOpOf(ctx.ts, k)
    if (rawOp === undefined) return
    const op = neg ? NEGATE_OP[rawOp] : rawOp
    const l = resolveSolidAtom(ctx, u.left, aliases)
    const r = resolveSolidAtom(ctx, u.right, aliases)
    if (l?.kind === "node" && r !== undefined) out.push({ lhs: l.name, op, rhs: r })
    else if (r?.kind === "node" && l !== undefined) out.push({ lhs: r.name, op: SWAP_OP[op], rhs: l })
    return
  }
  const atom = resolveSolidAtom(ctx, u, aliases)
  if (atom?.kind === "node") out.push({ lhs: atom.name, op: neg ? "falsy" : "truthy" })
}

const stmtAlwaysExits = (ts: TsModule, s: import("../../lang/ts").Statement): boolean => {
  if (ts.isReturnStatement(s) || ts.isThrowStatement(s)) return true
  if (!ts.isBlock(s)) return false
  const last = s.statements[s.statements.length - 1]
  return last !== undefined && stmtAlwaysExits(ts, last)
}

export const extractSolidGuards = (ctx: ExtractCtx, call: CallExpr, root: TsNode, aliases: ReadonlyMap<string, string>): readonly ReactiveGuard[] => {
  const out: ReactiveGuard[] = []
  let child: TsNode = call
  let cur: TsNode | undefined = call.parent
  while (cur !== undefined && cur !== root) {
    if (ctx.ts.isIfStatement(cur)) {
      if (child === cur.thenStatement) parseCondGuards(ctx, cur.expression, false, aliases, out)
      else if (child === cur.elseStatement) parseCondGuards(ctx, cur.expression, true, aliases, out)
    } else if (ctx.ts.isConditionalExpression(cur)) {
      if (child === cur.whenTrue) parseCondGuards(ctx, cur.condition, false, aliases, out)
      else if (child === cur.whenFalse) parseCondGuards(ctx, cur.condition, true, aliases, out)
    } else if (ctx.ts.isBinaryExpression(cur) && child === cur.right) {
      if (cur.operatorToken.kind === ctx.ts.SyntaxKind.AmpersandAmpersandToken) parseCondGuards(ctx, cur.left, false, aliases, out)
      else if (cur.operatorToken.kind === ctx.ts.SyntaxKind.BarBarToken) parseCondGuards(ctx, cur.left, true, aliases, out)
    } else if (ctx.ts.isBlock(cur) && ctx.ts.isStatement(child)) {
      const idx = cur.statements.indexOf(child)
      for (const prev of cur.statements.slice(0, Math.max(0, idx))) {
        if (ctx.ts.isIfStatement(prev) && prev.elseStatement === undefined && stmtAlwaysExits(ctx.ts, prev.thenStatement)) {
          parseCondGuards(ctx, prev.expression, true, aliases, out)
        }
      }
    }
    child = cur
    cur = cur.parent
  }
  return out
}

export const extractSolidUpdate = (ctx: ExtractCtx, call: CallExpr, target: string, aliases: ReadonlyMap<string, string>): ReactiveUpdate | undefined => {
  const arg0 = call.arguments[0]
  if (arg0 === undefined) return undefined
  let e = unwrapExpr(ctx.ts, arg0)
  let selfParam: string | undefined
  if ((ctx.ts.isArrowFunction(e) || ctx.ts.isFunctionExpression(e)) && !ctx.ts.isBlock(e.body)) {
    selfParam = identText(ctx.ts, e.parameters[0]?.name)
    e = unwrapExpr(ctx.ts, e.body)
  }
  const isSelf = (x: import("../../lang/ts").Expression): boolean => {
    const ux = unwrapExpr(ctx.ts, x)
    const id = identText(ctx.ts, ux)
    if (selfParam !== undefined && id === selfParam) return true
    const atom = resolveSolidAtom(ctx, ux, aliases)
    return atom?.kind === "node" && atom.name === target
  }
  const atom = resolveSolidAtom(ctx, e, aliases)
  if (atom !== undefined) {
    if (atom.kind === "int") return { kind: "int-const", value: atom.value }
    if (atom.kind === "bool") return { kind: "bool-const", value: atom.value }
    if (atom.kind === "null") return { kind: "null" }
    return { kind: "node", name: atom.name }
  }
  if (ctx.ts.isPrefixUnaryExpression(e) && e.operator === ctx.ts.SyntaxKind.ExclamationToken && isSelf(e.operand)) return { kind: "bool-not" }
  if (ctx.ts.isBinaryExpression(e) && (e.operatorToken.kind === ctx.ts.SyntaxKind.PlusToken || e.operatorToken.kind === ctx.ts.SyntaxKind.MinusToken)) {
    const r = resolveSolidAtom(ctx, e.right, aliases)
    const l = resolveSolidAtom(ctx, e.left, aliases)
    if (r?.kind === "int" && isSelf(e.left)) return { kind: "int-delta", value: e.operatorToken.kind === ctx.ts.SyntaxKind.PlusToken ? r.value : -r.value }
    if (e.operatorToken.kind === ctx.ts.SyntaxKind.PlusToken && l?.kind === "int" && isSelf(e.right)) return { kind: "int-delta", value: l.value }
  }
  return undefined
}

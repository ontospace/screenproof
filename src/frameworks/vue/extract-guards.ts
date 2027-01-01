// Guard and update AST extraction helpers for Vue 3 watcher cycle symbolic lowering.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode } from "../../verify/ast-utils"
import type { ReactiveGuard, ReactiveGuardOp, ReactiveGuardRhs, ReactiveUpdate } from "../../verify/symbolic-reactive"

export interface WatcherGuardMeta {
  readonly guard?: readonly ReactiveGuard[]
  readonly update?: ReactiveUpdate
}

const VUE_NEG: Readonly<Record<ReactiveGuardOp, ReactiveGuardOp>> = {
  "<": ">=",
  "<=": ">",
  ">": "<=",
  ">=": "<",
  "==": "!=",
  "!=": "==",
  truthy: "falsy",
  falsy: "truthy",
}
const VUE_SWAP: Readonly<Record<ReactiveGuardOp, ReactiveGuardOp>> = {
  "<": ">",
  "<=": ">=",
  ">": "<",
  ">=": "<=",
  "==": "==",
  "!=": "!=",
  truthy: "truthy",
  falsy: "falsy",
}

const vueCmpOp = (ts: TsModule, k: number): ReactiveGuardOp | undefined => {
  if (k === ts.SyntaxKind.LessThanToken) return "<"
  if (k === ts.SyntaxKind.LessThanEqualsToken) return "<="
  if (k === ts.SyntaxKind.GreaterThanToken) return ">"
  if (k === ts.SyntaxKind.GreaterThanEqualsToken) return ">="
  if (k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken) return "=="
  if (k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken) return "!="
  return undefined
}

const propPathOf = (ts: TsModule, e: TsExpression): string | undefined => {
  const segs: string[] = []
  let cur = unwrapExpr(ts, e)
  while (ts.isPropertyAccessExpression(cur)) {
    segs.push(cur.name.text)
    cur = unwrapExpr(ts, cur.expression)
  }
  return ts.isIdentifier(cur) && segs.length > 0 ? `${cur.text}.${segs.reverse().join(".")}` : undefined
}

const vueAtom = (ts: TsModule, e: TsExpression, isRef: (name: string) => boolean): ReactiveGuardRhs | undefined => {
  const u = unwrapExpr(ts, e)
  if (ts.isNumericLiteral(u) && Number.isInteger(Number(u.text))) return { kind: "int", value: Number(u.text) }
  if (ts.isPrefixUnaryExpression(u) && (u.operator === ts.SyntaxKind.MinusToken || u.operator === ts.SyntaxKind.PlusToken)) {
    const inner = unwrapExpr(ts, u.operand)
    if (ts.isNumericLiteral(inner) && Number.isInteger(Number(inner.text))) {
      return { kind: "int", value: (u.operator === ts.SyntaxKind.MinusToken ? -1 : 1) * Number(inner.text) }
    }
  }
  if (u.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true }
  if (u.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false }
  if (u.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(u) && u.text === "undefined")) return { kind: "null" }
  if (ts.isPropertyAccessExpression(u) && u.name.text === "value" && ts.isIdentifier(u.expression) && isRef(u.expression.text)) return { kind: "node", name: u.expression.text }
  if (ts.isIdentifier(u) && isRef(u.text)) return { kind: "node", name: u.text }
  const p = propPathOf(ts, u)
  if (p !== undefined && isRef(p)) return { kind: "node", name: p }
  return undefined
}

const vueParseCond = (ts: TsModule, e: TsExpression, neg: boolean, isRef: (name: string) => boolean, out: ReactiveGuard[]): void => {
  const u = unwrapExpr(ts, e)
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) return vueParseCond(ts, u.operand, !neg, isRef, out)
  if (ts.isBinaryExpression(u)) {
    const k = u.operatorToken.kind
    if ((!neg && k === ts.SyntaxKind.AmpersandAmpersandToken) || (neg && k === ts.SyntaxKind.BarBarToken)) {
      vueParseCond(ts, u.left, neg, isRef, out)
      return vueParseCond(ts, u.right, neg, isRef, out)
    }
    const raw = vueCmpOp(ts, k)
    if (raw === undefined) return
    const op = neg ? VUE_NEG[raw] : raw
    const [l, r] = [vueAtom(ts, u.left, isRef), vueAtom(ts, u.right, isRef)]
    if (l?.kind === "node" && r !== undefined) out.push({ lhs: l.name, op, rhs: r })
    else if (r?.kind === "node" && l !== undefined) out.push({ lhs: r.name, op: VUE_SWAP[op], rhs: l })
    return
  }
  const a = vueAtom(ts, u, isRef)
  if (a?.kind === "node") out.push({ lhs: a.name, op: neg ? "falsy" : "truthy" })
}

const vueExits = (ts: TsModule, s: import("../../lang/ts").Statement): boolean => {
  if (ts.isReturnStatement(s) || ts.isThrowStatement(s)) return true
  if (!ts.isBlock(s)) return false
  const last = s.statements[s.statements.length - 1]
  return last !== undefined && vueExits(ts, last)
}

/** Extract real guard predicates and update expression for a Vue reactive write inside a watcher callback. */
export const extractVueWriteGuardMeta = (ts: TsModule, writeNode: TsNode, target: string, stopAt: TsNode, isRef: (name: string) => boolean): WatcherGuardMeta => {
  const guard: ReactiveGuard[] = []
  let [child, cur]: [TsNode, TsNode | undefined] = [writeNode, writeNode.parent]
  while (cur !== undefined && cur !== stopAt) {
    if (ts.isIfStatement(cur)) {
      if (child === cur.thenStatement) vueParseCond(ts, cur.expression, false, isRef, guard)
      else if (child === cur.elseStatement) vueParseCond(ts, cur.expression, true, isRef, guard)
    } else if (ts.isConditionalExpression(cur)) {
      if (child === cur.whenTrue) vueParseCond(ts, cur.condition, false, isRef, guard)
      else if (child === cur.whenFalse) vueParseCond(ts, cur.condition, true, isRef, guard)
    } else if (ts.isBlock(cur) && ts.isStatement(child)) {
      for (const prev of cur.statements.slice(0, Math.max(0, cur.statements.indexOf(child)))) {
        if (ts.isIfStatement(prev) && prev.elseStatement === undefined && vueExits(ts, prev.thenStatement)) {
          vueParseCond(ts, prev.expression, true, isRef, guard)
        }
      }
    }
    ;[child, cur] = [cur, cur.parent]
  }
  let update: ReactiveUpdate | undefined
  if (ts.isPrefixUnaryExpression(writeNode) || ts.isPostfixUnaryExpression(writeNode)) {
    if (writeNode.operator === ts.SyntaxKind.PlusPlusToken) update = { kind: "int-delta", value: 1 }
    else if (writeNode.operator === ts.SyntaxKind.MinusMinusToken) update = { kind: "int-delta", value: -1 }
  } else if (ts.isBinaryExpression(writeNode)) {
    const k = writeNode.operatorToken.kind
    const r = vueAtom(ts, writeNode.right, isRef)
    if (k === ts.SyntaxKind.PlusEqualsToken && r?.kind === "int") update = { kind: "int-delta", value: r.value }
    else if (k === ts.SyntaxKind.MinusEqualsToken && r?.kind === "int") update = { kind: "int-delta", value: -r.value }
    else if (k === ts.SyntaxKind.EqualsToken) {
      const rhs = unwrapExpr(ts, writeNode.right)
      if (r !== undefined) {
        update =
          r.kind === "int"
            ? { kind: "int-const", value: r.value }
            : r.kind === "bool"
              ? { kind: "bool-const", value: r.value }
              : r.kind === "null"
                ? { kind: "null" }
                : { kind: "node", name: r.name }
      } else if (ts.isPrefixUnaryExpression(rhs) && rhs.operator === ts.SyntaxKind.ExclamationToken) {
        const inner = vueAtom(ts, rhs.operand, isRef)
        if (inner?.kind === "node" && inner.name === target) update = { kind: "bool-not" }
      } else if (ts.isBinaryExpression(rhs) && (rhs.operatorToken.kind === ts.SyntaxKind.PlusToken || rhs.operatorToken.kind === ts.SyntaxKind.MinusToken)) {
        const [rl, rr] = [vueAtom(ts, rhs.left, isRef), vueAtom(ts, rhs.right, isRef)]
        if (rl?.kind === "node" && rl.name === target && rr?.kind === "int") {
          update = { kind: "int-delta", value: rhs.operatorToken.kind === ts.SyntaxKind.PlusToken ? rr.value : -rr.value }
        } else if (rhs.operatorToken.kind === ts.SyntaxKind.PlusToken && rr?.kind === "node" && rr.name === target && rl?.kind === "int") {
          update = { kind: "int-delta", value: rl.value }
        }
      }
    }
  }
  return { ...(guard.length > 0 ? { guard } : {}), ...(update !== undefined ? { update } : {}) }
}

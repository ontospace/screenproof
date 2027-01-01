// Guard and update AST extraction helpers for Angular effect-cycle symbolic lowering.
import { unwrapExpr, type TsModule, type TsNode } from "../../verify/ast-utils"
import type { ReactiveGuard, ReactiveGuardOp, ReactiveGuardRhs, ReactiveUpdate } from "../../verify/symbolic-reactive"
import { getCalleeName, leafIdent as rootIdentName } from "./guards"

const ANG_NEG: Readonly<Record<ReactiveGuardOp, ReactiveGuardOp>> = {
  "<": ">=",
  "<=": ">",
  ">": "<=",
  ">=": "<",
  "==": "!=",
  "!=": "==",
  truthy: "falsy",
  falsy: "truthy",
}
const ANG_SWAP: Readonly<Record<ReactiveGuardOp, ReactiveGuardOp>> = {
  "<": ">",
  "<=": ">=",
  ">": "<",
  ">=": "<=",
  "==": "==",
  "!=": "!=",
  truthy: "truthy",
  falsy: "falsy",
}

const angCmpOp = (ts: TsModule, k: number): ReactiveGuardOp | undefined => {
  if (k === ts.SyntaxKind.LessThanToken) return "<"
  if (k === ts.SyntaxKind.LessThanEqualsToken) return "<="
  if (k === ts.SyntaxKind.GreaterThanToken) return ">"
  if (k === ts.SyntaxKind.GreaterThanEqualsToken) return ">="
  if (k === ts.SyntaxKind.EqualsEqualsEqualsToken || k === ts.SyntaxKind.EqualsEqualsToken) return "=="
  if (k === ts.SyntaxKind.ExclamationEqualsEqualsToken || k === ts.SyntaxKind.ExclamationEqualsToken) return "!="
  return undefined
}

const angAtom = (ts: TsModule, e: import("../../lang/ts").Expression, aliases: ReadonlyMap<string, string>): ReactiveGuardRhs | undefined => {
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
  if (ts.isCallExpression(u) && u.arguments.length === 0) {
    const sig = rootIdentName(ts, u.expression)
    if (sig !== undefined) return { kind: "node", name: sig }
  }
  const id = ts.isIdentifier(u) ? aliases.get(u.text) : undefined
  return id !== undefined ? { kind: "node", name: id } : undefined
}

const angParseCond = (ts: TsModule, e: import("../../lang/ts").Expression, neg: boolean, aliases: ReadonlyMap<string, string>, out: ReactiveGuard[]): void => {
  const u = unwrapExpr(ts, e)
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) return angParseCond(ts, u.operand, !neg, aliases, out)
  if (ts.isBinaryExpression(u)) {
    const k = u.operatorToken.kind
    if ((!neg && k === ts.SyntaxKind.AmpersandAmpersandToken) || (neg && k === ts.SyntaxKind.BarBarToken)) {
      angParseCond(ts, u.left, neg, aliases, out)
      return angParseCond(ts, u.right, neg, aliases, out)
    }
    const raw = angCmpOp(ts, k)
    if (raw === undefined) return
    const op = neg ? ANG_NEG[raw] : raw
    const [l, r] = [angAtom(ts, u.left, aliases), angAtom(ts, u.right, aliases)]
    if (l?.kind === "node" && r !== undefined) out.push({ lhs: l.name, op, rhs: r })
    else if (r?.kind === "node" && l !== undefined) out.push({ lhs: r.name, op: ANG_SWAP[op], rhs: l })
    return
  }
  const a = angAtom(ts, u, aliases)
  if (a?.kind === "node") out.push({ lhs: a.name, op: neg ? "falsy" : "truthy" })
}

const angExits = (ts: TsModule, s: import("../../lang/ts").Statement): boolean => {
  if (ts.isReturnStatement(s) || ts.isThrowStatement(s)) return true
  if (!ts.isBlock(s)) return false
  const last = s.statements[s.statements.length - 1]
  return last !== undefined && angExits(ts, last)
}

export const extractAngGuard = (ts: TsModule, node: TsNode, stopAt: TsNode, aliases: ReadonlyMap<string, string>): readonly ReactiveGuard[] => {
  const out: ReactiveGuard[] = []
  let [child, cur]: [TsNode, TsNode | undefined] = [node, node.parent]
  while (cur !== undefined && cur !== stopAt) {
    if (ts.isIfStatement(cur)) {
      if (child === cur.thenStatement) angParseCond(ts, cur.expression, false, aliases, out)
      else if (child === cur.elseStatement) angParseCond(ts, cur.expression, true, aliases, out)
    } else if (ts.isConditionalExpression(cur)) {
      if (child === cur.whenTrue) angParseCond(ts, cur.condition, false, aliases, out)
      else if (child === cur.whenFalse) angParseCond(ts, cur.condition, true, aliases, out)
    } else if (ts.isBlock(cur) && ts.isStatement(child)) {
      for (const prev of cur.statements.slice(0, Math.max(0, cur.statements.indexOf(child)))) {
        if (ts.isIfStatement(prev) && prev.elseStatement === undefined && angExits(ts, prev.thenStatement)) {
          angParseCond(ts, prev.expression, true, aliases, out)
        }
      }
    }
    ;[child, cur] = [cur, cur.parent]
  }
  return out
}

export const extractAngUpdate = (ts: TsModule, call: import("../../lang/ts").CallExpression, target: string, aliases: ReadonlyMap<string, string>): ReactiveUpdate | undefined => {
  const arg0 = call.arguments[0]
  if (arg0 === undefined) return undefined
  let e = unwrapExpr(ts, arg0)
  let selfParam: string | undefined
  if (getCalleeName(ts, call) === "update" && (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) && !ts.isBlock(e.body)) {
    const p0 = e.parameters[0]
    selfParam = p0 !== undefined && ts.isIdentifier(p0.name) ? p0.name.text : undefined
    e = unwrapExpr(ts, e.body)
  }
  const isSelf = (x: import("../../lang/ts").Expression): boolean => {
    const ux = unwrapExpr(ts, x)
    if (selfParam !== undefined && ts.isIdentifier(ux) && ux.text === selfParam) return true
    const a = angAtom(ts, ux, aliases)
    return a?.kind === "node" && a.name === target
  }
  const atom = angAtom(ts, e, aliases)
  if (atom !== undefined) {
    if (atom.kind === "int") return { kind: "int-const", value: atom.value }
    if (atom.kind === "bool") return { kind: "bool-const", value: atom.value }
    if (atom.kind === "null") return { kind: "null" }
    return { kind: "node", name: atom.name }
  }
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken && isSelf(e.operand)) return { kind: "bool-not" }
  if (ts.isBinaryExpression(e) && (e.operatorToken.kind === ts.SyntaxKind.PlusToken || e.operatorToken.kind === ts.SyntaxKind.MinusToken)) {
    const [r, l] = [angAtom(ts, e.right, aliases), angAtom(ts, e.left, aliases)]
    if (r?.kind === "int" && isSelf(e.left)) return { kind: "int-delta", value: e.operatorToken.kind === ts.SyntaxKind.PlusToken ? r.value : -r.value }
    if (e.operatorToken.kind === ts.SyntaxKind.PlusToken && l?.kind === "int" && isSelf(e.right)) return { kind: "int-delta", value: l.value }
  }
  return undefined
}

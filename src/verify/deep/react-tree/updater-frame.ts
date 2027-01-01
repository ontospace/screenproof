// Frame condition for functional updates. Lower to a branching effect
// graph with separate ordinary and abrupt exits. The abstract store is the
// portion reachable from the prior state. Its frame is preserved until a
// possibly aliasing write or call. A fresh return cannot cause a bailout.
import type { Expression, Statement, Node, ReturnStatement, FunctionLikeDeclaration } from "typescript"
import type { DataflowProgram } from "../../ts-dataflow"
import { updaterEffects } from "./updater-effects"
import { unwrapExpr } from "../../ast-utils"

type Op =
  | { kind: "step"; changes: boolean; next: Op }
  | { kind: "fork"; choices: readonly Op[] }
  | { kind: "return"; fresh: boolean; changes: boolean; node: Node; guard?: Node }
  | { kind: "throw" | "fallthrough" | "open" }
export type Exit = { node: Node; guard?: Node; fresh: boolean; changed: boolean }
export type Frame = { exits: Exit[]; open: boolean }

const lower = (p: DataflowProgram, fn: FunctionLikeDeclaration): Op => {
  const { ts } = p
  const { evaluate: changes, declarations } = updaterEffects(p)
  const step = (possible: boolean, next: Op): Op => ({ kind: "step", changes: possible, next })
  const returned = (node: ReturnStatement | Expression, raw: Expression | undefined, guard?: Node): Op => {
    const e = raw && unwrapExpr(ts, raw)
    if (e && ts.isConditionalExpression(e))
      return step(changes(e.condition), { kind: "fork", choices: [returned(node, e.whenTrue, guard ?? e.condition), returned(node, e.whenFalse, guard ?? e.condition)] })
    return {
      kind: "return",
      fresh: !!e && (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || ts.isFunctionExpression(e) || ts.isArrowFunction(e)),
      changes: !!e && changes(e),
      node,
      guard,
    }
  }
  const statement = (s: Statement, next: Op, guard?: Node): Op => {
    if (ts.isBlock(s)) return s.statements.reduceRight<Op>((tail, part) => statement(part, tail, guard), next)
    if (ts.isIfStatement(s))
      return step(changes(s.expression), {
        kind: "fork",
        choices: [statement(s.thenStatement, next, s.expression), s.elseStatement ? statement(s.elseStatement, next, s.expression) : next],
      })
    if (ts.isReturnStatement(s)) return returned(s, s.expression, guard)
    if (ts.isThrowStatement(s)) return { kind: "throw" }
    if (ts.isExpressionStatement(s)) return step(changes(s.expression), next)
    if (ts.isVariableStatement(s)) return step(declarations(s), next)
    if (ts.isEmptyStatement(s)) return next
    return { kind: "open" }
  }
  return fn.body ? (ts.isBlock(fn.body) ? statement(fn.body, { kind: "fallthrough" }) : returned(fn.body, fn.body)) : { kind: "open" }
}

export const updaterFrame = (p: DataflowProgram, fn: FunctionLikeDeclaration): Frame => {
  const seen = new Map<Op, boolean>()
  const work: [Op, boolean][] = [[lower(p, fn), false]]
  const result: Frame = { exits: [], open: false }
  for (let i = 0; i < work.length; i++) {
    const [op, dirty] = work[i]!
    const before = seen.get(op)
    if (before === true || before === dirty) continue
    seen.set(op, dirty)
    switch (op.kind) {
      case "step":
        work.push([op.next, dirty || op.changes])
        break
      case "fork":
        for (const choice of op.choices) work.push([choice, dirty])
        break
      case "throw":
        break
      case "fallthrough":
      case "open":
        result.open = true
        break
      case "return":
        break
    }
  }
  for (const [op, dirty] of seen) if (op.kind === "return") result.exits.push({ node: op.node, guard: op.guard, fresh: op.fresh, changed: dirty || op.changes })
  return result
}

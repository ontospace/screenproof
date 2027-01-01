// Frame condition for functional updates. Lower to a branching effect
// graph with separate ordinary and abrupt exits. The abstract store is the
// portion reachable from the prior state. Its frame is preserved until a
// possibly aliasing write or call. A fresh return cannot cause a bailout.
import { reduceAsync } from "../../../lang/ts/async"
import type { Expression, Statement, Node, ReturnStatement, FunctionLikeDeclaration } from "../../../lang/ts"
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

const lower = async (p: DataflowProgram, fn: FunctionLikeDeclaration): Promise<Op> => {
  const { ts } = p
  const { evaluate: changes, declarations } = updaterEffects(p)
  const step = (possible: boolean, next: Op): Op => ({ kind: "step", changes: possible, next })
  const returned = async (node: ReturnStatement | Expression, raw: Expression | undefined, guard?: Node): Promise<Op> => {
    const e = raw && unwrapExpr(ts, raw)
    if (e && ts.isConditionalExpression(e))
      return step(await changes(e.condition), {
        kind: "fork",
        choices: [await returned(node, e.whenTrue, guard ?? e.condition), await returned(node, e.whenFalse, guard ?? e.condition)],
      })
    return {
      kind: "return",
      fresh: !!e && (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || ts.isFunctionExpression(e) || ts.isArrowFunction(e)),
      changes: !!e && (await changes(e)),
      node,
      guard,
    }
  }
  const statement = async (s: Statement, next: Op, guard?: Node): Promise<Op> => {
    if (ts.isBlock(s)) return await reduceAsync<Statement, Op>(s.statements.toReversed(), async (tail, part) => await statement(part, tail, guard), next)
    if (ts.isIfStatement(s))
      return step(await changes(s.expression), {
        kind: "fork",
        choices: [await statement(s.thenStatement, next, s.expression), s.elseStatement ? await statement(s.elseStatement, next, s.expression) : next],
      })
    if (ts.isReturnStatement(s)) return await returned(s, s.expression, guard)
    if (ts.isThrowStatement(s)) return { kind: "throw" }
    if (ts.isExpressionStatement(s)) return step(await changes(s.expression), next)
    if (ts.isVariableStatement(s)) return step(await declarations(s), next)
    if (ts.isEmptyStatement(s)) return next
    return { kind: "open" }
  }
  return fn.body ? (ts.isBlock(fn.body) ? await statement(fn.body, { kind: "fallthrough" }) : await returned(fn.body, fn.body)) : { kind: "open" }
}

export const updaterFrame = async (p: DataflowProgram, fn: FunctionLikeDeclaration): Promise<Frame> => {
  const seen = new Map<Op, boolean>()
  const work: [Op, boolean][] = [[await lower(p, fn), false]]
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

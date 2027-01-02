// Model settled promise values, aggregate joins, and represented callback ordering.
import type * as ts from "../../lang/ts"
import { invokeFunction } from "./execute"
import { allocObject, freshInput } from "./expressions"
import { isTrue, truth } from "./conditions"
import { asEval, stop, UNDEFINED, type Evaluation, type FlowContext, type FlowState, type Value } from "./types"

export const promiseOperation = async (
  ctx: FlowContext,
  state: FlowState,
  node: ts.CallExpression | ts.NewExpression,
  target: Value,
  args: readonly Value[]
): Promise<readonly Evaluation[] | undefined> => {
  if (target.kind !== "member") return undefined
  const { receiver, name } = target
  if (receiver.kind === "host" && receiver.id === "Promise" && name === "resolve") {
    const value = args[0] ?? UNDEFINED
    return [asEval(state, value.kind === "promise" ? value : { kind: "promise", value, rejected: false, settledNow: true })]
  }
  if (receiver.kind === "host" && receiver.id === "Promise" && name === "reject") {
    return [asEval(state, { kind: "promise", value: args[0] ?? UNDEFINED, rejected: true, settledNow: true })]
  }
  if (receiver.kind === "host" && receiver.id === "Promise" && name === "all") {
    const array = args[0]?.kind === "object" ? state.heap.get(args[0].id) : undefined
    if (array?.kind !== "array") return [asEval(stop(state, node, "Promise.all iterable is not a modeled array"))]
    const rejected = [...array.props.values()].find((v) => v.kind === "promise" && v.rejected)
    if (rejected !== undefined) return [asEval(state, rejected)]
    const props = new Map([...array.props].map(([key, v]) => [key, v.kind === "promise" ? v.value : v]))
    const resolvedEvents = [...array.props.values()].flatMap((v) => (v.kind === "promise" ? (v.resolvedEvents ?? []) : []))
    const resolved = allocObject(state, node, props, array.length)
    return [asEval(resolved.state, { kind: "promise", value: resolved.value, rejected: false, resolvedEvents })]
  }
  if (receiver.kind === "host" && receiver.id === "Promise" && name === "race") {
    const array = args[0]?.kind === "object" ? state.heap.get(args[0].id) : undefined
    if (array?.kind !== "array" || array.props.size === 0) return [asEval(stop(state, node, "Promise.race does not have a modeled nonempty iterable"))]
    let pending: FlowState | undefined = state
    const winners: Evaluation[] = []
    const values = [...array.props.values()]
    const earliestSettled = values.findIndex((item) => item.kind !== "promise" || item.settledNow === true)
    const entries = earliestSettled < 0 ? values : values.slice(0, earliestSettled + 1)
    for (const [index, winner] of entries.entries()) {
      if (pending === undefined) break
      const value = winner.kind === "promise" ? winner : { kind: "promise" as const, value: winner, rejected: false }
      if (index === entries.length - 1) {
        winners.push(asEval(pending, value))
        break
      }
      const choice = freshInput(node, pending, `Promise.race entry ${index} settles first`, true)
      const alternatives = truth(choice, pending, node)
      const won = alternatives.find((result) => isTrue(result.value))
      if (won !== undefined) winners.push(asEval(won.state, value))
      pending = alternatives.find((result) => !isTrue(result.value))?.state
    }
    return winners
  }
  if (receiver.kind === "host" && receiver.id === "Promise" && (name === "allSettled" || name === "any")) {
    return [asEval(stop(state, node, `Promise.${name} completion ordering is not modeled`))]
  }
  if (receiver.kind !== "promise" || (name !== "then" && name !== "catch" && name !== "finally")) return undefined
  const callback = name === "then" && receiver.rejected ? args[1] : args[0]
  const handles = name === "finally" || (name === "then" && !receiver.rejected) || receiver.rejected
  if (!handles || callback === undefined || (callback.kind === "literal" && callback.value === undefined)) return [asEval(state, receiver)]
  if (callback.kind !== "function") return [asEval(stop(state, node, "promise callback cannot be resolved to source"))]
  const settled = receiver.rejected || receiver.resolvedEvents === undefined ? state : { ...state, events: [...state.events, ...receiver.resolvedEvents] }
  return (await invokeFunction(ctx, settled, callback.node, name === "finally" ? [] : [receiver.value], node, true)).map((out) => {
    if (out.state.completion.kind === "incomplete") return out
    if (out.state.completion.kind === "throw")
      return asEval({ ...out.state, completion: { kind: "normal" } }, { kind: "promise", value: out.state.completion.value, rejected: true })
    if (out.value.kind === "promise" && out.value.rejected) return out
    if (name === "finally") return asEval(out.state, receiver)
    return out.value.kind === "promise" ? out : asEval(out.state, { kind: "promise", value: out.value, rejected: false })
  })
}

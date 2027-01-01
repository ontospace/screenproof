// Write to the same abstract object through any modeled alias. A mutated identity value
// cannot provide new authentication evidence without another declared check.
import type * as ts from "../../lang/ts"
import { isTrue, nullish } from "./conditions"
import { evaluate, onNormal } from "./expressions"
import { asEval, event, lineOfNode, lit, siteOf, stop, unwrapOptional, type Evaluation, type FlowContext, type FlowState, type Value } from "./types"

const storeField = (state: FlowState, target: ts.Node, owner: Value, name: string, value: Value): Evaluation => {
  if (name === "__proto__" || (owner.kind !== "object" && owner.kind !== "input")) return asEval(stop(state, target, "property update requires a modeled plain object"))
  const prior = state.heap.get(owner.id)
  if (prior?.kind === "array") return asEval(stop(state, target, "array element mutation is not modeled"))
  const heap = new Map(state.heap).set(owner.id, { kind: "record", props: new Map(prior?.props).set(name, unwrapOptional(value)) })
  if (owner.kind !== "input") return asEval({ ...state, heap }, value)
  const observation = { kind: "identity-mutated", line: lineOfNode(target), site: siteOf(target), label: owner.label, identityInput: owner }
  return asEval({ ...state, heap, events: [...state.events, observation] }, value)
}

export const assignProperty = async (
  ctx: FlowContext,
  state: FlowState,
  target: ts.PropertyAccessExpression | ts.ElementAccessExpression,
  rhs: ts.Expression
): Promise<readonly Evaluation[]> => {
  const { ts } = ctx.prog
  return await onNormal(await evaluate(ctx, state, target.expression), async ({ state: start, value: raw }) => {
    const owner = unwrapOptional(raw)
    const key = ts.isPropertyAccessExpression(target) ? [asEval(start, lit(target.name.text))] : await evaluate(ctx, start, target.argumentExpression)
    return await onNormal(key, async ({ state: entered, value }) => {
      const name = value.kind === "literal" && (typeof value.value === "string" || typeof value.value === "number") ? String(value.value) : undefined
      if (name === undefined) return [asEval(stop(entered, target, "computed property update target"))]
      return await onNormal(
        await evaluate(ctx, entered, rhs),
        async (assigned) =>
          await onNormal(nullish(owner, assigned.state, target), async (tested) => {
            if (isTrue(tested.value)) {
              const failed = event(tested.state, "property-write-rejected", target, "nullish object cannot receive a property assignment")
              return [asEval({ ...failed, completion: { kind: "throw", value: { kind: "exception", id: siteOf(target) } } })]
            }
            if (owner.kind !== "object" && (owner.kind !== "input" || owner.identity === undefined || owner.identityBoolean === true || owner.string === true)) {
              return [asEval(stop(tested.state, target, "property update requires a modeled plain object"))]
            }
            return [storeField(tested.state, target, owner, name, assigned.value)]
          })
      )
    })
  })
}

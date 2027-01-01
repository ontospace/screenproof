// Refine source paths with finite observational predicates over JavaScript input values.
import type * as ts from "../../lang/ts"
import { asEval, lineOfNode, lit, siteOf, stop, unwrapOptional, type Evaluation, type FlowState, type Test, type Value } from "./types"
import { pushTest } from "./values"

export const testValue = (
  raw: Value,
  state: FlowState,
  node: ts.Node,
  mode: "truthy" | "nullish" | "equal" | "prefix",
  expected?: Extract<Value, { kind: "literal" }>
): readonly Evaluation[] => {
  const value = unwrapOptional(raw)
  if (value.kind === "input") {
    return [true, false].flatMap((positive) => {
      const at = `line ${lineOfNode(node)}`
      const predicate: Test =
        mode === "prefix"
          ? { input: value, kind: "prefix", prefix: String(expected?.value), positive, at }
          : mode === "equal"
            ? { input: value, kind: "equal", literal: expected?.value, positive, at }
            : { input: value, kind: mode, positive, at }
      const refined = pushTest(state, predicate)
      if (refined === undefined) return []
      if (value.identity !== undefined || value.unknownIdentity !== undefined) {
        const mutated = refined.events.some((e) => e.kind === "identity-mutated" && e.identityInput?.id === value.id)
        const observed = mutated ? { ...value, unknownIdentity: `${value.label} was mutated` } : value
        const observations = [
          {
            kind: value.identity === undefined || mutated ? "unknown-identity-test" : "identity-test",
            line: lineOfNode(node),
            site: siteOf(node),
            label: value.label,
            identityInput: observed,
            testOrdinal: refined.tests.filter((t) => t.input.id === value.id).length,
          },
        ]
        return [asEval({ ...refined, events: [...refined.events, ...observations] }, lit(positive))]
      }
      return [asEval(refined, lit(positive))]
    })
  }
  if (value.kind === "string-expr") {
    if (mode === "nullish") return [asEval(state, lit(false))]
    if (mode === "truthy" && value.parts.some((part) => typeof part === "string" && part.length > 0)) return [asEval(state, lit(true))]
    return [asEval(stop(state, node, "branch on a symbolic string computation"))]
  }
  if (value.kind !== "literal") return [asEval(state, lit(mode === "truthy"))]
  const tested =
    mode === "prefix"
      ? typeof value.value === "string" && value.value.startsWith(String(expected?.value))
      : mode === "truthy"
        ? Boolean(value.value)
        : mode === "nullish"
          ? value.value === undefined || value.value === null
          : value.value === expected?.value
  return [asEval(state, lit(tested))]
}

export const truth = (value: Value, state: FlowState, node: ts.Node): readonly Evaluation[] => testValue(value, state, node, "truthy")
export const nullish = (value: Value, state: FlowState, node: ts.Node): readonly Evaluation[] => testValue(value, state, node, "nullish")
export const isTrue = (value: Value): boolean => value.kind === "literal" && value.value === true

const refId = (v: Value): string | undefined => ("id" in v && v.kind !== "input" ? v.id : undefined)

export const equal = (rawLeft: Value, rawRight: Value, state: FlowState, node: ts.Node): readonly Evaluation[] => {
  const left = unwrapOptional(rawLeft)
  const right = unwrapOptional(rawRight)
  if (right.kind === "literal") return testValue(left, state, node, "equal", right)
  if (left.kind === "literal") return testValue(right, state, node, "equal", left)
  if (left.kind === "input" || right.kind === "input") return [asEval(stop(state, node, "equality between nonliteral external values"))]
  const leftId = refId(left)
  const rightId = refId(right)
  if (leftId !== undefined && rightId !== undefined) return [asEval(state, lit(leftId === rightId))]
  return [asEval(stop(state, node, "equality of unmodeled references"))]
}

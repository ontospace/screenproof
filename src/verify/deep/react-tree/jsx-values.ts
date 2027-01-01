import { knownArray } from "../../react/bindings"
import type { Element, RunState, Value } from "../../react/model"
import { concrete } from "../../react/values"
import { apiName } from "./runtime"

export const renderedValues = (state: RunState, input: Value): readonly Value[] => {
  const v = concrete(input)
  const values = knownArray(state, v)
  if (values !== undefined) return values.flatMap((item) => renderedValues(state, item))
  if (v.kind === "jsx") return [v, ...v.children.flatMap((item) => renderedValues(state, item))]
  if (v.kind === "list") return [v]
  return [v]
}

export const renderedElements = (state: RunState, input: Value): readonly Element[] => renderedValues(state, input).flatMap((v) => (v.kind === "jsx" ? [v] : []))

export const isProvider = (node: Element): boolean => (node.type?.kind === "heap" && node.type.type === "context") || apiName(node.type) === "React.Provider"

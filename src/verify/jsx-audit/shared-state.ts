import { encode } from "../hydration/terms"
import type { Model, State, Value } from "./model"

/** Observe all records reachable from initialized module bindings, preserving reference identities. */
export const sharedProjection = (state: State): string => {
  const seen = new Set<number>()
  const valueKey = (value: Value): unknown => {
    switch (value.kind) {
      case "scalar":
        return [value.kind, encode(value.term)]
      case "null":
      case "optional-short":
      case "undefined":
        return [value.kind]
      case "opaque":
      case "throw":
        return [value.kind, value.reason]
      case "input-record":
        return [value.kind, value.label]
      case "function":
        return [value.kind, value.id]
      case "builtin":
        return [value.kind, value.name, value.receiver ? valueKey(value.receiver) : undefined]
      case "element":
        return [value.kind, value.id]
      case "record": {
        if (seen.has(value.id)) return [value.kind, value.id]
        seen.add(value.id)
        const props = state.heap.get(value.id)
        return [
          value.kind,
          value.id,
          [...(props?.fields ?? [])].map(([name, field]) => [name, valueKey(field.value)]),
          props?.open ? valueKey(props.open.value) : undefined,
          [...(props?.absent ?? [])],
        ]
      }
    }
  }
  return JSON.stringify([...state.slots].filter(([key]) => key.startsWith("-") || key.startsWith("export:")).map(([key, value]) => [key, valueKey(value)]))
}

export const mutableDependencies = (model: Model, state: State): string[] => {
  const files = new Set<string>()
  for (const [source, frame] of model.moduleFrames) {
    if (source === state.frame.file || state.modules.get(source.fileName) !== "loaded") continue
    // A record reached from a module slot can be changed through an alias.
    // Lexical variables are also mutable even when they currently hold scalars.
    if (
      [...state.slots].some(([key, value]) => key.startsWith(`${frame.id}:`) && (value.kind === "record" || value.kind === "input-record")) ||
      source.statements.some((statement) => {
        const { ts } = model.program
        return ts.isVariableStatement(statement) && (statement.declarationList.flags & ts.NodeFlags.Const) === 0
      })
    )
      files.add(source.fileName)
  }
  return [...files]
}

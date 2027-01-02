import type { TsNode } from "../../ast-utils"
import { heapAlloc, heapKey } from "../../react/bindings"
import { api, atom, done, fresh, gap, literal, opaque, type Resource, type RunState, type Value } from "../../react/model"
import { concrete } from "../../react/values"

const DRAG_EVENTS = new Set(["drag", "dragstart", "dragend", "dragenter", "dragleave", "dragover", "drop"])
const TYPES = "host:drag-format-types"
const COPY = "host:drag-format-copy:"
const INCLUDES = "host:drag-format-includes"

export const nativeListener = (resource: Resource): boolean => {
  if (!resource.active || resource.api !== "addEventListener" || resource.family !== "listener") return false
  const { receiver } = resource
  return (
    (receiver.kind === "api" && ["global:window", "global:document", "global:globalThis"].includes(receiver.name)) ||
    (receiver.kind === "heap" && receiver.intrinsic === "HostElement")
  )
}

export const nativeEvent = (state: RunState, resource: Resource): readonly Value[] | undefined => {
  const type = concrete(resource.args[0] ?? literal(undefined))
  if (type.kind !== "literal" || typeof type.value !== "string" || !DRAG_EVENTS.has(type.value)) return
  const id = fresh(state, type.value)
  const present = atom(id + ":formats", type.value + " dataTransfer.types contains Files", "input", "boolean")
  const transfer = { ...heapAlloc(state, "object", [["types", api(TYPES, present)]]), intrinsic: "NativeDataTransfer" } as const
  // A constructed DragEvent can have a null DataTransfer. A populated
  // DataTransfer exposes the reserved "Files" token if it has file items.
  return [literal(null), transfer].map(
    (data) =>
      ({
        ...heapAlloc(state, "object", [
          ["type", type],
          ["dataTransfer", data],
        ]),
        intrinsic: "NativeDragEvent",
      }) satisfies Value
  )
}

export const nativeEventMember = (state: RunState, node: TsNode, receiver: Value, key: string): Value | undefined => {
  if (receiver.kind === "heap" && (receiver.intrinsic === "NativeDragEvent" || receiver.intrinsic === "NativeDataTransfer")) {
    const value = state.heap.get(heapKey(receiver.id, key))
    if (value !== undefined) return value
    gap(state, node, "The native drag event property " + key + " has no model.")
    return opaque(state, node)
  }
  if (receiver.kind !== "api" || (receiver.name !== TYPES && !receiver.name.startsWith(COPY))) return
  if (key === "includes" && receiver.receiver !== undefined) return api(INCLUDES, receiver.receiver)
  gap(state, node, "Native drag format lists support only membership of the reserved Files token.")
  return opaque(state, node)
}

export const nativeEventCall = (state: RunState, node: TsNode, target: Value, args: readonly Value[]) => {
  if (target.kind !== "api") return
  const first = concrete(args[0] ?? literal(undefined))
  if (target.name === "global:Array.from" && first.kind === "api" && (first.name === TYPES || first.name.startsWith(COPY))) {
    if (args.length === 1) return done(state, api(COPY + fresh(state, "format array"), first.receiver))
  } else if (target.name === INCLUDES && target.receiver !== undefined) {
    if (args.length === 1 && first.kind === "literal" && first.value === "Files") return done(state, target.receiver)
  } else return
  gap(state, node, "Native drag format lists support only an unmodified copy and membership of the reserved Files token.")
  return done(state, opaque(state, node))
}

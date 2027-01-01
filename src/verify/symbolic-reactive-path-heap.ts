import type { Binary } from "./symbolic-reactive-program"
import type { Flow, PathState } from "./symbolic-reactive-path-state"
import { unresolved } from "./symbolic-reactive-path-state"
import { constantValue, pathBinary, pathValue, type PathValue } from "./symbolic-reactive-path-values"

const belongsTo = (fields: ReadonlyMap<string, PathValue>, object: number, state: PathState, seen: Set<number>): boolean =>
  [...fields.values()].some((v) => {
    if (v.kind !== "record" || seen.has(v.id)) return false
    if (v.id === object) return true
    seen.add(v.id)
    return belongsTo(state.heap.get(v.id) ?? v.fields, object, state, seen)
  })

const targetCells = (state: PathState, obj: Extract<PathValue, { kind: "record" }>): readonly string[] =>
  [...state.signals].flatMap(([id, val]) => {
    if (val.kind !== "record") return []
    return val.id === obj.id || belongsTo(state.heap.get(val.id) ?? val.fields, obj.id, state, new Set([val.id])) ? [id] : []
  })

const mutateArray = (name: string, array: PathValue[], args: readonly PathValue[]): PathValue | undefined => {
  switch (name) {
    case "push":
      return pathValue(array.push(...args))
    case "unshift":
      return pathValue(array.unshift(...args))
    case "pop":
      return array.pop() ?? pathValue(undefined)
    case "shift":
      return array.shift() ?? pathValue(undefined)
    case "reverse":
      array.reverse()
      return pathValue(undefined)
    case "splice": {
      const start = constantValue(args[0] ?? pathValue(0))
      const count = args.length >= 2 ? constantValue(args[1]!) : { value: array.length }
      if (start === undefined || count === undefined) return undefined
      array.splice(Number(start.value), Number(count.value), ...args.slice(2))
      return pathValue(undefined)
    }
    default:
      return undefined
  }
}

export const mutatePathHeap = (state: PathState, receiver: PathValue, op: string, args: readonly PathValue[]): Flow => {
  if (receiver.kind !== "record") return unresolved(state, `Cannot resolve the receiver of ${op}`)
  const fields = new Map(state.heap.get(receiver.id) ?? receiver.fields)
  let result: PathValue
  if (op === "=" || op === "+=" || op === "-=" || op === "*=" || op === "/=" || op === "%=") {
    const key = constantValue(args[0] ?? pathValue(undefined))
    if (key === undefined || key.value === "__proto__") return unresolved(state, "Unknown heap mutation key")
    const name = String(key.value)
    if (receiver.array && name === "length") return unresolved(state, "Array length mutation is not modeled")
    result = args[1] ?? pathValue(undefined)
    if (op !== "=") result = pathBinary(op.slice(0, -1) as Binary, fields.get(name) ?? pathValue(undefined), result)
    fields.set(name, result)
    if (receiver.array) {
      const len = constantValue(fields.get("length") ?? pathValue(0))
      const index = Number(name)
      if (Number.isInteger(index) && index >= 0 && index < 0xffff_ffff && String(index) === name && index >= Number(len?.value)) fields.set("length", pathValue(index + 1))
    }
  } else if (receiver.array) {
    const length = constantValue(fields.get("length") ?? pathValue(0))
    if (typeof length?.value !== "number" || length.value > 4096) return unresolved(state, "Array mutation exceeds the modeled heap bound")
    const array = Array.from({ length: length.value }, (_, i) => fields.get(String(i)) ?? pathValue(undefined))
    const r = mutateArray(op, array, args)
    if (r === undefined) return unresolved(state, `Array operation "${op}" is not modeled`)
    result = op === "reverse" ? receiver : r
    for (let i = 0; i < length.value; i++) fields.delete(String(i))
    array.forEach((v, i) => fields.set(String(i), v))
    fields.set("length", pathValue(array.length))
  } else return unresolved(state, `Unsupported mutation "${op}" on non-array receiver`)
  state.heap.set(receiver.id, fields)
  state.events.push({ kind: "mutation", object: receiver.id, targetCells: targetCells(state, receiver), name: op })
  return { state, value: result }
}

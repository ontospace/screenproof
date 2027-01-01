import { atom, fork, fresh, type RunState, type Value } from "../../react/model"
import { atomLeaves, concrete, knownSame } from "../../react/values"
import { ProjectionValues } from "./projection-values"

type Scalar = "number" | "boolean" | "string" | "null" | "undefined"
const scalar = (value: Value): Scalar | undefined => {
  const v = concrete(value)
  if (v.kind === "literal") {
    if (v.value === null) return "null"
    const t = typeof v.value
    return t === "undefined" || t === "number" || t === "boolean" || t === "string" ? t : undefined
  }
  if (v.kind === "atom" && !v.nullable && v.origin !== "opaque" && (v.type === "boolean" || v.type === "string" || v.type === "number")) return v.type
  if (v.kind !== "calc") return
  if (["!", "truth", "nullish", "same", "==", "===", "!=", "!==", "<", "<=", ">", ">=", "integer", "safe", "finite", "and", "or"].includes(v.op)) return "boolean"
  if (v.op === "typeof" || v.op === "string") return "string"
  const args = v.args.map(scalar)
  if (v.op === "+" && args.length === 2 && args.includes("string") && args.every(Boolean)) return "string"
  if (args.every((t) => t === "number")) return "number"
  return
}

// Breadth-first numbering is independent of allocation history. Record field
// order, aliases, back edges and array lengths. Widen scalar cells to the full
// runtime domain. This makes a successful step apply to arbitrary histories.
const shape = (state: RunState, root: Value, labels: ProjectionValues, widen?: RunState) => {
  const first = concrete(root)
  if (first.kind !== "heap") return
  const seen = new Map([[first.id, 0]])
  const queue = [first]
  const items: number[] = []
  for (let i = 0; i < queue.length; i++) {
    const obj = queue[i]!
    if (obj.intrinsic || !(obj.type === "array" || obj.type === "object")) return
    items.push(labels.id(JSON.stringify([i, obj.type])))
    for (const [address, field] of state.heap) {
      const [id, key] = JSON.parse(address) as [string, string]
      if (id !== obj.id) continue
      const v = concrete(field)
      if (v.kind === "heap") {
        let target = seen.get(v.id)
        if (target === undefined) {
          target = seen.size
          seen.set(v.id, target)
          queue.push(v)
        }
        items.push(labels.id(JSON.stringify([i, key, "object", target])))
        continue
      }
      if (obj.type === "array" && key === "length") {
        if (v.kind !== "literal" || typeof v.value !== "number" || !Number.isSafeInteger(v.value) || v.value < 0) return
        items.push(labels.id(JSON.stringify([i, key, "size", v.value])))
        continue
      }
      const sort = scalar(v)
      if (!sort) return
      items.push(labels.id(JSON.stringify([i, key, sort])))
      if (widen && sort !== "null" && sort !== "undefined") widen.heap.set(address, atom(fresh(widen, "cell"), "state " + i + "." + key, "input", sort))
    }
  }
  return { ids: new Set(seen.keys()), signature: "[" + items.join(",") + "]" }
}

export const reducerInvariant = (base: RunState, input: Value) => {
  const labels = new ProjectionValues()
  const general = fork(base)
  const start = shape(base, input, labels, general)
  if (!start || !general.events) return
  const exits = (end: RunState, value: Value) => {
    if (
      !end.events ||
      end.gaps.size !== general.gaps.size ||
      end.deferred.length !== general.deferred.length ||
      end.resources.size !== general.resources.size ||
      end.updates.length !== general.updates.length
    )
      return
    // Mutation of a captured binding can enable a new branch after many
    // actions. In that case use the concrete prefix explorer instead.
    for (const e of end.events.slice(general.events!.length)) {
      if (e.kind === "write" && (general.env.has(e.address) || general.heap.has(e.address))) return
      if (e.kind === "read" && general.env.has(e.address) && concrete(e.value).kind === "heap") return
      if (e.kind === "map-entry" || e.kind === "notification") return
    }
    for (const [address, v] of general.heap) {
      const after = end.heap.get(address)
      if (!after || knownSame(v, after) !== true) return
    }
    for (const address of end.heap.keys()) {
      if (general.heap.has(address)) continue
      const receiver = JSON.parse(address)[0] as string
      if (start.ids.has(receiver)) return
    }
    for (const choice of end.choices.values()) if (atomLeaves(choice.test).some((a) => a.origin === "opaque")) return
    const next = shape(end, value, labels)
    if (!next || next.signature !== start.signature) return
    return { signature: start.signature, result: next.signature }
  }
  return { general, exits }
}

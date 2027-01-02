import type { ReadEvent, RunState, Value } from "./model"
import { concrete } from "./values"

// Compare the values returned by a hook, not the allocation identities of
// its two interpreter runs. Addresses use exact prop names and child indices.
// Keys are labels, never reads. Repeated references can close cycles.
export const resultReads = (s: RunState, root: Value, onLimit: (reason: string) => void): ReadEvent[] => {
  const reads: ReadEvent[] = [{ site: "result", value: root }]
  const seen = new Set<Value>()
  let fields: Map<string, Map<string, Value>> | undefined
  const properties = (object: string) => {
    if (!fields) {
      fields = new Map()
      for (const [address, value] of s.heap) {
        const [id, name] = JSON.parse(address) as [string, string]
        let row = fields.get(id)
        if (!row) fields.set(id, (row = new Map()))
        row.set(name, value)
      }
    }
    return fields.get(object)
  }
  for (const { site, value } of reads) {
    const v = concrete(value)
    if (seen.has(v)) continue
    seen.add(v)
    const add = (key: string, item: Value) => reads.push({ site: site + "/" + key, value: item })
    if (v.kind === "jsx") {
      if (v.type !== undefined) add("type", v.type)
      for (const [name, prop] of v.props) if (name !== "children") add("prop:" + JSON.stringify(name), prop)
      for (const [i, child] of v.children.entries()) add("child:" + i, child)
    } else if (v.kind === "heap" && !v.intrinsic && (v.type === "object" || v.type === "array")) {
      for (const [name, field] of properties(v.id) ?? []) add("field:" + JSON.stringify(name), field)
    } else if (v.kind === "promise" && !v.pending) add(v.rejected ? "reject" : "resolve", v.result)
    else if (v.kind === "list" && v.materialized) for (const [i, item] of v.materialized.entries()) add("item:" + i, item)
    if (reads.length > 4096) {
      onLimit("hook result traversal exceeded 4096 values")
      break
    }
  }
  return reads
}

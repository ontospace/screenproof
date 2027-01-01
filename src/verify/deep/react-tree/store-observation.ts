import { chain, done, fork, literal, type Outcome, type RunState, type Value } from "../../react/model"
import { atomLeaves, concrete, hasOpaque, knownSame } from "../../react/values"
import { reachableHeap } from "./reducer-model"

export type ReadSnapshot = (s: RunState) => Promise<readonly Outcome<Value>[]>
type Point = { readonly state: RunState; readonly value: Value }
type Pair = readonly [Point, Point]
type Four = readonly [Point, Point, Point, Point]
export interface Comparison {
  readonly path: string
  readonly prior: Value
  readonly next: Value
}

const pair = async (state: RunState, read: ReadSnapshot): Promise<readonly Outcome<Pair>[]> =>
  await chain(
    await read(state),
    async (first, a) =>
      await chain(await read(first), async (second, b) =>
        done(second, [
          { state: first, value: a },
          { state: second, value: b },
        ] as const)
      )
  )

export const pureRead = (base: RunState, after: RunState): boolean => {
  const unstable = (v: Value) => atomLeaves(v).some((a) => a.intrinsic !== undefined || a.origin === "opaque")
  for (const [key, choice] of after.choices) if (!base.choices.has(key) && unstable(choice.test)) return false
  return !after.events?.slice(base.events?.length ?? 0).some((event) => {
    if (event.kind === "write")
      return (
        base.env.has(event.address) ||
        base.heap.has(event.address) ||
        (event.address.startsWith("[") && [...base.heap.keys()].some((k) => JSON.parse(k)[0] === JSON.parse(event.address)[0]))
      )
    return event.kind === "notification" || (event.kind === "map-entry" && event.operation === "assign")
  })
}

// The only intervention is a change of store. Keep the writer's path condition
// in both worlds, thread the selector's choices through all four reads, and
// allocate disjoint identities for local objects in every call.
export const pairedSnapshots = async (prior: RunState, terminal: RunState, read: ReadSnapshot): Promise<readonly Outcome<Four>[]> =>
  await chain(await pair(prior, read), async (left, a) => {
    const right = fork(terminal)
    right.choices = new Map(left.choices)
    right.nextId = left.nextId
    right.gaps = new Map(left.gaps)
    return await chain(await pair(right, read), async (end, b) => done(end, [...a, ...b] as const))
  })

export const observeHeapWrites = (state: RunState, snapshot: Value, after: RunState, addresses: ReadonlySet<string>): ReadonlySet<string> => {
  const visible = reachableHeap(state, [snapshot])
  if (!visible.size) return addresses
  const all = new Set(addresses)
  for (const e of after.events?.slice(state.events?.length ?? 0) ?? []) {
    if (e.kind === "write" && e.address.startsWith("[") && visible.has(JSON.parse(e.address)[0])) all.add(e.address)
  }
  return all
}

const children = ({ state, value }: Point) => {
  const data = new Map<string, Value>()
  const v = concrete(value)
  if (v.kind !== "heap" || v.intrinsic || !(v.type === "array" || v.type === "object")) return undefined
  for (const [address, entry] of state.heap) {
    const [parent, key] = JSON.parse(address) as [string, string]
    if (parent === v.id) data.set(key, entry)
  }
  return data
}
const resolved = (v: Value) => !hasOpaque(v) && atomLeaves(v).every((a) => a.intrinsic === undefined)

// Compare observable payloads as well as identity. A newly allocated wrapper
// is not a counterexample by itself. A changed field must be repeatable in
// both worlds. Traverse the product graph, including aliases and cycles.
export const compareSnapshots = (points: Four) => {
  const comparisons: Comparison[] = []
  const queue: [string, Four][] = [["", points]]
  const seen = new Set<string>()
  let incomplete = false
  for (let i = 0; i < queue.length; i++) {
    const [path, values] = queue[i]!
    const [a, b, c, d] = values
    const stable = values.every((p) => resolved(p.value)) && knownSame(a.value, b.value) === true && knownSame(c.value, d.value) === true
    if (stable) comparisons.push({ path, prior: a.value, next: c.value })
    else incomplete = true
    if (stable && knownSame(a.value, c.value) === false) continue
    const [aa, bb, cc, dd] = values.map(children)
    if (!aa || !bb || !cc || !dd) continue
    const key = JSON.stringify(
      values.map((p) => {
        const v = concrete(p.value)
        return v.kind === "heap" ? v.id : null
      })
    )
    if (seen.has(key)) continue
    seen.add(key)
    for (const name of new Set([...aa.keys(), ...bb.keys(), ...cc.keys(), ...dd.keys()])) {
      const field = path + "[" + JSON.stringify(name) + "]"
      if (aa.has(name) !== bb.has(name) || cc.has(name) !== dd.has(name)) {
        incomplete = true
        continue
      }
      if (aa.has(name) !== cc.has(name)) {
        comparisons.push({ path: field + " present", prior: literal(aa.has(name)), next: literal(cc.has(name)) })
      } else if (aa.has(name)) {
        queue.push([
          field,
          [
            { state: a.state, value: aa.get(name)! },
            { state: b.state, value: bb.get(name)! },
            { state: c.state, value: cc.get(name)! },
            { state: d.state, value: dd.get(name)! },
          ],
        ])
      }
    }
  }
  return { comparisons, incomplete }
}

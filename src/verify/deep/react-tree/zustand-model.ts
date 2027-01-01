import type { TsNode } from "../../ast-utils"
import { heapAlloc, readMember, writeMember } from "../../react/bindings"
import { invoke } from "../../react/calls"
import { propertyEntries } from "../../react/expressions"
import { api, chain, done, fork, gap, UNDEFINED, type Frame, type Outcome, type RunState, type Runtime, type Value } from "../../react/model"
import { calc, choose, concrete } from "../../react/values"
import { apiName, calls, type TreePath } from "./runtime"

const STATE = "@@screenproof/zustand/state"

export const zustandMember = (target: Value, key: string): Value | undefined => {
  if (target.kind !== "api" || target.name !== "zustand:boundStore") return undefined
  const name = key === "setState" ? "set" : key === "getState" || key === "getInitialState" ? key : undefined
  return name === undefined ? undefined : api(`zustand:${name}`, target.receiver)
}

export const zustandCall = async (
  rt: Runtime,
  state: RunState,
  frame: Frame,
  node: TsNode,
  target: Extract<Value, { kind: "api" }>,
  args: readonly Value[]
): Promise<readonly Outcome<Value>[] | undefined> => {
  const first = args[0] ?? UNDEFINED
  if (target.name === "zustand:create") {
    if (first.kind === "literal" && first.value === undefined) return done(state, target)
    const store = heapAlloc(state, "object")
    return await chain(await invoke(rt, state, frame, node, first, [api("zustand:set", store), api("zustand:getState", store)]), async (next, initial) => {
      writeMember(next, store, STATE, initial, node)
      writeMember(next, store, `${STATE}:initial`, initial, node)
      return done(next, api("zustand:boundStore", store))
    })
  }
  const store = target.receiver
  if (store === undefined || !target.name.startsWith("zustand:")) return undefined
  if (target.name === "zustand:getInitialState") return done(state, await readMember(rt, state, store, `${STATE}:initial`, node))
  const current = await readMember(rt, state, store, STATE, node)
  if (target.name === "zustand:getState") return done(state, current)
  if (target.name === "zustand:boundStore") {
    return first.kind === "literal" && first.value === undefined ? done(state, current) : await invoke(rt, state, frame, node, first, [current])
  }
  if (target.name !== "zustand:set") return undefined
  const result = first.kind === "function" ? await invoke(rt, state, frame, node, first, [current]) : done(state, first)
  return await chain(
    result,
    async (next, partial) =>
      await chain(choose(next, calc("same", current, partial)), async (ready, equal) => {
        if (equal) return done(ready, UNDEFINED)
        const explicit = args[1]
        const replace = explicit === undefined ? done(ready, concrete(partial).kind !== "heap") : choose(ready, explicit)
        return await chain(replace, async (out, whole) => {
          const before = propertyEntries(out, current)
          const after = propertyEntries(out, partial)
          if (!whole && (before === undefined || after === undefined)) {
            gap(out, node, "Zustand partial state has unresolved own fields.")
            return done(out, UNDEFINED)
          }
          const merged = whole ? partial : heapAlloc(out, "object", [...(before ?? []), ...(after ?? [])])
          writeMember(out, store, STATE, merged, node)
          return done(out, UNDEFINED)
        })
      })
  )
}

export const dirtyStoreFibers = async (before: TreePath, after: RunState): Promise<readonly Outcome<ReadonlySet<string>>[]> => {
  const altered = (after.events ?? []).some((item) => item.kind === "write" && item.address.endsWith(`,"${STATE}"]`))
  let pending: readonly Outcome<ReadonlySet<string>>[] = done(after, new Set<string>())
  if (!altered) return pending
  for (const fiber of before.fibers)
    for (const call of calls(fiber.renderEvents)) {
      if (call.target.kind !== "api" || apiName(call.target) !== "zustand:boundStore") continue
      const target = call.target
      pending = await chain(
        pending,
        async (state, dirty) =>
          await chain(
            await invoke(fiber.rt, fork(before.state), call.frame, call.node, target, call.args),
            async (_prev, left) =>
              await chain(
                await invoke(fiber.rt, state, call.frame, call.node, target, call.args),
                async (next, right) => await chain(choose(next, calc("same", left, right)), async (ready, equal) => done(ready, equal ? dirty : new Set([...dirty, fiber.id])))
              )
          )
      )
    }
  return pending
}

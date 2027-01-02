import { limitPaths } from "../../react/execute"
import { chain, done, gap, literal, type Element, type Outcome, type RunState, type Value } from "../../react/model"
import { choose, concrete } from "../../react/values"
import { keyOf, sameKey } from "./react-keys"

export interface SiblingSlot {
  readonly parent: string
  readonly ancestors: readonly Element[]
  readonly node: Element
  readonly position: number
  readonly keyed: boolean
  readonly key: Value
  readonly id: string
}

type Placement = { readonly at: string; readonly slot?: SiblingSlot }

/** Match within one sibling set. Unkeyed positions and explicit string keys
 * are disjoint. The enclosing lineage still has to preserve element types
 * and parent identity before this address can reuse a mounted instance. */
export const placeChild = async (
  state: RunState,
  parent: string,
  ancestors: readonly Element[],
  child: Value,
  position: number,
  prior: readonly SiblingSlot[],
  current: readonly SiblingSlot[]
): Promise<readonly Outcome<Placement>[]> => {
  const node = concrete(child)
  const index = parent + "/" + position
  if (node.kind !== "jsx") return done(state, { at: index })
  const key = keyOf(node)
  if (!key) return done(state, { at: index, slot: { id: index, parent, ancestors, node, position, key: literal(position), keyed: false } })
  const old = prior.filter((item) => item.keyed && item.parent === parent)
  const assigned = new Set(current.filter((item) => item.parent === parent).map((item) => item.id))
  const reserved = new Set([...assigned, ...old.map((item) => item.id)])
  let id = position
  while (reserved.has(parent + "/key" + id)) id++
  const fresh = parent + "/key" + id
  // Keep every feasible matching branch. In particular two symbolic keys
  // may be equal even when their source expressions are different.
  let matches: readonly Outcome<string | undefined>[] = done(state, undefined)
  for (const candidate of old) {
    matches = limitPaths(
      await chain(
        matches,
        async (path, match) =>
          await chain(choose(path, sameKey(candidate.key, key)), async (next, equal) => {
            if (!equal) return done(next, match)
            if (match !== undefined || assigned.has(candidate.id)) {
              gap(next, node.node, "Duplicate React keys have no unique sibling identity.")
              return done(next, fresh)
            }
            return done(next, candidate.id)
          })
      ),
      node.node
    )
  }
  return await chain(matches, async (next, match) => {
    const at = match ?? fresh
    return done(next, { at, slot: { id: at, parent, ancestors, node, position, key, keyed: true } })
  })
}

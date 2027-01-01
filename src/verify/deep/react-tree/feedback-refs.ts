import { limitPaths } from "../../react/execute"
import { clearHostBinding, hostBinding } from "../../react/host-events"
import { chain, done, literal, type Outcome, type RunState } from "../../react/model"
import { calc, choose, concrete } from "../../react/values"
import type { Attached } from "./commit-runtime"
import type { FeedbackState } from "./feedback-schedule"
import { sameLineage } from "./react-keys"
import type { HostElement, TreePath } from "./runtime"

export interface RefPlan {
  readonly keep: ReadonlyMap<string, Attached>
  readonly connect: readonly HostElement[]
  readonly disconnect: readonly Attached[]
}

/** Refs and events share a host identity. Even an unchanged ref must
 * detach on deletion, while an unchanged host can receive another ref. */
export const planRefs = async (state: RunState, tree: TreePath, previous?: FeedbackState): Promise<readonly Outcome<RefPlan>[]> => {
  const wanted = new Map(tree.hosts.map((host) => [host.id, host]))
  const prior = new Map(previous?.tree.hosts.map((host) => [host.id, host]))
  let plans: readonly Outcome<RefPlan>[] = done(state, { keep: new Map(), connect: [], disconnect: [] })
  for (const id of new Set([...prior.keys(), ...wanted.keys()])) {
    const old = prior.get(id),
      next = wanted.get(id)
    const attachment = previous?.attachments?.get(id)
    const ref = next && !next.hidden ? next.node.props.get("ref") : undefined
    if (!ref && !attachment && !hostBinding(state, id)) continue
    const retained = old && next?.fiber.reused ? sameLineage(old.lineage, next.lineage) : literal(false)
    plans = limitPaths(
      await chain(
        plans,
        async (path, plan) =>
          await chain(choose(path, retained), async (chosen, kept) => {
            if (!kept) clearHostBinding(chosen, id)
            const same = kept && attachment && ref ? calc("same", concrete(ref), attachment.ref) : literal(false)
            return await chain(choose(chosen, same), async (after, equal) => {
              if (equal && attachment && next) return done(after, { ...plan, keep: new Map(plan.keep).set(id, { ...attachment, host: next, fiber: next.fiber }) })
              return done(after, {
                ...plan,
                connect: ref && next ? [...plan.connect, next] : plan.connect,
                disconnect: attachment ? [...plan.disconnect, attachment] : plan.disconnect,
              })
            })
          })
      ),
      next?.node.node ?? old!.node.node
    )
  }
  return plans
}

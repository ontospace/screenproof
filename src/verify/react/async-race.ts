import { findPathWitness, type ReactEvidence } from "./evidence"
import { applyBatch, commit, renderUntilCommit, withTask, type CommittedOutcome } from "./lifecycle"
import { describeValue, finding, fork, line, type Deferred, type RunState, type Runtime, type SetterEvent } from "./model"
import { activeDeferred } from "./resources"
import { calc, hasOpaque, knownSame } from "./values"

const RULE = "react/async-unmount-race" as const
const MAX_JOBS = 8
const MAX_PATHS = 96

interface Progress {
  readonly traces: Set<string>
  readonly take: () => boolean
  readonly gap: (why: string) => void
}

/** Flush the actual setter queue and commit any resulting effects before
 * allowing another external request to finish. Do not discard cleanup writes. */
export const flushEffectUpdates = async function* (rt: Runtime, row: CommittedOutcome, work: Progress, depth = 0): AsyncGenerator<CommittedOutcome> {
  if (!row.state.updates.length) {
    yield row
    return
  }
  if (!work.take()) return
  if (depth === MAX_JOBS) return work.gap("pending updates did not settle before the next request")
  for (const batch of await applyBatch(rt, fork(row.state), false)) {
    if (batch.kind !== "done") {
      work.gap("pending update did not complete")
      continue
    }
    if (!batch.value.changed.length) {
      yield { ...row, state: batch.state }
      continue
    }
    for (const next of await renderUntilCommit(rt, batch.state, row.commit.args)) {
      if (next.kind !== "done") {
        work.gap("pending render did not complete")
        continue
      }
      for (const entry of await commit(rt, next.state, next.value, row.commit.installed)) {
        if (entry.kind === "done") yield* flushEffectUpdates(rt, { state: entry.state, commit: entry.value }, work, depth + 1)
        else work.gap("pending effect did not complete")
      }
    }
  }
}

const pending = (s: RunState, t: Deferred) =>
  t.external !== undefined && !s.settled.has(t.external) && activeDeferred(s, t) && (t.network === undefined || s.resources.get(t.network)?.active === true)

interface Arrival {
  readonly row: CommittedOutcome
  readonly writes: readonly SetterEvent[]
}

// A response owns its continuations, not all other pending requests from its
// effect. Drain the microtask chain in queue order before committing writes.
const arrive = async function* (rt: Runtime, start: CommittedOutcome, task: Deferred, work: Progress, depth = 0, queue: readonly Deferred[] = []): AsyncGenerator<Arrival> {
  if (!work.take()) return
  if (depth === MAX_JOBS) return work.gap("one request required more than " + MAX_JOBS + " continuations")
  const steps = await withTask(start.state, task, "callback")
  if (!steps.length) work.gap("a request had no modeled settlement")
  for (const result of steps) {
    if (result.kind !== "done") {
      work.gap("a response callback did not complete")
      continue
    }
    const next = result.state
    const ready = [...queue]
    for (const t of next.deferred) {
      if (!t.causal || t.resource || t.owner !== task.owner || !activeDeferred(next, t)) continue
      if (t.external && !next.settled.has(t.external)) continue
      if (!start.state.deferred.includes(t) || !activeDeferred(start.state, t) || (t.external && !start.state.settled.has(t.external))) ready.push(t)
    }
    if (ready.length) {
      yield* arrive(rt, { state: next, commit: start.commit }, ready[0]!, work, depth + 1, ready.slice(1))
      continue
    }
    const writes = next.updates.filter((u) => u.owner === task.owner && u.phase === "callback")
    for await (const row of flushEffectUpdates(rt, { state: next, commit: start.commit }, work)) yield { row, writes }
  }
}

const site = (t: Deferred) => "line " + line(t.node) + (t.response ? " for " + t.response.key : "")

// An older response must write the same live queue after its replacement
// commits. A detached setter and two equal queue results do not qualify.
export const compareResponses = async (rt: Runtime, evidence: ReactEvidence, start: CommittedOutcome, work: Progress) => {
  const s = start.state
  for (const early of s.deferred) {
    if (!pending(s, early) || !early.owner) continue
    const slot = s.retiredEffects.get(early.owner)
    const replacement = slot && start.commit.installed.get(slot)
    if (!replacement) continue
    for (const late of s.deferred) {
      if (late.owner !== replacement.owner || !pending(s, late) || early.external === late.external) continue
      const modeled = early.response && late.response && early.response.provider === late.response.provider && early.response.key !== late.response.key
      if (!modeled && (!early.network || !late.network)) {
        work.gap("the external requests need a provider model to distinguish their results and completion order")
        continue
      }
      const order = "mount -> dependency change -> cleanup -> newer request at " + site(late) + " finishes first -> older request at " + site(early) + " finishes last"
      for await (const current of arrive(rt, start, late, work)) {
        const live = current.row.state
        if (!pending(live, early) || live.retiredEffects.has(replacement.owner)) {
          work.gap("the competing effects changed before both responses were delivered")
          continue
        }
        for await (const stale of arrive(rt, current.row, early, work)) {
          const final = stale.row.state
          const choices = [...final.choices.values()]
          const holes = [...final.gaps.values()].filter((g) => !g.rule || g.rule === RULE)
          const opaque = choices.find((g) => hasOpaque(g.test))
          if (final.retiredEffects.has(replacement.owner) || holes.length || opaque) {
            for (const hole of holes) work.gap("line " + line(hole.node) + ": " + hole.reason)
            if (opaque) work.gap("the competing updates depend on an unresolved guard: " + describeValue(opaque.test).slice(0, 180))
            if (final.retiredEffects.has(replacement.owner)) work.gap("the replacement effect was retired before comparison")
            continue
          }
          const schedule = final.trace.slice(s.trace.length).join(" -> ")
          work.traces.add(order + " -> " + schedule)
          const slots = new Set(current.writes.map((w) => w.slot))
          // A callback can overwrite its own earlier write in the same batch.
          for (const update of [...stale.writes].reverse()) {
            const key = update.slot
            if (!slots.delete(key)) continue
            const before = live.stateSlots.get(key)
            const after = final.stateSlots.get(key)
            if (!before || !after || hasOpaque(before) || hasOpaque(after)) {
              work.gap("the competing writes did not have comparable live values")
              continue
            }
            const replay = findPathWitness(choices, [{ test: calc("same", before, after), positive: false }])
            if (!replay) {
              if (knownSame(before, after) !== true) work.gap("distinct final state could not be replayed")
              continue
            }
            evidence.add(
              finding(
                rt,
                update.node,
                "async-unmount-race",
                "error",
                "A response from the previous effect overwrites state committed by the newer request.",
                "bounded-model-checked",
                order + " -> " + update.node.getText() + "; " + schedule + (replay.inputs ? " with " + replay.inputs : "")
              )
            )
          }
        }
      }
    }
  }
}

export const responseProgress = (evidence: ReactEvidence): Progress => {
  let remaining = MAX_PATHS
  const gap = (why: string) => evidence.incomplete(RULE, why)
  return {
    traces: new Set<string>(),
    gap,
    take() {
      if (remaining-- > 0) return true
      gap("response order search exceeded " + MAX_PATHS + " transitions")
      return false
    },
  }
}

/** Explore a parent update as well as dependency changes caused by actual
 * event and effect commits. All branches share the same exploration limit. */
export const checkResponseOrder = async (rt: Runtime, evidence: ReactEvidence, initial: readonly CommittedOutcome[], reachable: readonly CommittedOutcome[]) => {
  if (rt.options.enabledRuleIds && !rt.options.enabledRuleIds.has(RULE)) return
  const work = responseProgress(evidence)
  const gap = work.gap
  for (const row of reachable) {
    if (!row.state.retiredEffects.size || !row.state.deferred.some((t) => t.owner && row.state.retiredEffects.has(t.owner) && pending(row.state, t))) continue
    for await (const before of flushEffectUpdates(rt, row, work)) await compareResponses(rt, evidence, before, work)
  }
  for (const mount of initial) {
    if (
      !rt.component.fn.parameters.length ||
      !mount.state.deferred.some((t) => pending(mount.state, t) && [...mount.commit.installed.values()].some((e) => e.owner === t.owner && e.effect.deps?.length !== 0))
    )
      continue
    for await (const before of flushEffectUpdates(rt, mount, work)) {
      if (!work.take()) return
      for (const next of await renderUntilCommit(rt, fork(before.state))) {
        if (next.kind !== "done") {
          gap("a parent update did not finish rendering")
          continue
        }
        for (const change of await commit(rt, next.state, next.value, before.commit.installed)) {
          if (change.kind !== "done") {
            gap("replacement effect did not complete")
            continue
          }
          for await (const row of flushEffectUpdates(rt, { state: change.state, commit: change.value }, work)) await compareResponses(rt, evidence, row, work)
        }
      }
    }
  }
  if (work.traces.size) evidence.checked(RULE, work.traces.size, "bounded-model-checked")
}

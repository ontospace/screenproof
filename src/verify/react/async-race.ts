import { findPathWitness, type ReactEvidence } from "./evidence"
import { applyBatch, commit, renderUntilCommit, withTask, type CommittedOutcome } from "./lifecycle"
import { finding, fork, loc, type Deferred, type RunState, type Runtime, type SetterEvent } from "./model"
import { activeDeferred } from "./resources"
import { calc, hasOpaque, knownSame } from "./values"

const RULE = "react/async-unmount-race" as const
const MAX_JOBS = 8
const MAX_PATHS = 96

interface Progress {
  readonly remaining: number
  readonly take: () => boolean
  readonly gap: (why: string) => void
}

/** Flush the actual setter queue and commit any resulting effects before
 * allowing another external request to finish. Do not discard cleanup writes. */
const flush = async function* (rt: Runtime, row: CommittedOutcome, work: Progress, depth = 0): AsyncGenerator<CommittedOutcome> {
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
        if (entry.kind === "done") yield* flush(rt, { state: entry.state, commit: entry.value }, work, depth + 1)
        else work.gap("pending effect did not complete")
      }
    }
  }
}

const pending = (s: RunState, t: Deferred) =>
  t.external !== undefined && !s.settled.has(t.external) && activeDeferred(s, t) && (t.network === undefined || s.resources.get(t.network)?.active === true)

const arrive = async function* (rt: Runtime, start: CommittedOutcome, task: Deferred, work: Progress, depth = 0): AsyncGenerator<{ row: CommittedOutcome; update: SetterEvent }> {
  if (!work.take()) return
  if (depth === MAX_JOBS) return work.gap("one request required more than " + MAX_JOBS + " continuations")
  for (const result of await withTask(start.state, task, "callback")) {
    const writes = result.state.updates.filter((u) => u.owner === task.owner && u.phase === "callback")
    for await (const row of flush(rt, { state: result.state, commit: start.commit }, work)) {
      for (const update of writes) yield { row, update }
      for (const more of row.state.deferred)
        if (more.owner === task.owner && more.causal && !more.resource && activeDeferred(row.state, more)) yield* arrive(rt, row, more, work, depth + 1)
    }
  }
}

// Compare the two commits of a *single mounted instance*. The older
// request must actually write the live slot written by its replacement.
// A stale callback alone, or two equal queue results, do not prove a race.
const compare = async (rt: Runtime, evidence: ReactEvidence, start: CommittedOutcome, work: Progress) => {
  const s = start.state
  for (const early of s.deferred) {
    if (!pending(s, early) || !early.owner) continue
    const slot = s.retiredEffects.get(early.owner)
    const replacement = slot && start.commit.installed.get(slot)
    if (!replacement) continue
    for (const late of s.deferred) {
      if (late.owner !== replacement.owner || !pending(s, late) || early.external === late.external) continue
      // Two unknown calls may return the same cached promise or an
      // invariant value. Independent settlements require a model.
      if (!early.network || !late.network) {
        work.gap("the external requests need a provider model to distinguish their results and completion order")
        continue
      }
      for await (const current of arrive(rt, start, late, work)) {
        const live = current.row.state
        const key = current.update.slot
        if (!live.stateSlots.has(key) || !pending(live, early) || live.retiredEffects.has(replacement.owner)) continue
        for await (const stale of arrive(rt, current.row, early, work)) {
          if (stale.update.slot !== key) continue
          const final = stale.row.state
          const before = live.stateSlots.get(key)
          const after = final.stateSlots.get(key)
          if (!before || !after || final.retiredEffects.has(replacement.owner)) continue
          const choices = [...final.choices.values()]
          if ([...final.gaps.values()].some((g) => !g.rule || g.rule === RULE) || choices.some((g) => hasOpaque(g.test)) || hasOpaque(before) || hasOpaque(after)) {
            work.gap("the competing updates depend on an unresolved guard or response")
            continue
          }
          const replay = findPathWitness(choices, [{ test: calc("same", before, after), positive: false }])
          if (!replay) {
            if (knownSame(before, after) !== true) work.gap("distinct final state could not be replayed")
            continue
          }
          const schedule = final.trace.slice(s.trace.length).join(" -> ")
          evidence.add(
            finding(
              rt,
              stale.update.node,
              "async-unmount-race",
              "error",
              "A response from the previous effect overwrites state committed by the newer request.",
              "bounded-model-checked",
              "mount -> dependency change -> cleanup -> newer request at " +
                loc(late.node) +
                " finishes first -> older request at " +
                loc(early.node) +
                " finishes last -> " +
                stale.update.node.getText() +
                "; " +
                schedule +
                (replay.inputs ? " with " + replay.inputs : "")
            )
          )
        }
      }
    }
  }
}

/** Explore a parent update as well as dependency changes caused by actual
 * event and effect commits. All branches share the same exploration limit. */
export const checkResponseOrder = async (rt: Runtime, evidence: ReactEvidence, initial: readonly CommittedOutcome[], reachable: readonly CommittedOutcome[]) => {
  if (rt.options.enabledRuleIds && !rt.options.enabledRuleIds.has(RULE)) return
  let remaining = MAX_PATHS
  const gap = (why: string) => evidence.incomplete(RULE, why)
  const work: Progress = {
    get remaining() {
      return remaining
    },
    gap,
    take() {
      if (remaining-- > 0) return true
      gap("response order search exceeded " + MAX_PATHS + " transitions")
      return false
    },
  }
  for (const row of reachable) {
    if (!row.state.retiredEffects.size || !row.state.deferred.some((t) => t.owner && row.state.retiredEffects.has(t.owner) && pending(row.state, t))) continue
    for await (const before of flush(rt, row, work)) await compare(rt, evidence, before, work)
  }
  for (const mount of initial) {
    if (
      !rt.component.fn.parameters.length ||
      !mount.state.deferred.some((t) => pending(mount.state, t) && [...mount.commit.installed.values()].some((e) => e.owner === t.owner && e.effect.deps?.length !== 0))
    )
      continue
    for await (const before of flush(rt, mount, work)) {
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
          for await (const row of flush(rt, { state: change.state, commit: change.value }, work)) await compare(rt, evidence, row, work)
        }
      }
    }
  }
  if (work.remaining < MAX_PATHS) evidence.checked(RULE, 1, "bounded-model-checked")
}

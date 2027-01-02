import type { EngineReceipt } from "../../receipt"
import { findPathWitness, type ReactEvidence } from "./evidence"
import { decideFloatPaths, type DecisionOptions } from "./fp"
import { applyBatch, unmount, withTask, type CommittedOutcome } from "./lifecycle"
import { describeValue, finding, fork, loc, type Deferred, type Resource, type RunState, type Runtime } from "./model"
import { replayValue } from "./scalar-domains"
import { activeDeferred, resourceDescription } from "./resources"
import { atomLeaves, calc, concrete, hasOpaque, knownSame, ownStateReads } from "./values"

const RULE_ASYNC = "react/async-unmount-race" as const
const RULE_STRICT = "react/strict-mode-idempotency" as const
const RULE_BATCH = "react/lost-updates" as const
const SCHEDULE_LIMIT = 96
const JOB_LIMIT = 8

const hasGap = (state: RunState, rule: string): boolean => [...state.gaps.values()].some((g) => g.rule === undefined || g.rule === rule)

export const emulateTasks = async (
  initial: RunState,
  mode: "callback" | "after-unmount",
  include: (task: Deferred) => boolean,
  each: (state: RunState, task?: Deferred) => Promise<unknown>,
  onBound: () => void,
  maxJobs = JOB_LIMIT
): Promise<void> => {
  const todo = [{ state: fork(initial), steps: 0 }]
  let examined = 0
  while (todo.length > 0 && examined++ < SCHEDULE_LIMIT) {
    const { state, steps } = todo.shift()!
    const active = state.deferred.filter((d) => activeDeferred(state, d) && include(d))
    if (active.length === 0) {
      await each(state)
      continue
    }
    if (steps === maxJobs) {
      onBound()
      continue
    }
    for (const task of active) {
      for (const result of await withTask(state, task, mode)) {
        if (result.kind === "await") {
          onBound()
          continue
        }
        await each(result.state, task)
        todo.push({ state: result.state, steps: steps + 1 })
      }
    }
  }
  if (todo.length > 0) onBound()
}

export const checkEffectsLifecycle = async (rt: Runtime, evidence: ReactEvidence, starts: readonly CommittedOutcome[]): Promise<void> => {
  const countedResources = new Set<string>()
  const countedTasks = new Set<string>()
  const inspectResources = (state: RunState, include: (resource: Resource) => boolean): void => {
    for (const resource of state.resources.values()) {
      if (!resource.active || !include(resource)) continue
      const replay = findPathWitness(state.choices.values())
      if (hasGap(state, RULE_STRICT) || replay === undefined || [...state.choices.values()].some((f) => hasOpaque(f.test))) {
        evidence.incomplete(RULE_STRICT, "could not replay an open resource with all cleanup paths resolved")
        continue
      }
      evidence.add(
        finding(
          rt,
          resource.node,
          "strictmode-resource-leak",
          "error",
          `Effect cleanup leaves a live ${resource.family} acquired by ${resource.api}.`,
          "static-ir-proved",
          `setup: ${resourceDescription(resource)}; cleanup: ${resource.id} remains active${replay.inputs ? `; ${replay.inputs}` : ""}`
        )
      )
    }
  }
  const observations = new Map<string, ReturnType<typeof finding>>()
  const inspectDeferred = async (after: RunState, include: (task: Deferred) => boolean, reset: string): Promise<void> => {
    after.updates = []
    await emulateTasks(
      after,
      "after-unmount",
      include,
      async (ended, task) => {
        evidence.gaps([ended], [RULE_ASYNC])
        if (task !== undefined) countedTasks.add(loc(task.node))
        const uses = ended.updates.filter((u) => u.phase === "after-unmount")
        if (uses.length === 0) return
        const replay = findPathWitness(ended.choices.values())
        for (const use of uses) {
          if (replay === undefined || hasGap(ended, RULE_ASYNC)) {
            evidence.incomplete(RULE_ASYNC, "setter after effect cleanup depends on unresolved guard behavior")
            continue
          }
          const newFacts = [...ended.choices.entries()].filter(([k]) => !after.choices.has(k)).map(([, choice]) => choice)
          if (newFacts.some((f) => hasOpaque(f.test))) {
            evidence.incomplete(RULE_ASYNC, "setter after effect cleanup depends on an opaque guard")
            continue
          }
          if (!ended.stateSlots.has(use.slot)) {
            evidence.incomplete(RULE_ASYNC, "the setter belongs to an unknown component instance")
            continue
          }
          // React discards writes to an unmounted hook queue. If cleanup
          // only retired the effect, the instance still owns the queue.
          // checkResponseOrder checks for a live overwrite separately.
          const detached = reset === "cleanup"
          const id = loc(use.node)
          if (detached && observations.has(id)) continue
          observations.set(id, {
            queue: detached ? "detached" : "mounted",
            ...finding(
              rt,
              use.node,
              "async-unmount-race",
              "info",
              detached
                ? "The local setter runs after unmount and cannot render the detached instance."
                : "A retired effect reaches a setter on a mounted instance. This trace alone does not establish an overwrite.",
              "static-ir-proved",
              `mount${reset === "cleanup" && ended.trace.includes("unmount") ? "" : ` -> ${reset}`}${ended.trace.length > 0 ? ` -> ${ended.trace.join(" -> ")}` : ""} -> ${use.node.getText()}${replay.inputs ? ` with ${replay.inputs}` : ""}`
            ),
          })
        }
      },
      () => evidence.incomplete(RULE_ASYNC, `post-cleanup schedule exceeded ${JOB_LIMIT} continuations or ${SCHEDULE_LIMIT} paths`)
    )
  }
  const checkUnmount = async (start: CommittedOutcome, state: RunState): Promise<void> => {
    for (const resource of state.resources.values()) countedResources.add(loc(resource.node))
    for (const task of state.deferred) countedTasks.add(loc(task.node))
    for (const outcome of await unmount(rt, fork(state), start.commit)) {
      if (outcome.kind === "await") {
        evidence.incomplete(RULE_STRICT, "cleanup suspended asynchronously")
        evidence.incomplete(RULE_ASYNC, "cleanup suspended asynchronously")
        continue
      }
      const after = outcome.state
      evidence.gaps([after], [RULE_ASYNC, RULE_STRICT])
      inspectResources(after, () => true)
      // unmount() has already added this transition to the schedule trace.
      await inspectDeferred(after, () => true, "cleanup")
    }
  }
  for (const start of starts) {
    if (start.state.retiredEffects.size > 0) {
      const old = fork(start.state)
      inspectResources(old, (r) => r.owner !== undefined && old.retiredEffects.has(r.owner))
      await inspectDeferred(old, (t) => t.owner !== undefined && old.retiredEffects.has(t.owner), "dependency change -> cleanup")
    }
    await checkUnmount(start, start.state)
    if (start.state.deferred.length > 0) {
      const scheduled = new Set<string>()
      await emulateTasks(
        start.state,
        "callback",
        () => true,
        async (active, task) => {
          if (task === undefined && active.trace.length === 0) return
          const order = active.trace.join(" -> ")
          const key = `${order}:${[...active.choices].map(([k, v]) => `${k}=${v.positive}`).join(",")}`
          if (scheduled.has(key)) return
          scheduled.add(key)
          await checkUnmount(start, active)
        },
        () => {
          evidence.incomplete(RULE_ASYNC, `cleanup interleavings exceeded ${JOB_LIMIT} continuations or ${SCHEDULE_LIMIT} paths`)
          evidence.incomplete(RULE_STRICT, `cleanup interleavings exceeded ${JOB_LIMIT} continuations or ${SCHEDULE_LIMIT} paths`)
        }
      )
    }
  }
  for (const note of observations.values())
    if (!evidence.findings.some((f) => f.code === note.code && f.fileName === note.fileName && f.column === note.column && f.line === note.line)) evidence.add(note)
  evidence.checked(RULE_STRICT, countedResources.size)
  evidence.checked(RULE_ASYNC, countedTasks.size)
}

interface BatchWork {
  readonly state: RunState
  readonly turn: string
}
export const checkBatches = async (rt: Runtime, options: DecisionOptions, evidence: ReactEvidence, initial: readonly RunState[]): Promise<readonly EngineReceipt[]> => {
  const receipts: EngineReceipt[] = []
  const examined = new Set<string>()
  const all: BatchWork[] = []
  for (const state of initial) {
    const steps = state.dispatchTrace
    all.push({ state, turn: steps && steps.length > 1 ? "one React batch (" + steps.join(" -> ") + ")" : "one React batch" })
    if (state.deferred.length === 0) continue
    await emulateTasks(
      state,
      "callback",
      (task) => task.causal,
      async (later, task) => {
        if (task !== undefined) all.push({ state: fork(later), turn: later.trace.join(" -> ") })
      },
      () => {
        if (state.updates.length > 0 || state.deferred.length > 0) evidence.incomplete(RULE_BATCH, "asynchronous batch search exceeded its schedule bound")
      }
    )
  }

  for (const { state, turn } of all) {
    evidence.gaps([state], [RULE_BATCH])
    const updates = state.updates
    if (updates.length === 0) continue
    for (const update of updates) {
      const id = loc(update.node)
      if (!examined.has(id)) {
        evidence.checked(RULE_BATCH)
        examined.add(id)
      }
    }
    const slots = new Set(updates.filter((u) => ownStateReads(u.value, u.slot)).map((u) => u.slot))
    if (slots.size === 0 || updates.length < 2) continue
    for (const out of await applyBatch(rt, fork(state), true)) {
      if (out.kind !== "done") {
        evidence.incomplete(RULE_BATCH, "replacement or updater queue did not complete")
        continue
      }
      for (const candidate of out.value.comparisons) {
        const { actual, sequential, slot, site } = candidate
        if (!slots.has(slot) || knownSame(actual, sequential) === true || hasGap(out.state, RULE_BATCH)) continue
        const facts = [...out.state.choices.values()]
        const goal = { test: calc("same", actual, sequential), positive: false }
        const witness = findPathWitness(facts, [goal])
        const opaque = hasOpaque(actual) || hasOpaque(sequential) || facts.some((f) => hasOpaque(f.test))
        const symbolic = atomLeaves(actual).length > 0 || atomLeaves(sequential).length > 0
        if (witness === undefined || opaque || (symbolic && options.runSmt !== undefined && rt.options.skipSmt !== true)) {
          const decision = await decideFloatPaths(rt, options, RULE_BATCH, facts, [goal], "witness")
          if (decision.status === "unsat") continue
          if (decision.status === "sat" && decision.receipt !== undefined && decision.assignments !== undefined) {
            const replacement = replayValue(actual, decision.assignments)
            const functional = replayValue(sequential, decision.assignments)
            evidence.add(
              finding(
                rt,
                site,
                "batched-lost-update",
                "error",
                "React's batched replacements lose a state update that the sequential updater queue preserves.",
                "smt-proved",
                `${turn}: replacement queue yields ${describeValue(replacement)}; functional queue yields ${describeValue(functional)}${decision.witness ? ` with ${decision.witness}` : ""}`
              )
            )
            receipts.push(decision.receipt)
            continue
          }
          if (witness === undefined || opaque) {
            evidence.incomplete(RULE_BATCH, decision.status === "inconclusive" ? decision.reason : "no concrete batch witness replayed")
            continue
          }
        }
        evidence.add(
          finding(
            rt,
            site,
            "batched-lost-update",
            "error",
            `React's batched replacements lose a state update that the sequential updater queue preserves.`,
            "static-ir-proved",
            `${turn}: replacement queue yields ${describeValue(concrete(actual))}; functional queue yields ${describeValue(concrete(sequential))}${witness.inputs ? ` with ${witness.inputs}` : ""}`
          )
        )
      }
    }
  }
  return receipts
}

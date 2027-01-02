import type { EngineReceipt, ProofLevel } from "../../receipt"
import { findPathWitness, type ReactEvidence } from "./evidence"
import { decideFloatPaths, type DecisionOptions } from "./fp"
import { applyBatch, commit, render, renderUntilCommit, withTask, type CommittedOutcome } from "./lifecycle"
import { atom, chain, describeValue, finding, fork, literal, type Choice, type Outcome, type RunState, type Runtime, type Value } from "./model"
import { activeDeferred } from "./resources"
import type { EffectTerminationLattice } from "./types"
import { calc, concrete, valueKey, hasOpaque } from "./values"

interface RankingResult {
  readonly level?: ProofLevel
  readonly witness?: string
  readonly reason?: string
  readonly receipts: readonly EngineReceipt[]
}
interface Transition {
  readonly before: Value
  readonly after: Value
  readonly facts: readonly Choice[]
}
interface Bounds {
  readonly cut: number
  readonly side: "below" | "above"
}

const RULE = "react/effect-termination" as const
// This is the checked cascade property, independent of the depth at
// which we switch to induction. It follows the nested-update budget in
// React 19.2 ReactFiberWorkLoop, not a claim of mathematical divergence.
// The first update establishes the root, subsequent commits increment
// its nesting counter, and the guard checks > 50 on the next dispatch.
// Cold React DOM development replays allow 52 dispatches, guard on 53.
const UPDATE_BUDGET = 52
const MAX_PATHS = 768
const TASK_LIMIT = 16

const numeric = (v: Value): boolean => {
  const a = concrete(v)
  return (
    (a.kind === "literal" && typeof a.value === "number") ||
    (a.kind === "atom" && a.type === "number") ||
    (a.kind === "calc" && ["+", "-", "*", "/", "trunc", "floor", "ceil", "abs"].includes(a.op) && a.args.every(numeric))
  )
}

const cutCandidates = (transitions: readonly Transition[]): Bounds[] => {
  const values = new Set<number>([0])
  for (const transition of transitions)
    for (const { test } of transition.facts) {
      if (test.kind !== "calc" || !["<", ">", "<=", ">="].includes(test.op)) continue
      for (const arg of test.args) {
        const v = concrete(arg)
        if (v.kind === "literal" && typeof v.value === "number" && Number.isFinite(v.value)) values.add(v.value)
      }
    }
  return [...values].slice(0, 8).flatMap((cut) => [
    { cut, side: "above" },
    { cut, side: "below" },
  ])
}

const exactReduction = (transition: Transition, bound: Bounds): boolean => {
  const { before, after, facts } = transition
  if (after.kind !== "calc" || !["+", "-"].includes(after.op) || after.args.length !== 2 || valueKey(after.args[0]!) !== valueKey(before)) return false
  const delta = concrete(after.args[1]!)
  if (delta.kind !== "literal" || typeof delta.value !== "number" || !Number.isFinite(delta.value)) return false
  const d = after.op === "-" ? -delta.value : delta.value
  // Correctly rounded FP addition is monotone. With a nonzero directed step, any changed
  // representable value moves in that direction, except a possible change of zero sign.
  // The side bound excludes both signed zeros on each updating path.
  if (!(bound.side === "above" ? d < 0 && bound.cut >= 0 : d > 0 && bound.cut <= 0)) return false
  const assumption = calc(bound.side === "above" ? ">" : "<", before, literal(bound.cut))
  const reverse = calc(bound.side === "above" ? "<" : ">", literal(bound.cut), before)
  return facts.some((f) => f.positive && (valueKey(f.test) === valueKey(assumption) || valueKey(f.test) === valueKey(reverse)))
}

const inferRanking = async (rt: Runtime, opts: DecisionOptions, checkpoint: CommittedOutcome, slot: string): Promise<RankingResult> => {
  const start = checkpoint.state.stateSlots.get(slot)
  if (
    start === undefined ||
    !numeric(start) ||
    checkpoint.state.stateSlots.size !== 1 ||
    checkpoint.state.refSlots.size !== 0 ||
    checkpoint.commit.installed.size !== 1 ||
    checkpoint.state.deferred.length !== 0 ||
    [...checkpoint.commit.installed.values()].some((e) => e.cleanup.kind !== "literal" || e.cleanup.value !== undefined)
  )
    return { receipts: [] }

  const seed = fork(checkpoint.state)
  seed.choices = new Map()
  seed.updates = []
  const rank = atom(`rank:${slot}`, "current effect state", "input", "number")
  seed.stateSlots.set(slot, rank)
  const rows = await chain(
    await render(rt, seed, checkpoint.commit.args),
    async (s, rendered) =>
      await chain(
        await commit(rt, s, rendered),
        async (a) =>
          await chain(await applyBatch(rt, a, false), async (b, result) => {
            const next = b.stateSlots.get(slot)
            return [{ kind: "done", state: b, value: { next, changed: result.changed.includes(slot) } }]
          })
      )
  )
  const transitions: Transition[] = []
  for (const row of rows) {
    if (
      row.kind !== "done" ||
      [...row.state.gaps.values()].some((g) => g.rule === undefined || g.rule === RULE) ||
      row.state.stateSlots.size !== 1 ||
      row.state.deferred.length !== 0 ||
      row.value.next === undefined ||
      !numeric(row.value.next)
    )
      return { receipts: [] }
    if (row.value.changed) transitions.push({ before: rank, after: row.value.next, facts: [...row.state.choices.values()] })
  }
  if (transitions.length === 0 || transitions.length > 12) return { receipts: [] }
  const candidates = cutCandidates(transitions)
  const usable = candidates.filter((candidate) =>
    transitions.every((t) => {
      const guarded = calc(candidate.side === "above" ? ">" : "<", rank, literal(candidate.cut))
      return findPathWitness(t.facts, [{ test: guarded, positive: false }]) === undefined
    })
  )
  if (usable.length === 0) return { receipts: [] }
  if (rt.options.skipSmt === true || opts.runSmt === undefined) {
    const exact = usable.find((b) => transitions.every((t) => exactReduction(t, b)) && transitions.some((t) => findPathWitness(t.facts) !== undefined))
    return exact === undefined
      ? { receipts: [], reason: "numeric ranking requires SMT for this transition" }
      : { level: "static-ir-proved", witness: `Every changing IEEE-754 step moves toward the absorbing bound ${exact.cut}`, receipts: [] }
  }
  let inconclusive: string | undefined
  for (const { cut, side } of usable) {
    const receipts: EngineReceipt[] = []
    let allProgress = true
    let oneReachable = false
    for (const transition of transitions) {
      if (findPathWitness(transition.facts) !== undefined) oneReachable = true
      const goals = [calc(side === "above" ? ">" : "<", transition.before, literal(cut)), calc(side === "above" ? "<" : ">", transition.after, transition.before)]
      for (const goal of goals) {
        const decision = await decideFloatPaths(rt, opts, RULE, transition.facts, [{ test: goal, positive: false }], "universal")
        if (decision.status !== "unsat") {
          if (decision.status === "inconclusive") inconclusive = decision.reason
          allProgress = false
          break
        }
        if (decision.receipt !== undefined) receipts.push(decision.receipt)
      }
      if (!allProgress) break
    }
    if (allProgress && oneReachable && receipts.length > 0)
      return {
        level: "smt-proved",
        witness: `Every changing IEEE-754 step moves toward the absorbing bound ${cut}`,
        receipts,
      }
  }
  return { receipts: [], ...(inconclusive !== undefined ? { reason: inconclusive } : {}) }
}

interface Work extends CommittedOutcome {
  readonly depth: number
  readonly tasks: number
  readonly microtask?: boolean
  readonly trail: readonly string[]
  readonly lastSlot?: string
}

const snapshot = (s: RunState): string => [...s.stateSlots.values()].map(describeValue).join(", ")
const cleanGap = (s: RunState): boolean => [...s.gaps.values()].every((g) => g.rule !== RULE && g.rule !== undefined)

export const checkTermination = async (
  rt: Runtime,
  options: DecisionOptions,
  evidence: ReactEvidence,
  starts: readonly CommittedOutcome[]
): Promise<{
  readonly termination: EffectTerminationLattice
  readonly receipts: readonly EngineReceipt[]
  readonly renders: readonly Outcome<unknown>[]
  readonly commits: readonly CommittedOutcome[]
}> => {
  const max = Math.min(32, Math.max(2, rt.options.maxBmcDepth ?? 8))
  const receipts: EngineReceipt[] = []
  const renders: Outcome<unknown>[] = []
  const commits: CommittedOutcome[] = []
  let bounded = 0
  let closed = 0
  let calls = 0
  let ranked: RankingResult | undefined
  let unresolved: string | undefined
  let failed: { readonly witness: string; readonly cycle: readonly string[] } | undefined
  const queue: Work[] = starts.map((entry) => ({ ...entry, depth: 0, tasks: 0, trail: [snapshot(entry.state)] }))
  const effectCount = starts.reduce((maxCount, x) => Math.max(maxCount, x.commit.installed.size), 0)

  while (queue.length > 0 && calls++ < MAX_PATHS && rt.options.signal?.aborted !== true) {
    const work = queue.shift()!
    const a = work.state
    const batch = a.updates
    if (!cleanGap(a)) unresolved ??= "part of the render or effect transition is outside the modeled fragment"
    if (a.updates.length === 0) {
      const tasks = a.deferred.filter((t) => t.causal && activeDeferred(a, t))
      if (tasks.length === 0) {
        closed++
        continue
      }
      if (work.tasks >= TASK_LIMIT) {
        unresolved ??= `causal task limit exceeded (${TASK_LIMIT})`
        continue
      }
      for (const task of tasks)
        for (const b of await withTask(a, task, "callback")) {
          if (b.kind !== "done" && b.kind !== "throw") {
            unresolved ??= "unresolved asynchronous continuation"
            continue
          }
          // A timer supplies a new host event. Its first batch starts a
          // fresh root. Microtasks stay in the current causal chain.
          if (task.resource && a.resources.get(task.resource)?.family === "timer") queue.push({ state: b.state, commit: work.commit, depth: -1, trail: [], tasks: work.tasks + 1 })
          else queue.push({ ...work, state: b.state, tasks: work.tasks + 1, microtask: true })
        }
      continue
    }

    a.phase = "updater"
    for (const out of await applyBatch(rt, a, false)) {
      if (out.kind !== "done") {
        unresolved ??= "state updater did not complete normally"
        continue
      }
      const { state, value } = out
      if (!cleanGap(state)) unresolved ??= "part of the state update queue is outside the modeled fragment"
      if (value.changed.length === 0) {
        if (state.deferred.some((task) => task.causal && activeDeferred(state, task))) queue.push({ ...work, state })
        else closed++
        continue
      }
      const lastSlot = value.changed[0]!
      const trail = [...work.trail, snapshot(state)]
      if (work.depth + 1 === max) {
        bounded++
        const result = await inferRanking(rt, options, { state, commit: work.commit }, lastSlot)
        if (result.level !== undefined) {
          ranked = result
          receipts.push(...result.receipts)
          // A ranking proves eventual convergence, but a finite cascade
          // can still exceed the renderer's nested update limit first.
        }
        if (result.reason !== undefined) unresolved ??= result.reason
      }
      if (work.depth + 1 > UPDATE_BUDGET) {
        const facts = [...state.choices.values()]
        const replay = findPathWitness(facts)
        if (replay === undefined || !cleanGap(state) || facts.some((f) => hasOpaque(f.test))) {
          unresolved ??= "no complete, replayable feedback trace was found within the bound"
          continue
        }
        const input = replay.inputs.length === 0 ? "" : `; inputs ${replay.inputs}`
        const prefix = trail.slice(0, max + 1)
        const site = batch.find((update) => update.slot === lastSlot)?.node ?? rt.component.node
        const current = { witness: `${prefix.join(" -> ")}${input}`, cycle: value.changed.map((key) => state.stateLabels.get(key) ?? key) }
        failed ??= current
        evidence.add(
          finding(
            rt,
            site,
            "effect-infinite-loop",
            "error",
            work.microtask
              ? `Effect and microtask feedback exceeded ${UPDATE_BUDGET} updates without a new host event. The first ${max} steps of the ${work.depth + 1}-step replay are shown.`
              : `React exceeded the ${UPDATE_BUDGET}-update cascade budget. The first ${max} steps of the ${work.depth + 1}-step replay are shown.`,
            "bounded-model-checked",
            current.witness
          )
        )
        continue
      }
      for (const next of await renderUntilCommit(rt, state, work.commit.args)) {
        renders.push({ ...next, state: fork(next.state) })
        if (next.kind !== "done") {
          unresolved ??= "rerender did not return normally"
          continue
        }
        for (const installed of await commit(rt, next.state, next.value, work.commit.installed)) {
          if (installed.kind !== "done") {
            unresolved ??= "effect setup or cleanup did not complete normally"
            continue
          }
          commits.push({ state: fork(installed.state), commit: installed.value })
          queue.push({ state: installed.state, commit: installed.value, depth: work.depth + 1, tasks: 0, ...(work.microtask ? { microtask: true } : {}), trail, lastSlot })
        }
      }
    }
  }
  if (queue.length > 0) unresolved ??= rt.options.signal?.aborted === true ? "React model check was cancelled" : `effect transition limit exceeded (${MAX_PATHS})`
  const checked = effectCount > 0 || starts.some((t) => t.state.updates.length > 0) || renders.length > 0
  if (unresolved !== undefined) {
    evidence.incomplete(RULE, unresolved)
    evidence.add(finding(rt, rt.component.node, "effect-cycle-unresolved", "inconclusive", unresolved, "unverified"))
  }
  if (failed !== undefined) {
    if (checked) evidence.checked(RULE, Math.max(1, effectCount), "bounded-model-checked")
    return {
      termination: { status: "fail", reason: "bmc-counterexample", level: "bounded-model-checked", depth: UPDATE_BUDGET + 1, cycle: failed.cycle, counterexample: failed.witness },
      receipts,
      renders,
      commits,
    }
  }
  if (unresolved !== undefined)
    return {
      termination: { status: "inconclusive", reason: "unresolved-cycle", level: "unverified", cycle: [] },
      receipts,
      renders,
      commits,
    }
  if (checked) evidence.checked(RULE, Math.max(1, effectCount), ranked?.level ?? "static-ir-proved")
  return {
    termination: {
      status: "proved",
      reason: ranked !== undefined ? "ranking-function" : renders.length > 0 ? "fixed-point" : "acyclic",
      level: checked ? (ranked?.level ?? "static-ir-proved") : "unverified",
      ...(ranked?.witness !== undefined
        ? { witness: ranked.witness }
        : closed > 0 && (renders.length > 0 || bounded > 0)
          ? { witness: `${closed} reachable effect paths reached a fixed point` }
          : {}),
    },
    receipts,
    renders,
    commits,
  }
}

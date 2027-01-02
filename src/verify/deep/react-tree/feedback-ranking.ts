import { decideFloatPaths } from "../../react/fp"
import { heapKey } from "../../react/bindings"
import { applyBatch } from "../../react/lifecycle"
import { atom, chain, done, fork, literal, type Choice, type RunState, type Value } from "../../react/model"
import { calc, concrete, knownSame } from "../../react/values"
import { runZ3Smt2 } from "../../smt"
import { DeepEvidence, ruleId } from "./evidence"
import { runEffects, type FeedbackState } from "./feedback-schedule"
import type { ReactTreeDeepOptions } from "./index"
import { reachableHeap } from "./reducer-model"
import { rerenderTree, type RootEnvironment } from "./runtime"

const CODE = "react-tree-ping-pong-divergence"

type Transition = {
  readonly facts: readonly Choice[]
  readonly step?: Value
  readonly hasFreshDependency: boolean
}

interface AppliedPath {
  readonly prepared: FeedbackState
  readonly next?: Value
  readonly changed?: boolean
}

const recordFields = (state: RunState, id: string) => {
  const fields = new Map<string, Value>()
  for (const [address, value] of state.heap) {
    const [parent, key] = JSON.parse(address) as [string, string]
    if (parent === id) fields.set(key, concrete(value))
  }
  return fields
}

export const rankNumericFeedback = async (origin: RootEnvironment, mounted: FeedbackState, opts: ReactTreeDeepOptions, evidence: DeepEvidence): Promise<boolean> => {
  if (mounted.effects.size !== 1 || mounted.state.deferred.length > 0 || mounted.state.updates.length > 1) return false
  const installed = [...mounted.effects.values()][0]!
  if (installed.cleanup.kind !== "literal" || installed.cleanup.value !== undefined) return false
  const owners = mounted.tree.fibers.flatMap((fiber) => [...fiber.state.stateSlots].map(([slot, val]) => ({ fiber, slot, value: concrete(val) })))
  if (owners.length !== 1 || (mounted.state.updates.length === 1 && mounted.state.updates[0]?.slot !== owners[0]?.slot)) return false
  const owner = owners[0]!
  const base = owner.value
  // Project one numeric cell only if every other field is a stable primitive.
  // Other mutable cells could independently affect the next guard.
  if (mounted.tree.fibers.some((fiber) => fiber.state.refSlots.size || fiber.state.memoSlots.size)) return false
  if (base.kind === "heap" && (base.type !== "object" || base.intrinsic)) return false
  const fields = base.kind === "heap" ? recordFields(mounted.state, base.id) : new Map<string, Value>()
  if ([...fields.values()].some((v) => v.kind !== "literal")) return false
  const numeric = [...fields].filter(([, v]) => v.kind === "literal" && typeof v.value === "number")
  if (base.kind === "heap" && numeric.length !== 1) return false
  const field = numeric[0]?.[0]
  const seed = numeric[0]?.[1] ?? base
  if (seed.kind !== "literal" || typeof seed.value !== "number" || !Number.isFinite(seed.value)) return false
  const variable = atom(`feedback:${owner.slot}`, "carried state value", "input", "number")
  const capturedGlobals = reachableHeap(
    mounted.state,
    [...mounted.state.env].flatMap(([key, val]) => (key.startsWith("0:") ? [val] : []))
  )
  const initial = fork(mounted.state)
  initial.choices = new Map()
  initial.updates = []
  const fiberStart = fork(owner.fiber.state)
  if (base.kind === "heap" && field !== undefined) initial.heap.set(heapKey(base.id, field), variable)
  else fiberStart.stateSlots.set(owner.slot, variable)
  const tree = { ...mounted.tree, state: initial, fibers: mounted.tree.fibers.map((fiber) => (fiber === owner.fiber ? { ...fiber, state: fiberStart } : fiber)) }
  const abstractPaths = await chain(
    await rerenderTree(origin, tree, new Set([owner.fiber.id])),
    async (state, nextTree) =>
      await chain(await runEffects({ ...nextTree, state }, new Map()), async (after, prepared) => {
        if (prepared.effects.size !== 1 || after.updates.length !== 1 || after.updates[0]?.slot !== owner.slot) return done<AppliedPath>(after, { prepared })
        const target = prepared.tree.fibers.find((fiber) => fiber.id === owner.fiber.id)
        after.stateSlots = new Map(target?.state.stateSlots ?? [])
        after.stateReducers = new Map(target?.state.stateReducers ?? [])
        return await chain(await applyBatch(owner.fiber.rt, after, false), async (out, result) =>
          done<AppliedPath>(out, {
            prepared,
            ...(out.stateSlots.has(owner.slot) ? { next: out.stateSlots.get(owner.slot)! } : {}),
            changed: result.changed.length > 0,
          })
        )
      })
  )
  const transitions: Transition[] = []
  for (const out of abstractPaths) {
    if (out.kind !== "done" || out.state.gaps.size > 0 || out.state.deferred.length > 0 || out.value.prepared.effects.size !== 1) return false
    const data = out.value
    // An update to a different hook, or more than one queued update, is
    // outside a one-slot recurrence. Never count it as a stopping branch.
    const queued = data.prepared.state.updates
    if (queued.length > 1 || (queued.length === 1 && queued[0]?.slot !== owner.slot) || (data.changed && !data.next)) return false
    const next = data.next
    const outOfSlice = out.state.events?.some((event) => {
      if (event.kind !== "write") return false
      if (event.address.startsWith("0:")) return true
      if (!event.address.startsWith("[")) return false
      const [id] = JSON.parse(event.address) as [string, string]
      return capturedGlobals.has(id) || (base.kind === "heap" && id === base.id)
    })
    if (outOfSlice) return false
    let step = next
    if (data.changed && field !== undefined) {
      if (next?.kind !== "heap" || next.type !== "object" || next.intrinsic) return false
      const written = recordFields(out.state, next.id)
      if (written.size !== fields.size || !written.has(field)) return false
      for (const [key, value] of fields) {
        if (key !== field && (!written.has(key) || knownSame(value, written.get(key)!) !== true)) return false
      }
      step = written.get(field)
    }
    const effect = [...data.prepared.effects.values()][0]!
    if (effect.cleanup.kind !== "literal" || effect.cleanup.value !== undefined || effect.hook.slot !== installed.hook.slot) return false
    const dataFiber = data.prepared.tree.fibers.find((fiber) => fiber.id === owner.fiber.id)
    const live =
      next?.kind === "heap" &&
      base.kind === "heap" &&
      next.id !== base.id &&
      dataFiber !== undefined &&
      (effect.hook.deps === undefined || effect.hook.deps.some((dep) => knownSame(dep, base) === true))
    transitions.push({
      facts: [...out.state.choices.values()],
      ...(data.changed === true && step !== undefined ? { step } : {}),
      hasFreshDependency: live,
    })
  }
  if (transitions.length === 0 || transitions.length > 12 || transitions.every((row) => row.step === undefined)) return false
  const solve = (facts: readonly Choice[], goals: readonly Choice[], witness = false) =>
    decideFloatPaths(origin.rt, { runSmt: runZ3Smt2, ...(opts.cache === undefined ? {} : { cache: opts.cache }) }, ruleId(CODE), facts, goals, witness ? "witness" : "universal")
  // Prove that the singleton containing the initial numeric value is a
  // stopping region. Analyze the effect with an arbitrary input, and ask Z3
  // whether any changing transition is enabled in that region.
  const seedValue = literal(seed.value)
  if (mounted.state.updates.length === 0 && mounted.state.choices.size === 0) {
    const certificates = []
    for (const row of transitions) {
      if (row.step === undefined) continue
      const result = await solve(row.facts, [{ test: calc("===", variable, seedValue), positive: true }])
      if (result.status !== "unsat" || !result.receipt) return false
      certificates.push(result.receipt)
    }
    if (!certificates.length) return false
    evidence.receipts.push(...certificates)
    evidence.safe(
      CODE,
      origin.rt.component.node,
      origin.rt.component.name,
      "smt-proved",
      "No changing feedback transition is enabled from the initial numeric state under the lowered effect guards.",
      "ping-pong-termination"
    )
    return true
  }
  for (const dir of ["<", ">"] as const) {
    const certificates = []
    let proven = true
    for (const row of transitions) {
      if (row.step === undefined) continue
      const result = await solve(row.facts, [{ test: calc(dir, row.step, variable), positive: false }])
      if (result.status !== "unsat") {
        proven = false
        break
      }
      if (result.receipt !== undefined) certificates.push(result.receipt)
    }
    if (proven && certificates.length > 0) {
      evidence.receipts.push(...certificates)
      evidence.safe(
        CODE,
        origin.rt.component.node,
        origin.rt.component.name,
        "smt-proved",
        `Every modeled changing feedback transition moves strictly ${dir === "<" ? "down" : "up"} through the finite IEEE-754 number domain.`,
        "ping-pong-termination"
      )
      return true
    }
  }
  if (mounted.state.updates.length === 0 || mounted.state.choices.size > 0) return false
  for (const op of [">=", "<="] as const) {
    const invariant = { test: calc(op, variable, seedValue), positive: true }
    const certificates = []
    let inductive = true
    for (const row of transitions) {
      const target = row.hasFreshDependency && row.step !== undefined ? [{ test: calc(op, row.step, seedValue), positive: false }] : []
      const result = await solve(row.facts, [invariant, ...target])
      if (result.status !== "unsat") {
        inductive = false
        break
      }
      if (result.receipt !== undefined) certificates.push(result.receipt)
    }
    if (inductive && certificates.length > 0) {
      evidence.receipts.push(...certificates)
      evidence.violation(CODE, origin.rt.component.node, origin.rt.component.name, "smt-proved", {
        message: "A reachable numeric feedback region continually replaces state with a fresh dependency.",
        counterexample: `Mount at ${seed.value}; every step in the region ${op} ${seed.value} enqueues a fresh object and leaves the next numeric field in the same region, even when an IEEE-754 operation rounds to the same number.`,
        witness: [`Mount with ${seed.value}`, "Run the effect and publish a different object identity", `The carried value still satisfies ${op} ${seed.value}; rerun the effect`],
      })
      return true
    }
  }
  return false
}

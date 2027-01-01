import type { EngineReceipt } from "../../../receipt"
import { applyBatch } from "../../react/lifecycle"
import { atom, fork, literal, type Choice, type RunState, type Value } from "../../react/model"
import { calc, concrete, hasOpaque, numericTerm, valueKey } from "../../react/values"
import { findPathWitness } from "../../react/evidence"
import { decideFloatPaths } from "../../react/fp"
import { runZ3Smt2 } from "../../smt"
import { ruleId } from "./evidence"
import { closedImage, type Cone } from "./event-interval"
import type { FeedbackState } from "./feedback-schedule"
import { rerenderTree, type RootEnvironment, type TreePath } from "./runtime"
import type { dispatches, InductionProof } from "./event-graph"
import type { ReactTreeDeepOptions } from "./index"

type Sort = "number" | "string" | "boolean"
type Case = { readonly slot: string; readonly value: Value; readonly kind: Sort }
type Invariant = { readonly name: string; readonly cone?: Cone; readonly holds: (x: Value) => Value }

const typed = (v: Value, kind: Sort): boolean => {
  if (v.kind === "atom") return v.type === kind && !v.nullable && v.origin !== "opaque"
  if (v.kind === "literal") return typeof v.value === kind
  return kind === "number" && numericTerm(v) && !hasOpaque(v)
}

// Each visit must be a rendered function of the modeled scalar cell. A
// retained child, memo slot, reference, mutable module, effect, pending task
// or shared write invalidates this reduction. The graph search then keeps
// the full heap and closures instead.
const clean = (s: RunState) =>
  !s.pathLimitReached &&
  !s.gaps.size &&
  !s.memoSlots.size &&
  !s.refSlots.size &&
  !s.stores.length &&
  !s.resources.size &&
  !s.deferred.length &&
  !s.settled.size &&
  !s.effects.length &&
  !s.contexts.length

const eligible = (tree: TreePath) => {
  const fiber = tree.fibers.find((item) => item.state.stateSlots.size > 0)
  return fiber &&
    fiber.state.stateSlots.size === 1 &&
    tree.fibers.every((item) => !item.wrapper && !item.hidden && !item.hooks.length && clean(item.state) && (item === fiber || !item.state.stateSlots.size)) &&
    !tree.state.updates.length &&
    clean(tree.state) &&
    !tree.hosts.some((h) => h.hidden || h.node.props.has("ref"))
    ? fiber
    : undefined
}

const noSharedWrites = (before: RunState, after: RunState) =>
  after.events !== undefined &&
  after.events.every((event) => {
    if (event.kind === "map-entry" && event.operation === "assign") return false
    if (event.kind !== "write") return true
    return !event.address.startsWith("[") && !event.address.startsWith("0:") && !before.env.has(event.address)
  })

// Induction starts at a reachable closed store. Try the entire scalar sort,
// then the upward and downward cones containing the seed. Numeric comparisons
// and post-states refer to binary64 terms, including NaN and infinities.
const candidates = (cell: Case): Invariant[] => {
  const all: Invariant = { name: cell.kind, holds: () => literal(true) }
  const x = cell.value
  if (x.kind !== "literal" || typeof x.value !== "number" || Number.isNaN(x.value)) return [all]
  const bound = x.value
  return [all, ...([">=", "<="] as const).map((op) => ({ cone: { op, bound }, name: "number " + op + " " + String(x.value), holds: (v: Value) => calc(op, v, x) }))]
}

type Mode = (path: TreePath) => ReadonlyMap<string, Value>

export const proveEventInduction = async (
  origin: RootEnvironment,
  start: FeedbackState,
  opts: ReactTreeDeepOptions,
  code: string,
  events: typeof dispatches,
  modes: Mode
): Promise<InductionProof | undefined> => {
  const f = eligible(start.tree)
  if (!f || start.attachments?.size || start.effects.size || !clean(start.state) || start.state.updates.length) return
  const [slot, raw] = [...f.state.stateSlots][0]!
  const value = concrete(raw)
  const kind = (["number", "string", "boolean"] as const).find((k) => typed(value, k))
  const base = modes(start.tree)
  if (!kind || !base.size || [...base.values()].some((v) => v.kind !== "literal")) return
  // Reusing the render family requires the bindings of the last render
  // still to be current, including captures changed without a state setter.
  for (const [addr, v] of start.state.env) if (start.tree.state.env.get(addr) !== v) return
  const arbitrary = atom("event-induction:" + slot, "hook state before dispatch", "input", kind)
  const pre = fork(start.state)
  pre.events = []
  pre.choices.clear()
  const state = fork(f.state)
  state.stateSlots.set(slot, arbitrary)
  const input = { ...start.tree, state: pre, fibers: start.tree.fibers.map((item) => (item === f ? { ...item, state } : item)) }
  const outputs = await rerenderTree(origin, input, new Set([f.id]))
  if (!outputs.length) return
  const steps: { facts: Choice[]; bad: Value; post?: Value }[] = []
  let enabled = 0
  for (const out of outputs) {
    if (out.kind !== "done" || !noSharedWrites(pre, out.state)) return
    const owner = eligible(out.value)
    if (!owner || owner.id !== f.id || owner.state.stateSlots.get(slot) !== arbitrary) return
    const actual = modes(out.value)
    if (actual.size !== base.size) return
    for (const [key, expected] of base) {
      const mode = actual.get(key)
      if (!mode || hasOpaque(mode)) return
      steps.push({ facts: [...out.state.choices.values()], bad: calc("!==", mode, expected) })
    }
    // New frame bindings are render-local. Start the callback trace after
    // the render so that writes to captured bindings remain distinguishable.
    const mounted = { state: { ...out.state, events: [] }, tree: out.value, effects: new Map() }
    for await (const { event } of events(mounted)) {
      if (event.kind !== "done" || !clean(event.state) || !noSharedWrites(out.state, event.state)) return
      if (!event.state.updates.length) continue
      if (event.state.updates.some((u) => u.slot !== slot)) return
      // The last rendered fiber need not own the cell. Route updates to
      // the hook queue of its actual owner, as the normal scheduler does.
      const pending = fork(event.state)
      pending.stateSlots = new Map(owner.state.stateSlots)
      pending.stateReducers = new Map(owner.state.stateReducers)
      pending.stateLabels = new Map(owner.state.stateLabels)
      pending.memoSlots = new Map(owner.state.memoSlots)
      pending.refSlots = new Map(owner.state.refSlots)
      const batch = await applyBatch(owner.rt, pending, false)
      if (!batch.length) return
      enabled++
      for (const result of batch) {
        if (result.kind !== "done" || !clean(result.state) || result.state.updates.length || !noSharedWrites(out.state, result.state)) return
        const post = concrete(result.state.stateSlots.get(slot)!)
        if (!typed(post, kind)) return
        steps.push({ facts: [...result.state.choices.values()], bad: literal(false), post })
      }
    }
  }
  if (!enabled) return
  for (const invariant of candidates({ slot, value, kind })) {
    const initial = concrete(invariant.holds(value))
    if (initial.kind !== "literal" || initial.value !== true) continue
    const certs: EngineReceipt[] = []
    const guard = invariant.holds(arbitrary)
    // A concrete violating transition can reject a conjecture cheaply. Only
    // a universal check below can discharge the surviving conjectures.
    const refuted = steps.some(({ facts, bad, post }) => {
      const violation = concrete(post ? calc("!", invariant.holds(post)) : bad)
      if (violation.kind === "literal" && !violation.value) return false
      return !!findPathWitness([{ test: guard, positive: true }, ...facts], [{ test: violation, positive: true }])
    })
    if (refuted) continue
    const checked = new Set<string>()
    let holds = true
    for (const { facts, bad, post } of steps) {
      if (opts.signal?.aborted) return
      const violation = concrete(post ? calc("!", invariant.holds(post)) : bad)
      if (violation.kind === "literal" && !violation.value) continue
      const query = JSON.stringify([facts.map((c) => [valueKey(c.test), c.positive]), valueKey(violation)])
      if (checked.has(query)) continue
      const step = post && invariant.cone && closedImage(ruleId(code), invariant.cone, arbitrary, post)
      if (step) {
        certs.push(step)
        checked.add(query)
        continue
      }
      const result = await decideFloatPaths(
        f.rt,
        { runSmt: runZ3Smt2, ...(opts.cache ? { cache: opts.cache } : {}) },
        ruleId(code),
        [{ test: guard, positive: true }, ...facts],
        [{ test: violation, positive: true }],
        "universal"
      )
      if (result.status !== "unsat") {
        holds = false
        break
      }
      if (result.receipt) certs.push(result.receipt)
      checked.add(query)
    }
    if (holds) return { predicate: (f.state.stateLabels.get(slot) ?? "state") + " is " + invariant.name, certs, steps: steps.length }
  }
  return
}

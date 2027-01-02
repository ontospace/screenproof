// Structural rankings over ordinary, finite JavaScript records. Written
// fields are identified by heap identity, so a later alias write replaces
// the earlier write even if it used a different source-level binding.
import { equalValues, nullish, type FloatModel, type FlowState, type Value } from "./float-model"
import { all, any, not, type Term } from "./float-terms"
import { decideFloat, type FpDecision } from "./float-solver"
import type { JsPropertyKey } from "./float-symbols"

export interface HeapEdit {
  readonly id: number
  readonly key: JsPropertyKey
  readonly prior: Value | undefined
  readonly value: Value
}

export interface Transition {
  readonly entry: FlowState
  readonly end: FlowState
  readonly premises: (target: Term) => readonly Term[]
}

const difference = (before: FlowState, after: FlowState): readonly HeapEdit[] => {
  const changes = new Map<number, Map<JsPropertyKey, HeapEdit>>()
  for (const edit of after.edits.slice(before.edits.length)) {
    const fields = changes.get(edit.id) ?? new Map<JsPropertyKey, HeapEdit>()
    const previous = fields.get(edit.key)
    fields.set(edit.key, previous ? { ...edit, prior: previous.prior } : edit)
    changes.set(edit.id, fields)
  }
  return [...changes.values()].flatMap((fields) => [...fields.values()])
}

export const sameRecordStore = (before: FlowState, after: FlowState): Term | undefined => {
  if (before.effects !== after.effects) return
  const same: Term[] = []
  for (const change of difference(before, after)) {
    if (!change.prior) return
    const equal = equalValues(change.prior, change.value, "same")
    if (equal === undefined) return
    same.push(equal)
  }
  return all(same)
}

// This is the exact storage side condition for the structural ranking.
// Once an activation finishes, the changed slots (including their prior
// values) suffice. An unavailable transition must block the candidate.
export const rankingEdits = (entry: FlowState, end: FlowState): readonly HeapEdit[] | undefined => {
  if (end.gaps.size || entry.effects !== end.effects) return
  const edits = difference(entry, end)
  if (!edits.length || edits.some((e) => !end.heap.get(e.id)?.input)) return
  for (const [id, object] of end.heap) if (!object.input && object.kind === "record" && !entry.heap.has(id)) return
  return edits
}
type ClosedTransition = Pick<Transition, "premises"> & { readonly edits: ReturnType<typeof rankingEdits> }

/** Each edge must remove at least one present field and must not restore
 * a missing field. This proves descent even when the linked graph cycles.
 * Newly constructed records or effects can enlarge the heap, so decline
 * this particular ranking unless its domain is closed under the step. */
export const heapRanking = async (m: FloatModel, steps: readonly (Transition | ClosedTransition)[]): Promise<{ key: string; decision: FpDecision } | undefined> => {
  if (!steps.length) return
  const changes: (readonly HeapEdit[])[] = []
  for (const step of steps) {
    const edits = "edits" in step ? step.edits : rankingEdits(step.entry, step.end)
    if (!edits) return
    changes.push(edits)
  }
  for (const key of new Set(changes[0]!.map((e) => e.key))) {
    if (typeof key !== "string" || key === "__proto__") continue
    let valid = true,
      decision: FpDecision | undefined
    for (const [i, step] of steps.entries()) {
      const slots = changes[i]!.filter((e) => e.key === key)
      const nonIncreasing = slots.map((e) => (e.prior === undefined ? nullish(e.value) : any([not(nullish(e.prior)), nullish(e.value)])))
      const consumed = slots.flatMap((e) => (e.prior === undefined ? [] : [all([not(nullish(e.prior)), nullish(e.value)])]))
      if (!consumed.length) {
        valid = false
        break
      }
      const violation = not(all([...nonIncreasing, any(consumed)]))
      const answer = await decideFloat(m.opts, "ts/non-termination", step.premises(violation), violation, "universal")
      if (answer.status !== "unsat") {
        valid = false
        break
      }
      if (!decision || answer.level === "smt-proved") decision = answer
    }
    if (valid && decision) return { key, decision }
  }
  return
}

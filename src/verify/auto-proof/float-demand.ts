// Indexed lookup is total in JavaScript. Keep the original index/length and
// carry it through value flow. A check for absence observes the result. A use
// requiring an element must prove the original bounds under its *use* path.
import type { FlowState, Obligation, Value } from "./float-model"
import { all, not, TRUE, type Term } from "./float-terms"
import { snapshotObligation } from "./float-values"

export interface Lookup {
  observed: boolean
  uses: FlowState[]
}
export interface Origin {
  lookup: Lookup
  guard: Term
}
export const tagRead = (v: Value, lookup: Lookup): Value => ({ ...v, reads: [...(v.reads ?? []), { lookup, guard: TRUE }] })

// A joined value can have several origins. A demand on the phi result only
// applies to each operand on the incoming edge that selected that operand.
export const mergeOrigins = (guard: Term, a: Value, b: Value, out: Value | undefined): Value | undefined => {
  if (!out || out === a || out === b || (!a.reads && !b.reads)) return out
  const path = (v: Value, test: Term) => v.reads?.map((r) => ({ lookup: r.lookup, guard: all([r.guard, test]) })) ?? []
  return { ...out, reads: [...path(a, guard), ...path(b, not(guard))] }
}

export const observe = (v: Value): Value => {
  if (v.reads) for (const r of v.reads) r.lookup.observed = true
  return v
}
export const demand = (s: FlowState, v: Value): Value => {
  if (v.reads)
    for (const { lookup, guard } of v.reads) {
      const state = snapshotObligation(s)
      if (guard !== TRUE) state.facts.push(guard)
      lookup.uses.push(state)
    }
  return v
}

export const demands = (o: Obligation): readonly Obligation[] => {
  if (!o.lookup) return [o]
  const { uses, observed } = o.lookup
  if (!uses.length) return observed ? [] : [o]
  return uses.map((use) => {
    const state = snapshotObligation(use)
    // Uses in closures may cross a function or induction boundary. Retain
    // the read's reachability, input domain and any unresolved effects.
    state.concrete &&= o.state.concrete
    for (const name of o.state.gaps) state.gaps.add(name)
    for (const k of ["facts", "loopFacts"] as const) {
      const prior = new Set<unknown>(use[k])
      if (k === "loopFacts") state.loopFacts.push(...o.state.loopFacts.filter((f) => !prior.has(f)))
      else state[k].push(...o.state[k].filter((f) => !prior.has(f)))
    }
    const prior = new Set(use.domains)
    for (const term of o.state.domains) if (!prior.has(term)) state.domains.push(term)
    return { ...o, state, property: `whenever the element is required, ${o.property}` }
  })
}

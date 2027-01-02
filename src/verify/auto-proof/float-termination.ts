// Universal inductive rankings and replayed recurrent transitions, using the same numeric model as safety.
import type { TsNode } from "../ast-utils"
import { calendarLoop } from "./float-calendar"
import { heapRanking } from "./float-heap"
import { proveCounter, storageCandidates } from "./float-counter"
import { controlTerms } from "./float-loop-state"
import { factsOf, invariantCandidates, rankingTargets, relevantLoop, type Induction, type LoopStudy } from "./float-loop"
import { recurrentCalls, replayableEdge } from "./float-cycles"
import { nullish, type FloatModel, type FlowState, type Fn, type RecursiveEdge } from "./float-model"
import type { RecGroup } from "./float-program"
import { decideFloat, witnessText, type FpDecision } from "./float-solver"
import { all, any, constOf, evalTerm, literal, not, term, TRUE, ZERO, type Term } from "./float-terms"
import { connectedTerms, symbolsIn } from "./float-loop-terms"

export interface TerminationResult {
  readonly node: TsNode
  readonly verdict: "proved" | "refuted" | "inconclusive" | "unreachable"
  readonly description: string
  readonly evidence?: FpDecision
  readonly supportingEvidence?: readonly FpDecision[]
  readonly witness?: string
}
const RULE = "ts/non-termination"
const verdict = (node: TsNode, outcome: TerminationResult["verdict"], description: string, evidence?: FpDecision, witness?: string): TerminationResult => ({
  node,
  verdict: outcome,
  description,
  ...(evidence !== undefined ? { evidence } : {}),
  ...(witness !== undefined ? { witness } : {}),
})

// Keep every proved branch of a ranking, including all continue edges.
const rankedVerdict = (node: TsNode, description: string, [first, ...rest]: readonly FpDecision[]): TerminationResult => ({
  ...verdict(node, "proved", description, first),
  supportingEvidence: rest,
})

// During invariant synthesis an UNSAT result from a weaker set of
// assumptions suffices. Disconnecting unrelated branch conditions also
// prevents an unrelated contradiction from certifying a candidate.
const connected = (facts: readonly Term[], goal: Term): readonly Term[] => {
  if (goal.kind === "literal") return facts
  return connectedTerms(facts, symbolsIn([goal]))
}
const abstractQuery = (m: FloatModel, s: FlowState, goal: Term, study?: Pick<LoopStudy, "facts">, extra: readonly Term[] = [], speculative = false): Promise<FpDecision> => {
  const facts = [...factsOf(s, study?.facts, [goal, ...extra]), ...extra]
  return decideFloat(
    speculative ? { ...m.opts, smtTimeoutMs: Math.min(m.opts.smtTimeoutMs ?? 800, 800) } : m.opts,
    RULE,
    speculative ? connected(facts, goal) : facts,
    goal,
    "universal"
  )
}

const formatWitness = (s: FlowState, decision: FpDecision): string | undefined => [witnessText(decision.witness), ...s.notes].filter((x) => x !== undefined).join(", ") || undefined

const recurrentRegion = async (m: FloatModel, study: LoopStudy): Promise<TerminationResult | undefined> => {
  if (!study.initial.concrete || study.first.taken.length === 0 || study.step.back.length === 0) return undefined
  const vars = study.tracked.filter((v) => study.writes.control.has(v.id) && v.field === "scalar" && v.head.sort === "Float64")
  if (vars.length === 0 || vars.length > 4 || study.step.back.some((x) => x.effects !== study.head.effects || x.gaps.size > 0)) return undefined
  const carried = vars.flatMap((v) => (v.initial.kind === "symbol" && v.initial.input ? [v] : []))
  const pinned: { inputs: Term[]; stable?: (typeof vars)[number]; seed?: number }[] = carried.flatMap((v) =>
    [Infinity, -Infinity, 2 ** 54, -(2 ** 54)].map((seed) => ({ inputs: [term("same", v.initial, literal(seed))], stable: v, seed }))
  )
  const externals = [...study.initial.cells.values()].flatMap((v) => (v.kind === "number" && v.scalar.kind === "symbol" && v.scalar.input ? [v.scalar] : []))
  for (const e of externals.slice(0, 2)) {
    if (carried.some((v) => v.initial === e)) continue
    for (const seed of [1, Infinity, -1]) pinned.push({ inputs: [term("same", e, literal(seed))] })
  }
  for (const { inputs, stable, seed } of pinned) {
    for (const sign of [1, -1]) {
      const region = (state: FlowState | undefined): Term | undefined => {
        const terms: Term[] = []
        for (const v of vars) {
          const current = state === undefined ? v.head : v.get(state)
          if (current === undefined) return undefined
          if (v === stable && seed !== undefined) terms.push(term("same", current, literal(seed)))
          else {
            const i = constOf(v.initial)
            if (typeof i !== "number" || !Number.isFinite(i) || Math.abs(i) > 2 ** 53 || i * sign < 0) return undefined
            terms.push(term("ge", current, sign < 0 ? literal(-(2 ** 53)) : ZERO), term("le", current, sign < 0 ? ZERO : literal(2 ** 53)))
          }
        }
        return all(terms)
      }
      const before = region(undefined)
      if (before === undefined) continue
      let reachable: FpDecision | undefined
      for (const entered of study.first.taken) {
        const goal = all(inputs)
        const d = await decideFloat({ ...m.opts, smtTimeoutMs: Math.min(m.opts.smtTimeoutMs ?? 700, 700) }, RULE, factsOf(entered, study.facts, [goal]), goal)
        if (d.status === "sat") {
          reachable = d
          break
        }
      }
      if (reachable === undefined) continue
      const assumptions = [...study.facts.accepted, ...inputs, before]
      let closed = true
      for (const exit of study.step.exits) {
        if ((await abstractQuery(m, exit.state, TRUE, study, assumptions, true)).status !== "unsat") {
          closed = false
          break
        }
      }
      if (!closed) continue
      for (const back of study.step.back) {
        const after = region(back)
        if (after === undefined || (await abstractQuery(m, back, not(after), study, assumptions, true)).status !== "unsat") {
          closed = false
          break
        }
      }
      if (closed) {
        return verdict(
          study.node,
          "refuted",
          "the replayed entry is in a nonempty inductive region from which no loop exit is feasible",
          reachable,
          formatWitness(study.initial, reachable)
        )
      }
    }
  }
  return undefined
}

// Built-in array iteration reads the current length at each test. Even
// if the body grows or shrinks the array, a continuing cursor is strictly
// below a length representable by a safe integer. Prove the actual
// lowered successor relation over this larger domain, once per VC.
const rankIterator = async (m: FloatModel, study: LoopStudy): Promise<TerminationResult | undefined> => {
  if (!study.cursor || !study.step.back.length) return
  const cursor = study.tracked.find((t) => t.id === study.cursor)
  if (!cursor || constOf(cursor.initial) !== 0) return
  const invariant = (i: Term) => all([term("integer", i), term("ge", i, ZERO), term("le", i, literal(2 ** 53))])
  const inv = invariant(cursor.head)
  const premises = [inv, term("lt", cursor.head, literal(Number.MAX_SAFE_INTEGER))]
  const evidence: FpDecision[] = []
  for (const back of study.step.back) {
    if (back.gaps.size) return
    const next = cursor.get(back)
    if (!next) return
    const bad = not(all([invariant(next), term("gt", next, cursor.head)]))
    const last = await decideFloat(m.opts, RULE, premises, bad, "universal")
    if (last.status !== "unsat") return
    evidence.push(last)
  }
  study.facts.accepted = [inv]
  study.facts.proved = true
  return rankedVerdict(study.node, "the built-in iterator index increases and stays within the finite length domain on every continuing step", evidence)
}

// Keep infeasible entries separate from proven ranks. The same source
// loop can be reached under different guards in other lowered studies.
const unreachableEntries = new WeakSet<LoopStudy["facts"]>()

// Induction is a partial-correctness argument. It covers every finite
// prefix leading to the safety check, including prefixes of infinite runs.
// It never authorizes a termination claim. Missing transitions must leave
// the invariant out of the path condition.
const proveInvariants = async (m: FloatModel, study: Induction, storage: ReturnType<typeof storageCandidates>): Promise<void> => {
  const { initial, step } = study
  if (step.back.some((s) => s.gaps.size)) return
  let candidates: ReturnType<typeof invariantCandidates>[number][] = []
  for (const c of [...invariantCandidates(study), ...storage]) {
    if ((await abstractQuery(m, initial, not(c.initial), study, [], true)).status === "unsat") candidates.push(c)
  }
  let stable = false
  for (let pass = 0; pass < 5 && !stable; pass++) {
    const kept: ReturnType<typeof invariantCandidates>[number][] = []
    for (const c of candidates) {
      let holds = true
      for (const out of step.back) {
        const p = c.after(out)
        if (
          p === undefined ||
          (
            await abstractQuery(
              m,
              out,
              not(p),
              study,
              candidates.map((o) => o.before),
              true
            )
          ).status !== "unsat"
        ) {
          holds = false
          break
        }
      }
      if (holds) kept.push(c)
    }
    stable = kept.length === candidates.length
    candidates = kept
  }
  if (stable) study.facts.accepted = candidates.map((c) => c.before)
}

export const proveLoopSafety = async (m: FloatModel, original: Induction, dependents: readonly import("./float-model").Obligation[]): Promise<void> => {
  if (!dependents.length || !original.step.back.length || original.initial.gaps.size || original.writes.reasons.size) return
  if (original.step.exits.some((exit) => exit.state.gaps.size)) return
  const needed = symbolsIn(dependents.flatMap((o) => (o.bad ? [...o.state.facts, o.bad] : o.state.facts)))
  if (!original.tracked.some((t) => t.head.kind === "symbol" && needed.has(t.head.id))) return
  const study = relevantLoop(original, dependents)
  await proveInvariants(m, study, storageCandidates(original))
}

export const proveLoop = async (
  m: FloatModel,
  original: LoopStudy | import("./float-loop-work").BlockedLoop,
  dependents: readonly import("./float-model").Obligation[]
): Promise<TerminationResult> => {
  const result = "gap" in original ? verdict(original.node, "inconclusive", original.gap) : await wholeLoop(m, original, dependents)
  // A cut-point ranking over all admissible calendar states is
  // independent of feasibility of the prefix before the allocation.
  if (result.verdict !== "inconclusive") return result
  return (await calendarLoop(m, original.node)) ?? result
}

const wholeLoop = async (m: FloatModel, original: LoopStudy, dependents: readonly import("./float-model").Obligation[]): Promise<TerminationResult> => {
  const entryGap = original.initial.gaps.values().next().value
  if (entryGap !== undefined) return verdict(original.node, "inconclusive", entryGap)
  const study = relevantLoop(original, dependents)
  const { node, initial, first, step, writes } = study
  const active = await abstractQuery(m, initial, TRUE, study)
  if (active.status === "unsat") {
    unreachableEntries.add(study.facts)
    return verdict(node, "unreachable", "loop entry is unreachable")
  }
  if (active.status !== "sat") return verdict(node, "inconclusive", active.reason ?? "loop-entry feasibility is open")
  if (study.nested.some((child) => !child.proved && !unreachableEntries.has(child))) return verdict(node, "inconclusive", "a nested loop lacks a termination proof")
  const iterator = await rankIterator(m, study)
  if (iterator) return iterator
  const prefixGap = study.prefix.flatMap((p) => [...p.iteration.exits.map((e) => e.state), ...p.iteration.back]).find((s) => s.gaps.size)
  if (study.prefixComplete && !prefixGap) {
    study.facts.proved = true
    return verdict(node, "proved", "the fully lowered execution prefix has no continuing path")
  }
  const writeGap = [...writes.reasons][0]
  if (writeGap) return verdict(node, "inconclusive", writeGap)
  // A later sibling can read storage only written here. Include the
  // original tracked extents even when this loop's own guards omit them.
  const storage = storageCandidates(original)
  if (!prefixGap) {
    const ranked = await proveCounter(study, storage, (state, goal, assumptions) => abstractQuery(m, state, goal, study, assumptions, true))
    if (ranked) return rankedVerdict(node, `${ranked.label} strictly increases within the safe integers on every continuing backedge`, ranked.evidence)
  }
  let replayed: TerminationResult | undefined
  const needsInvariant = dependents.some((o) => o.bad?.kind !== "literal")
  let firstDecision: FpDecision | undefined
  let firstCanContinue = false
  for (const back of first.back) {
    const reachable = await abstractQuery(m, back, TRUE, study, [], true)
    firstCanContinue ||= reachable.status !== "unsat"
    if (reachable.status === "unsat") firstDecision = reachable
    if (back.gaps.size > 0 || !back.concrete) continue
    const equal = await controlTerms(m, writes, initial, back)
    if (equal === undefined) continue
    const goal = all(equal)
    const repeated = await decideFloat(m.opts, RULE, factsOf(back, study.facts, [goal]), goal)
    if (repeated.status === "sat") {
      const values = new Map([...(repeated.witness ?? [])].map(([sym, v]) => [sym.id, v]))
      const recorded = new Set([...(repeated.witness ?? [])].map(([sym]) => sym.label))
      const known: string[] = []
      const add = (label: string, t: Term) => {
        const x = evalTerm(t, values)
        if (x === undefined || recorded.has(label)) return
        known.push(`${label} = ${Object.is(x, -0) ? "-0" : String(x)}`)
        recorded.add(label)
      }
      for (const v of study.tracked) add(v.label, v.initial)
      for (const key of writes.control) {
        if (initial.cells.has(key)) continue
        const value = back.cells.get(key)
        if (value?.kind === "number" || value?.kind === "bool") add(key.split(":").at(-1) ?? key, value.scalar)
      }
      replayed = verdict(
        node,
        "refuted",
        "a replayed iteration preserves every value that can affect continuation",
        repeated,
        [formatWitness(back, repeated), ...known].filter((x) => x !== undefined).join(", ") || undefined
      )
      if (!needsInvariant) return replayed
      break
    }
  }
  const uncovered = prefixGap ?? step.exits.find((e) => e.state.gaps.size)?.state
  if (uncovered && !replayed) return verdict(node, "inconclusive", [...uncovered.gaps][0]!)
  if (!firstCanContinue && replayed === undefined) {
    // The widened loop head includes the zero-iteration entry. If none
    // of the first iteration's backedges can execute, this is its only
    // reachable store. Keep its scalar and length identities for reads
    // inside the loop and for code after its exit (including signed zero).
    study.facts.accepted = original.tracked.map((v) => term("same", v.head, v.initial))
    study.facts.proved = true
    return verdict(node, "proved", "no continuing backedge can follow loop entry", firstDecision ?? active)
  }
  for (const partial of replayed === undefined ? study.prefix.slice(1) : []) {
    for (const back of partial.iteration.back) {
      if (!back.concrete || back.gaps.size > 0) continue
      const equal = await controlTerms(m, writes, partial.entry, back)
      if (equal === undefined) continue
      const goal = all(equal)
      const repeated = await decideFloat(m.opts, RULE, factsOf(back, study.facts, [goal]), goal)
      if (repeated.status === "sat") {
        replayed = verdict(node, "refuted", "a reachable lowered prefix reaches a state that repeats on every subsequent iteration", repeated, formatWitness(back, repeated))
        if (!needsInvariant) return replayed
        break
      }
    }
  }
  if (study.prefixComplete) {
    study.facts.proved = true
    return verdict(node, "proved", "the fully lowered execution prefix has no continuing path")
  }
  if (step.back.length === 0) {
    study.facts.proved = true
    return verdict(node, "proved", "the lowered loop exits on every path")
  }

  await proveInvariants(m, study, storage)
  if (replayed !== undefined) return replayed

  for (const out of step.back) {
    const why = [...out.gaps][0]
    if (why !== undefined) return verdict(node, "inconclusive", why)
  }
  const heap = await heapRanking(
    m,
    step.back.map((end, i) => ({
      ...(study.rankingEdits ? { edits: study.rankingEdits[i] } : { entry: study.head, end }),
      premises: (t: Term) => factsOf(end, undefined, [t]),
    }))
  )
  if (heap) {
    study.facts.proved = true
    return verdict(node, "proved", `the finite number of present .${heap.key} fields decreases on each continuing backedge`, heap.decision)
  }
  const measure = rankingTargets(study)
  const directions = measure.slice(0, 8).flatMap((r) => [
    { ...r, sense: "lt" as const },
    { ...r, sense: "gt" as const },
  ])
  const proveRank = async (rank: readonly (typeof directions)[number][]): Promise<FpDecision[] | undefined> => {
    const evidence: FpDecision[] = []
    for (const out of step.back) {
      const strictly: Term[] = []
      const monotone: Term[] = []
      for (const r of rank) {
        const after = r.get(out)
        if (after === undefined) return undefined
        // A stationary SSA value cannot supply strict progress. It
        // satisfies a weak comparison with itself exactly when ordered.
        // Keep that NaN obligation on mixed steps. With no moving
        // component the solver must rule out the entire backedge.
        if (after === r.before) monotone.push(not(term("nan", after)))
        else {
          strictly.push(term(r.sense, after, r.before))
          if (rank.length > 1) monotone.push(term(r.sense === "lt" ? "le" : "ge", after, r.before))
        }
      }
      const bad = not(all([...monotone, any(strictly)]))
      const decision = await abstractQuery(m, out, bad, study, study.facts.accepted, true)
      if (decision.status !== "unsat") return undefined
      evidence.push(decision)
    }
    return evidence
  }
  for (const direction of directions) {
    const result = await proveRank([direction])
    if (result !== undefined) {
      study.facts.proved = true
      return rankedVerdict(
        node,
        `${direction.label} strictly ${direction.sense === "lt" ? "decreases" : "increases"} on each continuing backedge in the finite Float64 order`,
        result
      )
    }
  }
  // Paired ranks support coordinated counters where only one of two values changes.
  for (const [i, a] of directions.slice(0, 8).entries()) {
    for (const b of directions.slice(i + 1, 8)) {
      if (a.label === b.label) continue
      const result = await proveRank([a, b])
      if (result !== undefined) {
        study.facts.proved = true
        return rankedVerdict(node, `${a.label} and ${b.label} form a strict product ranking on all continuing backedges`, result)
      }
    }
  }
  return (await recurrentRegion(m, study)) ?? verdict(node, "inconclusive", "no ranking was proved and no reachable recurrent state replayed")
}

const named = (f: Fn): string => f.name?.getText() ?? (f.parent && "name" in f.parent ? (f.parent.name as TsNode | undefined)?.getText() : undefined) ?? "recursive function"
const rankValue = (edge: RecursiveEdge, index: number, kind: "scalar" | "length"): readonly [Term, Term] | undefined => {
  const a = edge.before[index],
    b = edge.args[index]
  if (a === undefined || b === undefined) return undefined
  if (kind === "length") {
    const before = edge.beforeLengths[index],
      after = edge.afterLengths[index]
    return before !== undefined && after !== undefined ? [before, after] : undefined
  }
  if (a.kind === "number" && b.kind === "number" && constOf(nullish(a)) === false && constOf(nullish(b)) === false) return [a.scalar, b.scalar]
  return undefined
}

export const proveRecursion = async (m: FloatModel, group: RecGroup): Promise<TerminationResult[]> => {
  const checked = m.recursion.filter((e) => group.functions.includes(e.from) && group.functions.includes(e.to))
  const separate = (kind: TerminationResult["verdict"], text: string, e?: FpDecision, witness?: string) =>
    group.functions.map((f) => verdict(f, kind, `${named(f)}: ${text}`, e, witness))
  if (checked.length === 0) return separate("inconclusive", "no complete recursive transition was lowered")
  const closed = group.functions.every((f) => m.closedRecursion.has(f))
  const complete = group.functions.every((f) => m.roots.has(f))
  const replayable = new Set(checked.filter(replayableEdge))
  const observable: RecursiveEdge[] = []
  // With no complete entry model, a ranking cannot be reported. In that
  // case feasibility checks are needed only for edges eligible for replay.
  for (const edge of complete && !closed ? checked : replayable) {
    if ((await abstractQuery(m, edge.state, TRUE, undefined, [], true)).status === "unsat") continue
    observable.push(edge)
  }
  const cycles = await recurrentCalls(
    m,
    observable.filter((edge) => replayable.has(edge))
  )
  if (cycles.length > 0)
    return group.functions.map((f) => {
      const cycle = cycles.find((c) => c.members.has(f))
      return cycle === undefined
        ? verdict(f, "inconclusive", `${named(f)}: no cycle through this entry point was replayed`)
        : verdict(f, "refuted", `${named(f)}: a reachable recursive cycle repeats the controlling arguments under JavaScript semantics`, cycle.decision, cycle.trace)
    })
  if (closed) return separate("proved", "every reachable invocation in the closed local call graph terminates after finite unfolding")
  if (!complete) return separate("inconclusive", "recursive induction did not cover each entry environment")
  if (group.calls.some((s) => !checked.some((r) => r.call === s.call))) {
    return separate("inconclusive", "at least one recursive call site has no complete control-flow model")
  }
  if (observable.some((s) => s.changedCapture || s.state.gaps.size > 0)) return separate("inconclusive", "the recursive transition contains an unmodelled effect")
  const heap = await heapRanking(
    m,
    observable.map((edge) => ({ entry: edge.entry, end: edge.state, premises: (t) => factsOf(edge.state, undefined, [t]) }))
  )
  if (heap) return separate("proved", `the finite number of present .${heap.key} fields decreases on every reachable recursive edge`, heap.decision)
  for (let i = 0; i < group.functions[0]!.parameters.length; i++) {
    for (const kind of ["scalar", "length"] as const) {
      for (const op of ["lt", "gt"] as const) {
        let evidence: FpDecision | undefined
        let strict = observable.length > 0
        for (const edge of observable) {
          const terms = rankValue(edge, i, kind)
          if (terms === undefined) {
            strict = false
            break
          }
          const result = await abstractQuery(m, edge.state, not(term(op, terms[1], terms[0])), undefined, [], true)
          if (result.status !== "unsat") {
            strict = false
            break
          }
          if (evidence === undefined || result.level === "smt-proved") evidence = result
        }
        if (strict) {
          const name = group.functions[0]!.parameters[i]!.name.getText()
          return separate(
            "proved",
            `${name}${kind === "length" ? ".length" : ""} strictly ${op === "lt" ? "decreases" : "increases"} on every reachable recursive edge in the finite Float64 order`,
            evidence
          )
        }
      }
    }
  }
  return separate("inconclusive", "no strict ranking was proved across all reachable recursive edges")
}

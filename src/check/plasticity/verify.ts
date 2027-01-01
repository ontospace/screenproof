// Weak bisimulation on the reachable disjoint union, with separate may/must guard relations.
import { guaranteed } from "../statechart/guards"
import { expandStatechart } from "../statechart/expand"
import type { ExpandedEdge, Statechart, StatechartFinding } from "../statechart/types"
import { shortestWitness, surface, type Graph, type Surface } from "./graph"
import { isPlasticityClean, isSameBlock } from "./rules"
import type { MultiSurfacePlasticityReport, PlasticityLts, PlasticityOptions, PlasticityReport } from "./types"

/** Convert a hierarchical chart. An unkeyed, non-recovery transition is internal. */
export const statechartToPlasticityLts = (chart: Statechart, options?: PlasticityOptions): PlasticityLts => {
  const findings: StatechartFinding[] = []
  const expanded = expandStatechart(chart, options, findings)
  const alternatives = new Map<string, ExpandedEdge[]>()
  const label = (edge: ExpandedEdge) => edge.actionKey ?? (edge.kind === "recovery" ? "recovery:" + edge.event : "tau")
  for (const edge of expanded.edges) {
    const key = JSON.stringify([edge.fromKey, edge.toKey, label(edge), edge.kind === "recovery"])
    const group = alternatives.get(key) ?? []
    group.push(edge)
    alternatives.set(key, group)
  }
  const transitions = [...alternatives.values()].map((group) => {
    const edge = group[0]!
    return { from: edge.fromKey, to: edge.toKey, label: label(edge), isRecovery: edge.kind === "recovery", ...(guaranteed(group) ? {} : { optional: true }) }
  })
  return {
    id: chart.id,
    initial: expanded.initialKey ?? chart.initial,
    states: expanded.configurations.map((cfg) => cfg.key),
    recoveryTargets: expanded.configurations.filter((cfg) => cfg.isRecoveryTarget).map((cfg) => cfg.key),
    transitions,
    ...(expanded.inconclusive ? { incompleteReason: findings.map((f) => f.message).join(" ") || "Incomplete source expansion." } : {}),
  }
}

// Partition refinement is monotone. Include the old block in each signature so a split
// can never be undone. Labels are untrusted strings, including separators and control bytes.
const partition = (a: Graph, b: Graph, preserveRecovery: boolean): { equivalent: boolean; count: number } => {
  const n = a.count + b.count
  const blocks = new Int32Array(n)
  if (preserveRecovery) {
    for (const state of a.recovery) blocks[state] = 1
    for (const state of b.recovery) blocks[state + a.count] = 1
  }
  let count = new Set(blocks).size
  for (;;) {
    const next = new Int32Array(n)
    const signatures = new Map<string, number>()
    for (let state = 0; state < n; state += 1) {
      const offset = state < a.count ? 0 : a.count
      const steps = (state < a.count ? a : b).steps(state - offset)
      const signature = [...steps.keys()].sort().map((key) => {
        const destinations = new Set<number>()
        for (const dest of steps.get(key) ?? []) destinations.add(blocks[dest + offset]!)
        return [key, [...destinations].sort((x, y) => x - y)]
      })
      const key = JSON.stringify([blocks[state], signature])
      const block = signatures.get(key) ?? signatures.size
      signatures.set(key, block)
      next[state] = block
    }
    blocks.set(next)
    if (signatures.size === count) return { count, equivalent: isSameBlock(blocks[a.initial]!, blocks[a.count + b.initial]!) }
    count = signatures.size
  }
}

interface Position {
  readonly left: number
  readonly right: number
  readonly usedBy: ReplySet[]
  lost: boolean
}

interface ReplySet {
  readonly position: Position
  remaining: number
}

// Every concrete weak step lies between the mandatory and possible relations. A winning
// defender against any possible challenge using only mandatory replies proves equivalence.
// Losing even with possible replies against mandatory challenges refutes it. Compute the
// greatest fixed point by propagating losses through the reachable game arena.
const defend = (a: Surface, b: Surface, robust: boolean, preserveRecovery: boolean): boolean => {
  const arena = new Map<string, Position>()
  const pending: Position[] = []
  const position = (left: number, right: number): Position => {
    const key = left + "," + right
    const existing = arena.get(key)
    if (existing) return existing
    const pair: Position = { left, right, usedBy: [], lost: false }
    arena.set(key, pair)
    return pair
  }
  const lose = (pair: Position): void => {
    if (!pair.lost) {
      pair.lost = true
      pending.push(pair)
    }
  }
  const start = position(a.may.initial, b.may.initial)
  const challenge = (pair: Position, reverse: boolean): void => {
    const source = reverse ? b : a
    const target = reverse ? a : b
    const attacks = (robust ? source.may : source.must).steps(reverse ? pair.right : pair.left)
    const replies = (robust ? target.must : target.may).steps(reverse ? pair.left : pair.right)
    for (const [key, moves] of attacks) {
      const choices = replies.get(key)
      if (choices === undefined) {
        lose(pair)
        return
      }
      for (const x of moves) {
        const set: ReplySet = { position: pair, remaining: choices.size }
        for (const y of choices) (reverse ? position(y, x) : position(x, y)).usedBy.push(set)
      }
    }
  }
  for (const pair of arena.values()) {
    if (preserveRecovery && a.may.recovery.has(pair.left) !== b.may.recovery.has(pair.right)) lose(pair)
    if (!pair.lost) challenge(pair, false)
    if (!pair.lost) challenge(pair, true)
  }
  for (const pair of pending) {
    for (const set of pair.usedBy) {
      set.remaining -= 1
      if (set.remaining === 0) lose(set.position)
    }
  }
  return !start.lost
}

const missing = (a: Surface, b: Surface): string[] => {
  const possible = new Set([...b.may.actions.values()].map((x) => x.label))
  return [...new Set([...a.must.actions.values()].map((x) => x.label).filter((label) => !possible.has(label)))].sort()
}

const recoveryDifferences = (a: Surface, b: Surface): string[] =>
  [...a.must.actions].filter(([key, action]) => action.isRecovery && !b.may.actions.has(key)).map(([, action]) => action.label)

/** Decide weak bisimulation. An incomplete source or unresolved guard dependency is never a proof. */
export const checkWeakBisimulation = (left: PlasticityLts, right: PlasticityLts, options?: PlasticityOptions): PlasticityReport => {
  const a = surface(left, options?.maxConfigurations)
  const b = surface(right, options?.maxConfigurations)
  const ids = { surfaceA: left.id, surfaceB: right.id }
  if (typeof a === "string" || typeof b === "string") {
    return {
      ...ids,
      ok: false,
      equivalent: false,
      inconclusive: true,
      partitionCount: 0,
      missingInA: [],
      missingInB: [],
      recoveryMismatch: [],
      reason: [a, b].filter((x) => typeof x === "string").join(" "),
    }
  }
  const preserve = options?.preserveRecoveryTargets ?? true
  const exact = a.may === a.must && b.may === b.must
  const recoveryMismatch = [...new Set([...recoveryDifferences(a, b), ...recoveryDifferences(b, a)])].sort()
  const base = partition(a.may, b.may, preserve)
  const equivalent = isPlasticityClean(recoveryMismatch.length) && base.equivalent && (exact || defend(a, b, true, preserve))
  const inconclusive = !exact && !equivalent && defend(a, b, false, preserve)
  const common = {
    ...ids,
    ok: equivalent,
    equivalent,
    inconclusive,
    partitionCount: base.count,
    exploredStates: a.may.count + b.may.count,
    missingInA: missing(b, a),
    missingInB: missing(a, b),
    recoveryMismatch,
  }
  if (equivalent) return common
  if (inconclusive) return { ...common, reason: "Bisimulation depends on unresolved transition guards." }
  const ab = shortestWitness(a, b, options)
  const ba = shortestWitness(b, a, options)
  const witness = ab && (!ba || ab.steps.length <= ba.steps.length) ? ab : ba
  if (witness) {
    const distinguishingTrace = witness.steps.map((step) => step.label)
    return { ...common, witness, distinguishingTrace, reason: "Only " + witness.surface + " can perform the trace " + JSON.stringify(witness.steps) + "." }
  }
  return { ...common, reason: "The initial states have different branching behavior or recovery targets under weak bisimulation." }
}

/** Compare two expanded charts under the same exploration bound. */
export const checkPlasticityEquivalence = (surfaceA: Statechart, surfaceB: Statechart, options?: PlasticityOptions): PlasticityReport =>
  checkWeakBisimulation(statechartToPlasticityLts(surfaceA, options), statechartToPlasticityLts(surfaceB, options), options)

/** Compare multiple platform surfaces with a reference. */
export const checkMultiSurfacePlasticity = (reference: PlasticityLts, variants: readonly PlasticityLts[], options?: PlasticityOptions): MultiSurfacePlasticityReport => {
  const pairs = variants.map((v) => checkWeakBisimulation(reference, v, options))
  return { ok: pairs.length > 0 && pairs.every((p) => p.ok), referenceSurface: reference.id, pairs }
}

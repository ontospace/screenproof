// lemmascript-exempt(io-adapter): Pure-TS decidable DFA determinization, product intersection, complement, and witness BFS engine.
import {
  MAX_CODE,
  MIN_CODE,
  cloneFrag,
  concatFrag,
  literalFrag,
  makeNfaBuilder,
  parseRegexInto,
  sigmaStarFrag,
  unionFrag,
  type CharRange,
  type Nfa,
  type NfaBuilder,
  type NfaEdge,
} from "./regex-nfa"

export interface Dfa {
  readonly numClasses: number
  readonly classOf: (code: number) => number
  readonly representatives: readonly number[]
  readonly start: number
  readonly accept: readonly boolean[]
  readonly transitions: readonly number[]
  readonly stateCount: number
}

export type DfaBuildResult = { readonly ok: true; readonly dfa: Dfa } | { readonly ok: false; readonly reason: string }

/** Regular language spec compiled into a shared-alphabet DFA family. */
export type LangExpr =
  | { readonly kind: "exact"; readonly value: string }
  | { readonly kind: "includes"; readonly value: string }
  | { readonly kind: "startsWith"; readonly value: string }
  | { readonly kind: "endsWith"; readonly value: string }
  | { readonly kind: "regex"; readonly pattern: string }
  | { readonly kind: "union"; readonly items: readonly LangExpr[] }
  | { readonly kind: "origin" }

const buildPartition = (nfas: readonly Nfa[]): { numClasses: number; classOf: (code: number) => number; representatives: number[] } => {
  const cuts = new Set<number>([MIN_CODE, MAX_CODE + 1])
  for (const nfa of nfas) {
    for (const list of nfa.edges) {
      for (const e of list) {
        if (e.range !== null) {
          if (e.range.lo >= MIN_CODE && e.range.lo <= MAX_CODE) cuts.add(e.range.lo)
          if (e.range.hi + 1 >= MIN_CODE && e.range.hi + 1 <= MAX_CODE + 1) cuts.add(e.range.hi + 1)
        }
      }
    }
  }
  const sorted = [...cuts].sort((a, b) => a - b)
  const ranges: CharRange[] = []
  const representatives: number[] = []
  for (let i = 0; i + 1 < sorted.length; i += 1) {
    const lo = sorted[i]
    const next = sorted[i + 1]
    if (lo === undefined || next === undefined || lo >= next) continue
    ranges.push({ lo, hi: next - 1 })
    const pick = lo <= 97 && 97 < next ? 97 : lo <= 46 && 46 < next ? 46 : lo
    representatives.push(pick)
  }
  const table = new Int32Array(MAX_CODE + 1)
  table.fill(-1)
  for (let c = 0; c < ranges.length; c += 1) {
    const r = ranges[c]
    if (r === undefined) continue
    for (let code = r.lo; code <= r.hi; code += 1) table[code] = c
  }
  const classOf = (code: number): number => (code >= 0 && code <= MAX_CODE ? (table[code] ?? -1) : -1)
  return { numClasses: ranges.length, classOf, representatives }
}

const epsilonClosure = (edges: NfaEdge[][], seed: readonly number[]): number[] => {
  const seen = new Set<number>(seed)
  const stack = [...seed]
  while (stack.length > 0) {
    const st = stack.pop()
    if (st === undefined) continue
    for (const e of edges[st] ?? []) {
      if (e.range === null && !seen.has(e.to)) {
        seen.add(e.to)
        stack.push(e.to)
      }
    }
  }
  return [...seen].sort((a, b) => a - b)
}

const determinize = (
  nfa: Nfa,
  part: { numClasses: number; classOf: (code: number) => number; representatives: number[] },
  maxStates: number
): DfaBuildResult => {
  const stateMap = new Map<string, number>()
  const sets: number[][] = []
  const accept: boolean[] = []
  const transitions: number[] = []

  const getId = (states: number[]): number => {
    const key = states.join(",")
    const existing = stateMap.get(key)
    if (existing !== undefined) return existing
    const id = sets.length
    stateMap.set(key, id)
    sets.push(states)
    accept.push(states.includes(nfa.accept))
    return id
  }

  getId(epsilonClosure(nfa.edges, [nfa.start]))

  let head = 0
  while (head < sets.length) {
    if (sets.length > maxStates) return { ok: false, reason: `DFA exceeded maxStates (${maxStates})` }
    const cur = sets[head]
    head += 1
    if (cur === undefined) continue
    for (let c = 0; c < part.numClasses; c += 1) {
      const rep = part.representatives[c] ?? 0
      const moved: number[] = []
      for (const s of cur) {
        for (const e of nfa.edges[s] ?? []) {
          if (e.range !== null && rep >= e.range.lo && rep <= e.range.hi) moved.push(e.to)
        }
      }
      transitions.push(getId(epsilonClosure(nfa.edges, moved)))
    }
  }

  return {
    ok: true,
    dfa: {
      numClasses: part.numClasses,
      classOf: part.classOf,
      representatives: part.representatives,
      start: 0,
      accept,
      transitions,
      stateCount: sets.length,
    },
  }
}

const buildExprNfa = (
  ctx: NfaBuilder,
  expr: LangExpr
): { readonly ok: true; readonly nfa: Nfa } | { readonly ok: false; readonly reason: string } => {
  if (expr.kind === "exact") return { ok: true, nfa: literalFrag(ctx, expr.value) }
  if (expr.kind === "includes") {
    const mid = literalFrag(ctx, expr.value)
    return { ok: true, nfa: concatFrag(ctx, concatFrag(ctx, sigmaStarFrag(ctx), mid), sigmaStarFrag(ctx)) }
  }
  if (expr.kind === "startsWith") return { ok: true, nfa: concatFrag(ctx, literalFrag(ctx, expr.value), sigmaStarFrag(ctx)) }
  if (expr.kind === "endsWith") return { ok: true, nfa: concatFrag(ctx, sigmaStarFrag(ctx), literalFrag(ctx, expr.value)) }
  if (expr.kind === "regex") return parseRegexInto(ctx, expr.pattern)
  if (expr.kind === "origin") {
    // Includes single-label intranet hosts so unescaped regex dots like ^https://app.example$ are refuted.
    return parseRegexInto(ctx, "^https?://[a-z0-9-]+(\\.[a-z0-9-]+)*(:[0-9]{1,5})?$")
  }
  if (expr.items.length === 0) {
    const s = ctx.newState()
    const a = ctx.newState()
    return { ok: true, nfa: { start: s, accept: a, edges: ctx.edges } }
  }
  const built: Nfa[] = []
  for (const item of expr.items) {
    const r = buildExprNfa(ctx, item)
    if (!r.ok) return r
    const c = cloneFrag(ctx, r.nfa)
    built.push({ start: c.start, accept: c.accept, edges: ctx.edges })
  }
  return { ok: true, nfa: unionFrag(ctx, built) }
}

/** Run a DFA on a concrete string. */
export const dfaAccepts = (dfa: Dfa, input: string): boolean => {
  let state = dfa.start
  for (let i = 0; i < input.length; i += 1) {
    const cls = dfa.classOf(input.charCodeAt(i))
    if (cls < 0) return false
    const next = dfa.transitions[state * dfa.numClasses + cls]
    if (next === undefined) return false
    state = next
  }
  return dfa.accept[state] === true
}

/** Compile multiple language expressions onto one shared equivalence-class alphabet. */
export const compileSharedDfas = (
  exprs: readonly LangExpr[],
  maxStates = 4096
): { readonly ok: true; readonly dfas: readonly Dfa[] } | { readonly ok: false; readonly reason: string } => {
  const nfas: Nfa[] = []
  for (const expr of exprs) {
    const ctx = makeNfaBuilder()
    const built = buildExprNfa(ctx, expr)
    if (!built.ok) return built
    nfas.push(built.nfa)
  }
  const part = buildPartition(nfas)
  const dfas: Dfa[] = []
  for (const nfa of nfas) {
    const det = determinize(nfa, part, maxStates)
    if (!det.ok) return det
    dfas.push(det.dfa)
  }
  return { ok: true, dfas }
}

/**
 * Decide whether `L(include) ∩ L(domain) ⊆ L(exclude)` using exact product BFS.
 * If false, returns the shortest concrete counterexample string accepted by
 * `include` and `domain` and rejected by `exclude`.
 */
export const findProductWitness = (
  include: Dfa,
  domain: Dfa,
  exclude: Dfa,
  maxVisited = 50000
):
  | { readonly empty: true; readonly visited: number }
  | { readonly empty: false; readonly witness: string; readonly visited: number }
  | { readonly empty: "inconclusive"; readonly reason: string } => {
  const k = include.numClasses
  const key = (a: number, b: number, c: number): string => `${a},${b},${c}`
  const visited = new Set<string>()
  const queue: { readonly a: number; readonly b: number; readonly c: number; readonly str: string }[] = [
    { a: include.start, b: domain.start, c: exclude.start, str: "" },
  ]
  visited.add(key(include.start, domain.start, exclude.start))
  let head = 0
  while (head < queue.length) {
    if (visited.size > maxVisited) return { empty: "inconclusive", reason: `product BFS exceeded ${maxVisited} states` }
    const cur = queue[head]
    head += 1
    if (cur === undefined) continue
    if (include.accept[cur.a] === true && domain.accept[cur.b] === true && exclude.accept[cur.c] !== true) {
      return { empty: false, witness: cur.str, visited: visited.size }
    }
    for (let cls = 0; cls < k; cls += 1) {
      const na = include.transitions[cur.a * k + cls]
      const nb = domain.transitions[cur.b * k + cls]
      const nc = exclude.transitions[cur.c * k + cls]
      if (na === undefined || nb === undefined || nc === undefined) continue
      const nk = key(na, nb, nc)
      if (!visited.has(nk)) {
        visited.add(nk)
        const ch = String.fromCharCode(include.representatives[cls] ?? 97)
        queue.push({ a: na, b: nb, c: nc, str: cur.str + ch })
      }
    }
  }
  return { empty: true, visited: visited.size }
}

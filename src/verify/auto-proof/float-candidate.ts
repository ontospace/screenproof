// Generate a candidate for paths with several independent index, length,
// or presence tests. This is a search heuristic only. The caller must
// evaluate the original DAG under JS semantics and, for a reported witness,
// still run the exact pinned SMT query.
import { readSmtModel, smtBoolean, smtInteger } from "../smt-output"
import { evalTerm, type Scalar, type SymbolTerm, type Term } from "./float-terms"

type Guard = { readonly predicate: Term; readonly wanted: boolean }

const conjuncts = (facts: readonly Term[], goal: Term): Guard[] => {
  const visited = [new Set<Term>(), new Set<Term>()] as const
  const atoms: Guard[] = []
  const walk = (predicate: Term, wanted: boolean): void => {
    const seen = visited[wanted ? 1 : 0]
    if (seen.has(predicate)) return
    seen.add(predicate)
    if (predicate.kind === "literal") return
    if (predicate.kind === "op") {
      if (predicate.op === "not") return walk(predicate.args[0]!, !wanted)
      if ((wanted && predicate.op === "and") || (!wanted && predicate.op === "or")) {
        for (const child of predicate.args) walk(child, wanted)
        return
      }
    }
    atoms.push({ predicate, wanted })
  }
  for (const fact of facts) walk(fact, true)
  walk(goal, true)
  return atoms
}

// A satisfying integer projection can suggest a useful endpoint, even
// when some guards require full Float64. It is never sufficient evidence
// for feasibility on its own.
export const integerSeed = (model: string): Map<string, Scalar> => {
  const result = new Map<string, Scalar>()
  for (const [name, { sort, value }] of readSmtModel(model) ?? []) {
    if (!name.startsWith("spv_")) continue
    const truth = sort === "Bool" ? smtBoolean(value) : undefined
    const integer = sort === "Int" ? smtInteger(value) : undefined
    if (truth !== undefined) result.set(name, truth)
    if (integer !== undefined && integer >= -(2n ** 53n) && integer <= 2n ** 53n) result.set(name, Number(integer))
  }
  return result
}

export const seedFromGuards = (facts: readonly Term[], goal: Term, symbols: readonly SymbolTerm[], projection?: string): Map<string, Scalar> => {
  const model = new Map<string, Scalar>(symbols.map((sym) => [sym.id, sym.sort === "Bool" ? false : 0]))
  if (projection !== undefined) for (const [id, v] of integerSeed(projection)) if (model.has(id)) model.set(id, v)
  const memo = new Map<Term, Scalar | undefined>()
  const value = (t: Term) => evalTerm(t, model, memo)
  const assign = (t: Term, v: Scalar): boolean => {
    if (t.kind !== "symbol" || (t.sort === "Bool") !== (typeof v === "boolean")) return false
    if (!Object.is(model.get(t.id), v)) {
      memo.clear()
      model.set(t.id, v)
    }
    return true
  }
  const atoms = conjuncts(facts, goal)
  for (const { predicate, wanted } of atoms) assign(predicate, wanted)
  // When several slots share a presence flag, prefer a local flag
  // over forcing every alternative. Directly required flags take priority.
  const frequency = new Map<Term, number>()
  for (const { predicate } of atoms) {
    if (predicate.kind === "symbol") frequency.set(predicate, Infinity)
    if (predicate.kind === "op")
      for (const child of predicate.args)
        if (child.kind === "symbol" && child.sort === "Bool") {
          frequency.set(child, (frequency.get(child) ?? 0) + 1)
        }
  }
  for (const { predicate, wanted } of atoms) {
    if (predicate.kind !== "op" || (predicate.op !== "and" && predicate.op !== "or") || value(predicate) === wanted) continue
    const [a, b] = predicate.args
    const first = frequency.get(a!) ?? Infinity,
      second = frequency.get(b!) ?? Infinity
    if (first !== Infinity || second !== Infinity) assign(first <= second ? a! : b!, wanted)
  }
  for (const { predicate, wanted } of atoms) {
    if (predicate.kind !== "op" || value(predicate) === wanted) continue
    const [a, b] = predicate.args
    if (!a) continue
    if (predicate.op === "zero" || predicate.op === "truth") {
      assign(a, (predicate.op === "zero") === wanted ? 0 : 1)
      continue
    }
    if (!b) continue
    if (predicate.op === "eq" || predicate.op === "same") {
      const different = (v: Scalar) => (typeof v === "boolean" ? !v : v === 0 ? 1 : 0)
      const candidate = (v: Scalar) => (wanted ? v : different(v))
      // A guarded read can still be NaN until the length is set.
      // IEEE equality cannot be satisfied by copying that NaN.
      const copy = (to: Term, from: Term) => {
        const v = value(from)
        return v !== undefined && !(wanted && predicate.op === "eq" && Number.isNaN(v)) && assign(to, candidate(v))
      }
      if (!copy(a, b)) copy(b, a)
    }
  }
  // Assign equalities first, then grow dependent upper bounds. A step of
  // one can round back to the same value at the last consecutive integer.
  const step = (n: number) => Math.max(1, Math.abs(n) * Number.EPSILON)
  for (const { predicate, wanted } of atoms) {
    if (predicate.kind !== "op" || value(predicate) === wanted) continue
    const [a, b] = predicate.args
    if (!a || !b) continue
    const op = predicate.op
    if (op !== "lt" && op !== "le" && op !== "gt" && op !== "ge") continue
    const [low, high] = (op === "lt" || op === "le") === wanted ? [a, b] : [b, a]
    const strict = (op === "lt" || op === "gt") === wanted
    const lo = Number(value(low)),
      hi = Number(value(high))
    if (!assign(high, strict ? lo + step(lo) : lo)) assign(low, strict ? hi - step(hi) : hi)
  }
  // Propagate the updated dimensions through dependent lengths. For
  // equal numeric slots keep the larger trial value so both versions
  // accommodate any index already seen during this sweep.
  for (const { predicate, wanted } of atoms) {
    if (!wanted || predicate.kind !== "op" || predicate.op !== "eq") continue
    const [a, b] = predicate.args
    if (!a || !b) continue
    if (a.kind === "symbol" && b.kind === "symbol" && a.sort === "Float64" && b.sort === "Float64") {
      const common = Math.max(Number(value(a)), Number(value(b)))
      if (!Number.isNaN(common)) {
        assign(a, common)
        assign(b, common)
      }
      continue
    }
    const [source, destination] = b.kind === "symbol" ? [a, b] : [b, a]
    const v = value(source)
    if (v !== undefined && !Number.isNaN(v)) assign(destination, v)
  }
  return model
}

// Equal indexes must have equal contents. Try separating one input
// of the first violated predicate. A half-step also tests a fractional
// index between adjacent integers. Require a complete replay.
export const repairGuard = (facts: readonly Term[], goal: Term, model: Map<string, Scalar>, accept: () => boolean): boolean => {
  const memo = new Map<Term, Scalar | undefined>()
  const failed = facts.find((t) => evalTerm(t, model, memo) !== true) ?? goal
  const visited = new Set<Term>()
  const tryTerm = (t: Term): boolean => {
    if (visited.has(t)) return false
    visited.add(t)
    if (t.kind === "op") return t.args.some(tryTerm)
    if (t.kind !== "symbol") return false
    const previous = model.get(t.id)!
    const alternatives = typeof previous === "boolean" ? [!previous] : [previous + 1, previous - 1, previous + 0.5, previous - 0.5, NaN]
    for (const next of alternatives) {
      if (Object.is(previous, next)) continue
      model.set(t.id, next)
      if (accept()) return true
    }
    model.set(t.id, previous)
    return false
  }
  return tryTerm(failed)
}

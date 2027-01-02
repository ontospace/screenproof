import { constOf, type Term } from "./float-terms"

// A conditional value (for example, a lookup under two possibly equal
// keys) can be guarded independently of the values in either arm. For
// an integer projection use a fresh value for that join, retaining every
// direct guard about it. This loses the relation to its arms. SAT must
// still be validated on the original DAG.
export const projectGuardedNumbers = (facts: readonly Term[], goal: Term, abstractArithmetic = false) => {
  let arithmeticGuard = false
  const yes = new Set<Term>(),
    no = new Set<Term>()
  const aliases = new Map<Term, Term>()
  const inspect = (node: Term, wanted: boolean): void => {
    const seen = wanted ? yes : no
    if (seen.has(node)) return
    seen.add(node)
    if (node.kind !== "op") return
    const [a] = node.args
    if (node.op === "not") inspect(a!, !wanted)
    if (node.op === (wanted ? "and" : "or")) for (const t of node.args) inspect(t, wanted)
    if (wanted && (node.op === "integer" || node.op === "safe") && a?.kind === "op" && !aliases.has(a)) {
      if (a.op !== "chooseNum") {
        arithmeticGuard = true
        if (!abstractArithmetic) return
      }
      aliases.set(a, { kind: "symbol", sort: "Float64", id: "numericJoin" + aliases.size, label: "guarded result", input: false })
    }
  }
  for (const fact of facts) inspect(fact, true)
  const memo = new Map<Term, Term>()
  let changed = false
  const transfer = (node: Term): Term => {
    if (node.kind !== "op") return node
    const old = memo.get(node)
    if (old) return old
    let result = aliases.get(node)
    // A nullish numeric conversion has a NaN arm. A path assertion
    // about its guard can determine which value actually reaches a use.
    if (!result && node.op === "chooseNum") {
      const [cond, a, b] = node.args
      if (yes.has(cond!) || (cond?.kind === "op" && cond.op === "not" && no.has(cond.args[0]!))) result = transfer(a!)
      if (no.has(cond!) || (cond?.kind === "op" && cond.op === "not" && yes.has(cond.args[0]!))) result = transfer(b!)
    }
    if (!result) {
      const args = node.args.map(transfer)
      result = args.some((a, i) => a !== node.args[i]) ? { ...node, args } : node
    }
    changed ||= node !== result
    memo.set(node, result)
    return result
  }
  const constraints = facts.map(transfer),
    test = transfer(goal)
  return { facts: constraints, goal: test, changed, arithmeticGuard }
}

// A positive bound on an integer product below 2^53 is also a bound
// before binary64 rounding. Every larger integer rounds to at least
// 2^53. Work inward through positive integral scale factors until the
// two operands coincide. An integral square root then bounds each side.
export const squareLimit = (product: Term, maximum: number): { readonly base: Term; readonly bound: number } | undefined => {
  if (!Number.isSafeInteger(maximum) || maximum < 0) return
  let current = product
  let ceiling = BigInt(maximum)
  while (current.kind === "op" && current.op === "times") {
    const [a, b] = current.args
    if (a === undefined || b === undefined) return
    if (a === b) {
      // The caller also requires an integral symbol before restricting it.
      // A fractional shift of an integer need not be an integer.
      if (a.kind !== "symbol" && !(a.kind === "op" && (a.op === "plus" || a.op === "minus") && Number.isSafeInteger(constOf(a.args[1])))) return
      let bound = BigInt(Math.floor(Math.sqrt(Number(ceiling))))
      while (bound * bound > ceiling) bound--
      while ((bound + 1n) ** 2n <= ceiling) bound++
      return { base: a, bound: Number(bound) }
    }
    const scale = constOf(a.kind === "literal" ? a : b)
    if (typeof scale !== "number" || !Number.isSafeInteger(scale) || scale <= 0) return
    ceiling /= BigInt(scale)
    current = a.kind === "literal" ? b : a
  }
  return
}

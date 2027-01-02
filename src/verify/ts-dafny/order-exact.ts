// Route integral expressions through the cheap exactness lemma when interval
// propagation predicts they fit a binary64 mantissa. Every such replacement
// carries its own checked precondition. The estimates are never assumptions.
import { mapAsync } from "../../lang/ts/async"
import { mapOperands } from "./reference-call-ir"
import { assignedIn } from "./utf16-integers"
import type { IrExpr, IrFunction, IrStmt } from "./types"

type Bounds = readonly [bigint, bigint]
type Facts = ReadonlyMap<string, Bounds>
const exactLimit = 1n << 53n
const maxLength = exactLimit - 1n
const large = 1n << 1024n
const min = (a: bigint, b: bigint) => (a < b ? a : b)
const max = (a: bigint, b: bigint) => (a > b ? a : b)
const exact = (x: Bounds): boolean => x[0] >= -exactLimit && x[1] <= exactLimit
const unknown: Bounds = [-large, large]

const interval = (e: IrExpr, env: Facts): Bounds => {
  if (e.kind === "var") return env.get(e.name) ?? unknown
  if (e.kind === "int" && Number.isSafeInteger(e.value) && e.raw === undefined) return [BigInt(e.value), BigInt(e.value)]
  if (e.kind === "len") return [0n, maxLength]
  if (e.kind === "unop" && e.op === "-") {
    const [lo, hi] = interval(e.expr, env)
    return [-hi, -lo]
  }
  if (e.kind === "binop" && (e.op === "+" || e.op === "-" || e.op === "*")) {
    const [a, b] = interval(e.left, env)
    const [c, d] = interval(e.right, env)
    if (e.op === "*") {
      // Both intervals may cross zero. Avoid expanding out-of-range
      // approximations through repeated squaring. The general rounding
      // path remains available whenever this estimate is insufficient.
      if (!exact([a, b]) || !exact([c, d])) return unknown
      const products = [a * c, a * d, b * c, b * d]
      return [products.reduce(min), products.reduce(max)]
    }
    return e.op === "+" ? [a + c, b + d] : [a - d, b - c]
  }
  if (e.kind === "call" && (e.name === "SpExactNumber" || e.name === "SpIntegralNumber") && e.args[0]) {
    const range = interval(e.args[0], env)
    if (exact(range)) return range
  }
  return unknown
}

const learn = (e: IrExpr, env: Map<string, Bounds>) => {
  if (e.kind !== "binop") return
  if (e.op === "&&") {
    learn(e.left, env)
    learn(e.right, env)
    return
  }
  const less = (l: IrExpr, r: IrExpr, gap: bigint) => {
    const a = interval(l, env),
      b = interval(r, env)
    if (l.kind === "var") env.set(l.name, [a[0], min(a[1], b[1] - gap)])
    if (r.kind === "var") env.set(r.name, [max(b[0], a[0] + gap), b[1]])
  }
  if (e.op === "<=" || e.op === "<" || e.op === "==") less(e.left, e.right, e.op === "<" ? 1n : 0n)
  if (e.op === ">=" || e.op === ">" || e.op === "==") less(e.right, e.left, e.op === ">" ? 1n : 0n)
}

// If every predicted magnitude falls in a single binary64 binade, the
// representable numbers are spaced exactly 2^(exponent-52) apart. Verify
// membership at the use site before rounding, including on the negative
// side. A nearest-even tie can round up to the next binade.
const roundBinade = (n: IrExpr, [lo, hi]: Bounds): IrExpr | undefined => {
  const negative = hi < 0n
  const low = negative ? -hi : lo
  const high = negative ? -lo : hi
  if (low < exactLimit || high > BigInt(Number.MAX_VALUE) || low > high) return undefined
  const exponent = BigInt(low.toString(2).length - 1)
  const step = 1n << (exponent - 52n)
  const upper = min((step << 53n) - 1n, BigInt(Number.MAX_VALUE))
  if (high > upper) return undefined
  const int = (x: bigint): IrExpr => ({ kind: "int", value: Number(x), raw: x.toString() })
  const sign = (expr: IrExpr): IrExpr => (negative ? { kind: "unop", op: "-", expr } : expr)
  const name = "spRoundedMagnitude"
  const magnitude: IrExpr = { kind: "var", name }
  return {
    kind: "let",
    name,
    value: sign(n),
    checks: [
      { kind: "binop", op: "<=", left: int(step << 52n), right: magnitude },
      { kind: "binop", op: "<=", left: magnitude, right: int(upper) },
    ],
    body: sign({ kind: "call", name: "SpNearestEven", args: [magnitude, int(step)] }),
  }
}

const translate = (facts: Facts) => {
  const seen = new Map<IrExpr, IrExpr>()
  const map = async (expr: IrExpr): Promise<IrExpr> => {
    const prior = seen.get(expr)
    if (prior) return prior
    const e = await mapOperands(expr, map)
    let out = e
    if (e.kind === "call" && e.name === "SpIntegralNumber" && e.args[0]) {
      const range = interval(e.args[0], facts)
      out = exact(range) ? { ...e, name: "SpExactNumber" } : (roundBinade(e.args[0], range) ?? e)
    }
    seen.set(expr, out)
    return out
  }
  return map
}

const block = async (list: readonly IrStmt[], facts: Facts): Promise<IrStmt[]> => {
  const env = new Map(facts)
  return await mapAsync(list, async (s): Promise<IrStmt> => {
    const rewrite = translate(env)
    switch (s.kind) {
      case "ghost":
      case "varDecl": {
        const init = s.kind === "ghost" ? s.expr : s.init
        if (!init) {
          env.delete(s.name)
          return s
        }
        const value = await rewrite(init)
        env.set(s.name, interval(value, env))
        return s.kind === "ghost" ? { ...s, expr: value } : { ...s, init: value }
      }
      case "assign": {
        const value = await rewrite(s.value)
        if (!s.mutatesReference && !s.index) env.set(s.target, interval(value, env))
        else env.delete(s.target)
        return { ...s, value }
      }
      case "havoc":
        env.delete(s.target)
        return s
      case "block": {
        const stmts = await block(s.stmts, env)
        for (const x of assignedIn(stmts)) env.delete(x)
        return { ...s, stmts }
      }
      case "if": {
        const cond = await rewrite(s.cond)
        const yes = new Map(env)
        learn(cond, yes)
        const thenBranch = await block(s.thenBranch, yes)
        const elseBranch = s.elseBranch && (await block(s.elseBranch, env))
        for (const x of assignedIn([s])) env.delete(x)
        return { ...s, cond, thenBranch, ...(elseBranch ? { elseBranch } : {}) }
      }
      case "while": {
        for (const x of assignedIn([s])) env.delete(x)
        const head = new Map(env)
        for (const invariant of s.invariants) learn(invariant, head)
        const map = translate(head)
        const cond = await map(s.cond)
        const invariants = await mapAsync(s.invariants, map)
        const decreases = await mapAsync(s.decreases, map)
        learn(cond, head)
        const body = await block(s.body, head)
        for (const x of assignedIn(body)) head.delete(x)
        return { ...s, cond, body, invariants, decreases, ...(s.step ? { step: await block(s.step, head) } : {}) }
      }
      case "assert":
      case "expr":
        return { ...s, expr: await rewrite(s.expr) }
      case "return":
        return s.value ? { ...s, value: await rewrite(s.value) } : s
      case "throw":
      case "break":
      case "continue":
        return s
    }
  })
}

export const specializeExact = async (fn: IrFunction): Promise<IrFunction> => {
  const env = new Map<string, Bounds>()
  for (const requirement of fn.requires) learn(requirement, env)
  const map = translate(env)
  return {
    ...fn,
    body: await block(fn.body, env),
    ensures: await mapAsync(fn.ensures, map),
    decreases: await mapAsync(fn.decreases, map),
    ...(fn.bodyExpr ? { bodyExpr: await map(fn.bodyExpr) } : {}),
  }
}

// Checking a postcondition's arithmetic must use the returned value, not an
// arbitrary member of the return type. Prove the defining equation first,
// including the definedness conditions in the body itself. This equation is
// an additional obligation, never a precondition on the caller.
export const withResultEquation = (fn: IrFunction): IrFunction => {
  if (!fn.bodyExpr || fn.isRecursive || fn.isMethod || fn.isExtern || !fn.ensuresText?.length) return fn
  const equation: IrExpr = { kind: "binop", op: "==", left: { kind: "result" }, right: fn.bodyExpr }
  return { ...fn, ensures: [equation, ...fn.ensures] }
}

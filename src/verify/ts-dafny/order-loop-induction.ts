import { assignedIn } from "./utf16-integers"
import { bin } from "./number-order"
import type { IrExpr, IrStmt } from "./types"
import type { Range } from "./utf16-affine"

type Loop = Extract<IrStmt, { kind: "while" }>

// A ranked Number comparison is guarded by explicit NaN tests. Dafny's
// default inference cannot always see the order beneath those conjunctions.
// Distance in the integer embedding is a candidate measure only. Prove its
// lower bound and strict progress on the actual (possibly rounded) updates.
export const withRankMeasure = (loop: Loop): Loop => {
  if (loop.decreases.length || loop.explicitDecreases || loop.cond.kind !== "binop" || loop.cond.op !== "&&") return loop
  const order = loop.cond.right
  if (order.kind !== "binop" || (order.op !== "<" && order.op !== ">")) return loop
  const rank = (e: IrExpr) => e.kind === "call" && e.name === "SpZeroRank"
  if (!rank(order.left) && !rank(order.right)) return loop
  const distance = order.op === "<" ? bin("-", order.right, order.left) : bin("-", order.left, order.right)
  return { ...loop, decreases: [distance] }
}
// A missing key means no write, null means an untracked write, and an
// absent map means this edge cannot return to the head of the loop.
type Deltas = ReadonlyMap<string, Range | null>
type Edge = Deltas | undefined
interface Flow {
  readonly next: Edge
  readonly continued: Edge
}
const zero: Range = [0n, 0n]
const variable = (name: string): IrExpr => ({ kind: "var", name })
const integer = (n: bigint): IrExpr => ({ kind: "int", raw: String(n), value: Number(n) })

const literal = (e: IrExpr): bigint | undefined => {
  if (e.kind === "int" && e.raw === undefined && Number.isSafeInteger(e.value)) return BigInt(e.value)
  if (e.kind === "unop" && e.op === "-" && e.expr.kind === "int" && e.expr.raw === undefined && Number.isSafeInteger(e.expr.value)) return -BigInt(e.expr.value)
  return undefined
}

// Recognize only the order compiler's integral Number update. The update
// itself retains its rounding call and all of that call's preconditions.
const increment = (name: string, e: IrExpr): bigint | undefined => {
  if (e.kind !== "call" || e.name !== "SpIntegralNumber") return undefined
  const sum = e.args[0]
  if (sum?.kind !== "binop" || (sum.op !== "+" && sum.op !== "-")) return undefined
  if (sum.op === "+" && sum.right.kind === "var" && sum.right.name === name) return literal(sum.left)
  if (sum.left.kind !== "var" || sum.left.name !== name) return undefined
  const by = literal(sum.right)
  return by !== undefined && sum.op === "-" ? -by : by
}

const join = (a: Edge, b: Edge): Edge => {
  if (!a || !b) return a ?? b
  const merged = new Map<string, Range | null>()
  for (const key of new Set([...a.keys(), ...b.keys()])) {
    const left = a.get(key)
    const right = b.get(key)
    const [l, h] = left ?? zero
    const [lo, hi] = right ?? zero
    merged.set(key, left === null || right === null ? null : [l < lo ? l : lo, h > hi ? h : hi])
  }
  return merged
}

const advance = (input: Deltas, stmt: IrStmt): Flow => {
  switch (stmt.kind) {
    case "continue":
      return { next: undefined, continued: input }
    case "break":
    case "return":
      return { next: undefined, continued: undefined }
    case "assign": {
      const previous = input.get(stmt.target)
      const delta = increment(stmt.target, stmt.value)
      const [low, high] = previous ?? zero
      const next = new Map(input)
      next.set(stmt.target, previous === null || delta === undefined ? null : [low + delta, high + delta])
      return { next, continued: undefined }
    }
    case "if": {
      const yes = traverse(stmt.thenBranch, input)
      const no = traverse(stmt.elseBranch ?? [], input)
      return { next: join(yes.next, no.next), continued: join(yes.continued, no.continued) }
    }
    case "block":
      return traverse(stmt.stmts, input)
    case "while": {
      // The inner loop can have an arbitrary trip count. It receives its
      // own induction, not a single-iteration summary in the outer loop.
      const next = new Map(input)
      for (const name of assignedIn([stmt])) next.set(name, null)
      return { next, continued: undefined }
    }
    case "havoc":
    case "ghost":
    case "varDecl":
      return { next: new Map(input).set(stmt.kind === "havoc" ? stmt.target : stmt.name, null), continued: undefined }
    default:
      return { next: input, continued: undefined }
  }
}

const traverse = (body: readonly IrStmt[], input: Edge): Flow => {
  let next = input
  let continued: Edge
  for (const stmt of body) {
    if (!next) break
    const result = advance(next, stmt)
    next = result.next
    continued = join(continued, result.continued)
  }
  return { next, continued }
}

const backEdge = (loop: Loop): Edge => {
  const body = traverse(loop.body, new Map())
  const tail = traverse(loop.step ?? [], join(body.next, body.continued))
  return join(tail.next, tail.continued)
}

const cursor = (cond: IrExpr, updates: Deltas): { name: string; increasing: boolean; limit: IrExpr } | undefined => {
  if (cond.kind !== "binop") return undefined
  if (cond.op === "&&") return cursor(cond.left, updates) ?? cursor(cond.right, updates)
  if (cond.op !== "<" && cond.op !== ">") return undefined
  for (const [index, limit, increasing] of [
    [cond.left, cond.right, cond.op === "<"],
    [cond.right, cond.left, cond.op === ">"],
  ] as const) {
    if (index.kind !== "var") continue
    const change = updates.get(index.name)
    if (!change || change[0] !== change[1] || change[0] !== (increasing ? 1n : -1n)) continue
    if (limit.kind === "int" || (limit.kind === "var" && !updates.has(limit.name)) || (limit.kind === "len" && limit.target.kind === "var" && !updates.has(limit.target.name)))
      return { name: index.name, increasing, limit }
  }
  return undefined
}

const scale = (base: IrExpr, step: bigint, progress: IrExpr): IrExpr => (step === 0n ? base : bin("+", base, step === 1n ? progress : bin("*", integer(step), progress)))

/** Propose affine bounds as additional verification obligations, never
 * assumptions. Ghost entry values distinguish successive loops that update
 * the same accumulator. Bounds use mathematical integers only in the ghost
 * model. Bayleaf must prove initiation and preservation against every
 * rounded source operation, including the for-step on a continue edge. */
export const inferCounterBounds = (body: readonly IrStmt[], taken: Set<string>): readonly IrStmt[] => {
  let serial = 0
  const strengthen = (loop: Loop): IrStmt[] => {
    const updates = backEdge(loop)
    if (!updates) return [loop]
    const index = cursor(loop.cond, updates)
    if (!index) return [loop]
    const snapshots: IrStmt[] = []
    const snapshot = (name: string): IrExpr => {
      let ghost: string
      do ghost = "spLoopEntry" + ++serial
      while (taken.has(ghost))
      taken.add(ghost)
      snapshots.push({ kind: "ghost", declare: true, name: ghost, expr: variable(name) })
      return variable(ghost)
    }
    const start = snapshot(index.name)
    const i = variable(index.name)
    const progress = index.increasing ? bin("-", i, start) : bin("-", start, i)
    const within = index.increasing ? "<=" : ">="
    const invariants: IrExpr[] = [bin(within, start, i), bin("||", bin("==", i, start), bin(within, i, index.limit))]
    for (const [name, range] of updates) {
      if (name === index.name || !range) continue
      const counter = variable(name)
      const base = snapshot(name)
      const [low, high] = range
      const lower = scale(base, low, progress)
      if (low === high) invariants.push(bin("==", counter, lower))
      else invariants.push(bin("<=", lower, counter), bin("<=", counter, scale(base, high, progress)))
    }
    if (snapshots.length === 1) return [loop]
    return [...snapshots, { ...loop, invariants: [...invariants, ...loop.invariants] }]
  }
  const visit = (list: readonly IrStmt[]): IrStmt[] =>
    list.flatMap((s): IrStmt[] => {
      switch (s.kind) {
        case "block":
          return [{ ...s, stmts: visit(s.stmts) }]
        case "if":
          return [{ ...s, thenBranch: visit(s.thenBranch), ...(s.elseBranch ? { elseBranch: visit(s.elseBranch) } : {}) }]
        case "while":
          return strengthen({ ...s, body: visit(s.body), ...(s.step ? { step: visit(s.step) } : {}) })
        default:
          return [s]
      }
    })
  return visit(body)
}

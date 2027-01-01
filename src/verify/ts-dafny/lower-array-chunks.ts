import { presentSlot, slotPayload } from "./lower-array-presence"
import type { IrExpr } from "./types"

const int = (value: number): IrExpr => ({ kind: "int", value })
const empty: IrExpr = { kind: "seq", elems: [] }
const branch = (cond: IrExpr, thenExpr: IrExpr, elseExpr: IrExpr): IrExpr => ({ kind: "ternary", cond, thenExpr, elseExpr })
const width = 3

interface Traversal {
  readonly source: IrExpr
  readonly mode: "dense" | "sparse" | "source"
  readonly helper: string
  readonly captured: readonly IrExpr[]
}

/** Expose a short prefix to the solver, then recurse on the entire suffix.
 * The chunk width only affects unfolding cost. Every source element is
 * visited in order and length is checked before evaluating a callback. */
const chunk = ({ source, mode, helper, captured }: Traversal, i: number) => {
  const index = int(i)
  const done: IrExpr = { kind: "binop", op: "<=", left: { kind: "len", target: source }, right: index }
  const slot: IrExpr = { kind: "index", target: source, index }
  // Dense proof requires array coverage. Replay still checks the actual
  // key because Array.prototype.reduce and flatMap skip holes.
  const present: IrExpr | undefined =
    mode === "dense" ? undefined : mode === "sparse" ? presentSlot(slot) : { kind: "call", name: "SpOwnSlot", ownSlotTest: true, args: [source, index] }
  const element = mode === "sparse" ? slotPayload(slot) : slot
  const tail = (...args: IrExpr[]): IrExpr => ({ kind: "call", name: helper, args: [{ kind: "call", name: "SeqDrop", args: [source, index] }, ...args, ...captured] })
  return { done, present, element, tail }
}

export const reduceBody = (walk: Traversal, initial: IrExpr, fresh: (base: string) => string, step: (accumulator: IrExpr, item: IrExpr) => IrExpr): IrExpr => {
  const visit = (i: number, acc: IrExpr): IrExpr => {
    const { done, present, element, tail } = chunk(walk, i)
    if (i === width) return branch(done, acc, tail(acc))
    const name = fresh("spPartial")
    const next = step(acc, element)
    const value = present ? branch(present, next, acc) : next
    return branch(done, acc, { kind: "let", name, value, body: visit(i + 1, { kind: "var", name }) })
  }
  return visit(0, initial)
}

export const flatMapBody = (walk: Traversal, map: (item: IrExpr) => IrExpr): IrExpr => {
  const visit = (i: number): IrExpr => {
    const { done, present, element, tail } = chunk(walk, i)
    if (i === width) return branch(done, empty, tail())
    const part = map(element)
    const mapped = present ? branch(present, part, empty) : part
    return branch(done, empty, { kind: "binop", op: "+", left: mapped, right: visit(i + 1) })
  }
  return visit(0)
}

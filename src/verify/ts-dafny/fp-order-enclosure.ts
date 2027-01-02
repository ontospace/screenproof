import type { FpGrid } from "./fp-grid"
import { readSmtNodes, smtFloat64, type SmtNode } from "../smt-output"

// Order-preserving embedding of the SMT-LIB Float64 values into Z.
// Negative finite values and -oo use the complement of the magnitude.
// Ordinary equality preserves both zero signs; ordered equality identifies
// them. There is one SMT NaN, which is unordered.
const key = (value: number): string => {
  if (Number.isNaN(value)) return "9218868437227405313"
  const view = new DataView(new ArrayBuffer(8))
  view.setFloat64(0, value)
  const raw = view.getBigUint64(0)
  return raw >> 63n === 0n ? String(raw) : `(- ${(raw & 0x7fffffffffffffffn) + 1n})`
}

const prelude = `(set-logic QF_UFLIA)
(define-fun gridNaN ((v Int)) Bool (= v ${key(NaN)}))
(define-fun gridInfinite ((v Int)) Bool (or (= v ${key(Infinity)}) (= v ${key(-Infinity)})))
(define-fun gridValue ((v Int)) Int (ite (= v (- 1)) 0 v))
(define-fun gridEq ((u Int)(v Int)) Bool (and (not (gridNaN u)) (not (gridNaN v)) (= (gridValue u) (gridValue v))))
(define-fun gridLt ((u Int)(v Int)) Bool (and (not (gridNaN u)) (not (gridNaN v)) (< (gridValue u) (gridValue v))))
(define-fun gridLe ((u Int)(v Int)) Bool (and (not (gridNaN u)) (not (gridNaN v)) (<= (gridValue u) (gridValue v))))
(declare-fun gridTrunc (Int) Int)
(declare-fun gridFloor (Int) Int)
(declare-fun gridSubtract (Int Int) Int)
(declare-fun gridDivide (Int Int) Int)`

const atom = (node?: SmtNode) => (node?.kind === "atom" ? node.text : undefined)
const operators = new Set(["and", "or", "not", "ite", "=>", "="])
const order = new Map([
  ["fp.eq", "gridEq"],
  ["fp.lt", "gridLt"],
  ["fp.leq", "gridLe"],
  ["fp.gt", "gridLt"],
  ["fp.geq", "gridLe"],
  ["fp.isInfinite", "gridInfinite"],
  ["fp.isNaN", "gridNaN"],
])

/** Relax an enclosure to order constraints without bit blasting. The
 * input is the solver's closed, generated command stream. For each IEEE
 * assignment, interpret gridTrunc(key(x)) as key(trunc(x)). All constraints
 * remain true under this embedding. Only UNSAT is usable. Reject anything
 * outside this fragment so the exact solver retains the whole obligation.
 */
export const orderEnclosure = (script: string, grid?: FpGrid): string | undefined => {
  const nodes = readSmtNodes(script)
  if (!nodes) return
  const lines = [prelude]
  const fixed = new Set<string>()
  const applications: string[] = []
  const term = (node: SmtNode): string | undefined => {
    if (node.kind === "atom") return node.text
    if (node.kind !== "list") return
    const [head, ...args] = node.items
    const op = atom(head)
    if (!op) return
    if (op === "fp" || op === "_") {
      const value = smtFloat64(node)
      if (value === undefined) return
      const k = key(value)
      if (Number.isInteger(value)) fixed.add(k)
      return k
    }
    if (op === "let" && args.length === 2 && args[0]?.kind === "list") {
      const binds: string[] = []
      for (const b of args[0].items) {
        if (b.kind !== "list" || b.items.length !== 2) return
        const name = atom(b.items[0])
        const expr = term(b.items[1]!)
        if (!name || !expr) return
        binds.push(`(${name} ${expr})`)
      }
      const body = term(args[1]!)
      return body && `(let (${binds.join(" ")}) ${body})`
    }
    if (op === "fp.roundToIntegral" && atom(args[0]) === "RTZ" && args.length === 2) {
      const arg = term(args[1]!)
      return arg && `(gridTrunc ${arg})`
    }
    const name = operators.has(op) ? op : order.get(op)
    if (!name) return
    const values = args.map(term)
    if (values.some((x) => x === undefined)) return
    if (op === "fp.gt" || op === "fp.geq") values.reverse()
    return `(${name} ${values.join(" ")})`
  }
  for (const n of nodes) {
    if (n.kind !== "list") return
    const [h, a, b] = n.items
    switch (atom(h)) {
      case "set-logic":
        if (atom(a) !== "QF_FP") return
        break
      case "declare-const": {
        const name = atom(a)
        if (!name) return
        const op = grid?.operation(name)
        if (op) {
          const operands = op.args.map((raw) => {
            const list = readSmtNodes(raw)
            return list?.length === 1 ? term(list[0]!) : undefined
          })
          if (operands.some((v) => v === undefined)) return
          applications.push(`(assert (= ${name} (${op.fn} ${operands.join(" ")})))`)
        }
        if (atom(b) === "Bool") lines.push(`(declare-const ${name} Bool)`)
        else if (b?.kind === "list" && b.items.map(atom).join(" ") === "_ FloatingPoint 11 53") lines.push(`(declare-const ${name} Int)`)
        else return
        break
      }
      case "assert": {
        if (!a) return
        const value = term(a)
        if (!value) return
        lines.push(`(assert ${value})`)
        break
      }
      case "check-sat":
        break
      default:
        return
    }
  }
  for (const k of fixed) lines.push(`(assert (= (gridTrunc ${k}) ${k}))`)
  return [...lines, ...applications, "(check-sat)"].join("\n")
}

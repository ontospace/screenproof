import { utf16Term } from "./fp-utf16"
import { type FpBool, numberLiteral } from "./fp-terms"
import { readFloatBindings } from "../float-bindings"
import { readSmtModel, smtInteger } from "../smt-output"
import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness"
import type { Scalar } from "./fp-inputs"
import type { FpProgram } from "./fp-program"
import { readFpTextBindings } from "./fp-utf16"
import { createReplay, type Refutation } from "./replay-machine"
import { displayValue, type Value } from "./replay-values"
import type { IrExpr, IrFunction, IrModule } from "./types"

export interface FpWitness {
  readonly bindingText: string
  readonly failure: Refutation
}

export const floatModel = (model: string | undefined): ReadonlyMap<string, Scalar> => {
  const source = model ?? ""
  const bindings = new Map<string, Scalar>()
  for (const [name, value] of readFloatBindings(source, "fpv_")) bindings.set("fpv_" + name, value)
  for (const [name, value] of readFpTextBindings(source, "fpv_")) bindings.set("fpv_" + name, value)
  // Realization budget only. A length outside it remains an abstract
  // candidate until a real JavaScript replay can confirm the violation.
  for (const [constant, { value }] of readSmtModel(source) ?? []) {
    const name = "fpv_" + constant.slice(4)
    const length = constant.startsWith("fpl_") && !bindings.has(name) ? smtInteger(value) : undefined
    if (length !== undefined && length >= 0n && length <= 65_536n) bindings.set(name, "\0".repeat(Number(length)))
  }
  return bindings
}

const show = (value: Value): string => {
  if (Array.isArray(value)) {
    const entries = Object.entries(value)
    if (entries.length !== value.length) {
      return `Object.assign(new Array(${value.length}), {${entries.map(([key, item]) => `${key}: ${show(item)}`).join(", ")}})`
    }
  }
  return displayValue(value)
}

export const witnessReplay = (program: FpProgram, mod: IrModule) => {
  const machine = createReplay(mod)
  const fn = program.root

  return {
    feasible(bindings: ReadonlyMap<string, Scalar>): boolean {
      try {
        return machine.attempt(fn, program.inputs.reconstruct(bindings), true) === undefined
      } catch {
        return false
      }
    },
    witness(bindings: ReadonlyMap<string, Scalar>): FpWitness | undefined {
      try {
        const args = program.inputs.reconstruct(bindings)
        let failure = machine.attempt(fn, args, false, true, true)
        if (failure === undefined) return undefined
        let inputs = bindings
        try {
          const shorter = failure.kind === "recursive-progress" ? (sampleFloatBindings(program, (b) => b, inputs, 1) ?? inputs) : program.inputs.trimSuffixes(inputs)
          if (shorter !== inputs) {
            const other = machine.attempt(fn, program.inputs.reconstruct(shorter), false, true, true)
            if (
              other?.kind === failure.kind &&
              other.index === failure.index &&
              other.clause === failure.clause &&
              other.callee === failure.callee &&
              other.requirement === failure.requirement &&
              other.detail === failure.detail
            ) {
              inputs = shorter
              failure = other
            }
          }
        } catch {
          // A shorter input may leave the precondition or the replay domain.
        }
        const observed = program.inputs.visibleBindings(program.inputs.reconstruct(inputs), inputs)
        const text = observed.map(([label, value]) => `${label} = ${show(value)}`)
        if (failure.kind === "postcondition") text.push(`result = ${show(failure.value)}`)
        if (failure.kind === "progress" && failure.before !== undefined && failure.after !== undefined) {
          text.push(`declared rank ${show([...failure.before])} -> ${show([...failure.after])} at back edge ${failure.iteration}`)
        }
        if (failure.kind === "recursive-progress") text.push(`declared rank ${failure.before?.[0]} -> ${failure.after?.[0]} at recursive call`)
        if (failure.kind === "cycle") text.push(`loop head repeats at iterations ${failure.previousIteration} and ${failure.iteration}`)
        return { bindingText: text.join(", "), failure }
      } catch {
        return undefined
      }
    },
  }
}

const floats = [
  -0,
  0,
  1,
  -1,
  2,
  3,
  4,
  7,
  10,
  49,
  NaN,
  Infinity,
  -Infinity,
  0.1,
  0.2,
  0.3,
  0.5,
  1.1,
  1.4,
  1 / 3,
  1 / 7,
  1 + Number.EPSILON,
  2 ** 53,
  Number.MAX_SAFE_INTEGER - 1,
  Number.MAX_SAFE_INTEGER,
  Number.MIN_SAFE_INTEGER,
  1e20,
  1e300,
  1e308,
  1.5e308,
  Number.MAX_VALUE / 2,
  Number.MAX_VALUE,
  -Number.MAX_VALUE,
  Number.MIN_VALUE,
  2 ** -1022,
]
const hot = [0, 1, -1, 2, 2 ** 53, 1e20, 1e308, 1.5e308, Number.MAX_VALUE / 2, Number.MAX_VALUE, -Number.MAX_VALUE, Number.MIN_VALUE, 2 ** -1022, Infinity, -Infinity]

const literalsFrom = (fn: IrFunction): { numbers: number[]; texts: Set<string> } => {
  const texts = new Set<string>()
  const seen = new Set<IrExpr>()
  const values: number[] = []
  const add = (value: number): void => {
    if (!values.some((prior) => Object.is(prior, value))) values.push(value)
  }
  const visit = (value: IrExpr): void => {
    if (seen.has(value)) return
    seen.add(value)
    if (value.kind === "string") texts.add(value.value)
    if (value.kind === "call" && value.name === "SpUtf16NumberFromInt" && value.args[0]?.kind === "int") {
      const n = value.args[0].value
      if (0 <= n && n <= 65535) texts.add(String.fromCharCode(n))
    }
    if (value.kind === "real" || (value.kind === "int" && value.raw === undefined)) {
      add(value.value)
      add(-value.value)
      if (Number.isSafeInteger(value.value)) {
        add(value.value - 1)
        add(value.value + 1)
      }
    }
    childrenOf(value).forEach(visit)
  }
  for (const expr of [...fn.requires, ...fn.ensures, ...collectExprsFromStmts(fn.body)]) visit(expr)
  return { numbers: values, texts }
}

/** Sampling can supply a witnessed violation. It cannot establish a proof. */
export const sampleFloatBindings = <T>(
  program: FpProgram,
  test: (values: ReadonlyMap<string, Scalar>) => T | undefined,
  seedModel?: ReadonlyMap<string, Scalar>,
  budget = 2048,
  stop?: () => boolean
): T | undefined => {
  const slots = [...program.inputs.slots.values()]
  const { numbers: literal, texts } = literalsFrom(program.root)
  const pool = [...new Set([...literal.slice(0, 24), ...floats])]
  const values = new Map<string, Scalar>()
  const seeds = slots.map((slot) => seedModel?.get(slot.term.text) ?? (slot.term.kind === "utf16" ? "" : slot.term.kind === "bool" ? true : slot.aspect === ".length" ? 1 : -0))
  const numeric = slots.filter((slot) => slot.term.kind === "num")
  const attempt = (pick: (index: number) => Scalar): T | undefined => {
    if (budget-- <= 0 || stop?.()) return undefined
    slots.forEach((slot, index) => values.set(slot.term.text, pick(index)))
    program.inputs.sampleIndices(values, seedModel)
    return test(values)
  }
  // A satisfiable floating-point length can be several billion. Prefer
  // small realizations for replay, without constraining the SMT proof.
  for (const size of [1, 2, 0, 3]) {
    const small = attempt((i) => {
      const slot = slots[i]!
      if (slot.term.kind === "utf16") return seeds[i]!
      if (slot.aspect === ".length") return size
      if (slot.term.kind === "num") return 0
      return slot.aspect !== " exists"
    })
    if (small !== undefined) return small
  }
  const initial = attempt((index) => seeds[index]!)
  if (initial !== undefined) return initial
  // A code unit probed at k - 1 can still be read at k = 0.5 because
  // ToIntegerOrInfinity truncates -0.5 to -0. Pair exact code units
  // with both sides of the string boundaries before varying scalars.
  if (slots.some((s) => s.term.kind === "utf16")) {
    texts.add("a")
    texts.add("\ud800")
    for (const text of texts) {
      if (text.length > 2048 || budget <= 0 || stop?.()) break
      for (const n of [0, 0.5, -0.5, 1, text.length - 0.5, text.length, text.length + 0.5, ...literal.slice(0, 8)]) {
        const candidate = attempt((index) => {
          const slot = slots[index]!
          if (slot.term.kind === "utf16") return text
          if (slot.term.kind === "num" && slot.aspect !== ".length") return n
          return seeds[index]!
        })
        if (candidate !== undefined) return candidate
      }
    }
  }
  // Vary a positive coordinate around a positive baseline. A zero
  // denominator or lower endpoint can otherwise hide the whole loop.
  if (program.terms.enclosures.grid.hasSplit && numeric.length > 1) {
    for (const [i, slot] of slots.entries()) {
      if (slot.term.kind !== "num") continue
      for (const n of [2, 3, 0.5, Number.MAX_SAFE_INTEGER]) {
        const result = attempt((j) => (slots[j]!.term.kind === "num" ? (j === i ? n : 1) : seeds[j]!))
        if (result !== undefined) return result
      }
    }
  }
  for (const value of [...hot, ...pool]) {
    const diagonal = attempt((index) => (slots[index]!.term.kind === "num" && slots[index]!.aspect !== ".length" ? value : seeds[index]!))
    if (diagonal !== undefined) return diagonal
    for (const [i, slot] of slots.entries()) {
      if (slot.term.kind === "utf16") continue
      const variant = attempt((index) => (index === i ? (slot.term.kind === "bool" ? !seeds[index] : value) : seeds[index]!))
      if (variant !== undefined) return variant
    }
  }
  const roots = program.root.params.map((param) => param.name)
  const bound = (name: string): readonly [number, number] => {
    let min = -1000
    let max = 1000
    const clauses = [...program.root.requires]
    while (clauses.length) {
      const expr = clauses.pop()!
      if (expr.kind !== "binop") continue
      if (expr.op === "&&") clauses.push(expr.left, expr.right)
      const read = (value: IrExpr): number | undefined => {
        if (value.kind === "int" || value.kind === "real") return value.value
        if (value.kind === "unop" && value.op === "-") {
          const operand = read(value.expr)
          return operand === undefined ? undefined : -operand
        }
        return undefined
      }
      if (expr.left.kind !== "var" || expr.left.name !== name) continue
      const point = read(expr.right)
      if (point === undefined || !Number.isFinite(point)) continue
      if (expr.op === ">" || expr.op === ">=" || expr.op === "==") min = point
      if (expr.op === "<" || expr.op === "<=" || expr.op === "==") max = point
    }
    return [min, max]
  }
  const ranges = slots.map((slot) => (roots.includes(slot.label) ? bound(slot.label) : [-1000, 1000]))
  let state = 0x5c2e1f3a
  const next = (): number => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0
    return state / 4294967296
  }
  for (const i of pool.slice(0, numeric.length <= 2 ? 36 : 12)) {
    if (numeric.length !== 2 || slots.length !== 2) break
    for (const j of pool.slice(0, 36)) {
      const pair = attempt((index) => (index === 0 ? i : j))
      if (pair !== undefined) return pair
    }
  }
  while (budget > 0 && !stop?.()) {
    const result = attempt((index) => {
      const slot = slots[index]!
      if (slot.term.kind === "utf16") return seeds[index]!
      if (slot.term.kind === "bool") return next() < 0.5
      if (slot.aspect === ".length") return Math.floor(next() * 10)
      const [min, max] = ranges[index]!
      const fraction = next()
      return fraction < 0.25 ? pool[Math.floor(next() * pool.length)]! : min! + (max! - min!) * next()
    })
    if (result !== undefined) return result
  }
  return undefined
}

export const pinInputs = (program: FpProgram, exact: FpProgram, values: ReadonlyMap<string, Scalar>) => {
  const pins: FpBool[] = []
  for (const [key, { term }] of exact.inputs.slots) {
    const source = program.inputs.slots.get(key)
    if (!source) continue
    const value = values.get(source.term.text)
    const literal =
      term.kind === "utf16" && typeof value === "string"
        ? utf16Term(value)
        : term.kind === "num" && typeof value === "number"
          ? numberLiteral(value).text
          : term.kind === "bool" && typeof value === "boolean"
            ? String(value)
            : undefined
    if (literal !== undefined) pins.push({ kind: "bool", text: `(= ${term.text} ${literal})` })
  }
  return pins
}

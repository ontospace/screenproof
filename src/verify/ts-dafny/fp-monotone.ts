import { encodeFloat64Smt as fp } from "./fp-numeric"
import { CeilingCoverage } from "./fp-ceiling"
import type { FpNum } from "./fp-terms"

type Image = {
  readonly key: string
  readonly input: string
  readonly evaluate: (x: number) => number
}
type Cut = { readonly lower: boolean; readonly endpoint: number; readonly guard: string }

// Adjacent binary64 values, treating the two zero encodings as one value
// for ordered comparisons only. A strict lower endpoint is the successor
// of the constant, even when the next arithmetic operation rounds it back.
const successor = (x: number) => {
  if (x === 0) return Number.MIN_VALUE
  const bits = new DataView(new ArrayBuffer(8))
  bits.setFloat64(0, x)
  bits.setBigUint64(0, bits.getBigUint64(0) + (x > 0 ? 1n : -1n))
  return bits.getFloat64(0)
}

const literalArithmetic = (op: string, x: number, y: number): number | undefined => {
  if (op === "+") return x + y
  if (op === "-") return x - y
  if (op === "*") return x * y
  if (op === "/") return x / y
  return undefined
}

// RN is nondecreasing on ordered reals including underflow and overflow.
// Finite translations and positive finite scale factors preserve the
// non-NaN domain, even at infinity. These implications only constrain
// numerical order. None equates the bit patterns of the two zeros.
const monotone = (op: string, x: string, c: number | undefined): Image | undefined => {
  if (op === "MathCeil") return { key: op, input: x, evaluate: Math.ceil }
  if (op === "MathFloor") return { key: op, input: x, evaluate: Math.floor }
  if (op === "MathTrunc") return { key: op, input: x, evaluate: Math.trunc }
  if (c === undefined || !Number.isFinite(c)) return undefined
  if (op === "MathMax") return { key: op + c, input: x, evaluate: (value) => Math.max(value, c) }
  if (op === "+" || op === "-" || ((op === "*" || op === "/") && c > 0)) return { key: op + c, input: x, evaluate: (value) => literalArithmetic(op, value, c)! }
  return undefined
}

export class FpMonotone {
  private readonly coverage = new CeilingCoverage()
  private readonly constants = new Map<string, number>()
  private readonly images = new Map<string, Image>()
  private readonly cuts = new Map<string, Map<string, Cut>>()
  private readonly adds = new Map<string, { readonly z: string; readonly other: string }[]>()

  private constant(term: FpNum) {
    return term.literal ?? this.constants.get(term.text)
  }

  compare(op: "<" | "<=" | ">" | ">=", a: FpNum, b: FpNum): void {
    this.coverage.compare(a.text, b.text)
    const left = this.constant(a)
    const c = left ?? this.constant(b)
    if (c === undefined || !Number.isFinite(c)) return
    const input = left === undefined ? a.text : b.text
    const lower = (op === ">" || op === ">=") === (left === undefined)
    const strict = op === "<" || op === ">"
    const endpoint = strict ? (lower ? successor(c) : -successor(-c)) : c
    const guard = `(fp.${lower ? "geq" : "leq"} ${input} ${fp(endpoint)})`
    const cuts = this.cuts.get(input) ?? new Map<string, Cut>()
    cuts.set(guard, { lower, endpoint, guard })
    // An early return or a throw leaves the opposite side of a threshold.
    // Keep its own ordered guard: NaN satisfies neither side.
    const other = strict ? c : lower ? -successor(-c) : successor(c)
    const complement = `(fp.${lower ? "leq" : "geq"} ${input} ${fp(other)})`
    cuts.set(complement, { lower: !lower, endpoint: other, guard: complement })
    this.cuts.set(input, cuts)
  }

  track(op: string, x: FpNum, y: FpNum | undefined, z: string): string[] {
    const a = this.constant(x),
      b = y && this.constant(y)
    if (op === "+" && y) {
      for (const [base, other] of [
        [x.text, y.text],
        [y.text, x.text],
      ] as const) {
        const list = this.adds.get(base) ?? []
        list.push({ z, other })
        this.adds.set(base, list)
      }
    }
    this.coverage.track(op, z, x.text, a, y?.text, b)
    if (a !== undefined && b !== undefined) {
      const n = literalArithmetic(op, a, b)
      if (n !== undefined) {
        this.constants.set(z, n)
        return [`(assert (= ${z} ${fp(n)}))`]
      }
    }
    const image = y && (op === "+" || op === "*" || op === "MathMax") && a !== undefined ? monotone(op, y.text, a) : monotone(op, x.text, b)
    if (!image) return []
    this.images.set(z, image)
    if (op === "MathMax") return [] // Retain the exact extremum equation.
    return [`(assert (= (fp.isNaN ${image.input}) (fp.isNaN ${z})))`]
  }

  // Relate applications of the same transform only after def-use slicing.
  // A comparison must not pull unrelated arithmetic into the live query.
  relations(live: ReadonlySet<string>): string[] {
    const clauses = this.coverage.relations(live)
    const groups = new Map<string, Map<string, string>>()
    for (const [z, image] of this.images) {
      if (!live.has(z)) continue
      const group = groups.get(image.key) ?? new Map<string, string>()
      for (const [prior, other] of group) {
        clauses.push(`(assert (=> (fp.leq ${other} ${image.input}) (fp.leq ${prior} ${z})))`)
        clauses.push(`(assert (=> (fp.leq ${image.input} ${other}) (fp.leq ${z} ${prior})))`)
      }
      group.set(z, image.input)
      groups.set(image.key, group)
    }
    // Round-to-nearest-even addition is monotone in either operand when the
    // shared addend is finite and neither varying operand is NaN.
    for (const [base, entries] of this.adds) {
      const liveAdds = entries.filter((e) => live.has(e.z))
      for (let i = 0; i < liveAdds.length; i++) {
        for (let j = i + 1; j < liveAdds.length; j++) {
          const p = liveAdds[i]!,
            q = liveAdds[j]!
          if (p.z === q.z) continue
          const ok = `(and (not (fp.isNaN ${base})) (not (fp.isInfinite ${base})) (not (fp.isNaN ${p.other})) (not (fp.isNaN ${q.other})))`
          clauses.push(`(assert (=> (and ${ok} (fp.leq ${p.other} ${q.other})) (fp.leq ${p.z} ${q.z})))`)
          clauses.push(`(assert (=> (and ${ok} (fp.leq ${q.other} ${p.other})) (fp.leq ${q.z} ${p.z})))`)
          clauses.push(`(assert (=> (and ${ok} (fp.eq ${p.other} ${q.other})) (fp.eq ${p.z} ${q.z})))`)
        }
      }
    }
    return clauses
  }

  // Contract comparisons can be translated after the return expression.
  // Instantiate their conditional bounds only when emitting the summary.
  bounds(z: string): string[] {
    if (!this.cuts.size) return []
    const transforms: Image[] = []
    const clauses: string[] = []
    let image = this.images.get(z)
    while (image) {
      transforms.unshift(image)
      for (const { guard, lower, endpoint } of this.cuts.get(image.input)?.values() ?? []) {
        const value = transforms.reduce((v, f) => f.evaluate(v), endpoint)
        clauses.push(`(assert (=> ${guard} (fp.${lower ? "geq" : "leq"} ${z} ${fp(value)})))`)
      }
      image = this.images.get(image.input)
    }
    return clauses
  }
}

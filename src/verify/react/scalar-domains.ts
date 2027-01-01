import { all, any, literal, not, term, type Scalar, type Term } from "../auto-proof/float-terms"
import { isV4Uuid } from "./evidence"
import { literal as js, type Atom, type Choice, type Value } from "./model"
import { calc, concrete } from "./values"

// String equality needs one representative for each literal, plus one fresh
// value per input (they can all differ). UUID inputs may alias arbitrary
// strings, so both kinds share the same table. Numeric operations never see
// these tags. String order, coercion and concatenation need a different theory.
export class ScalarDomains {
  private readonly names = new Map<string, number>()
  private readonly strings: string[] = []
  readonly inputs = new Map<string, Atom>()
  private readonly unrestricted = new Set<string>()

  constructor(predicates: readonly Choice[]) {
    const collect = (v: Value): void => {
      if (v.kind === "state-read" || v.kind === "context-read") collect(v.current)
      if (v.kind === "literal" && typeof v.value === "string") this.add(v.value)
      if (v.kind === "calc") for (const arg of v.args) collect(arg)
      if (v.kind !== "atom") return
      const prior = this.inputs.get(v.id)
      if (prior && (!prior.domain || !v.domain || !v.domain.every((x) => prior.domain?.includes(x)) || !prior.domain.every((x) => v.domain?.includes(x))))
        this.unrestricted.add(v.id)
      this.inputs.set(v.id, v)
      for (const x of v.domain ?? []) if (typeof x === "string") this.add(x)
    }
    this.add("")
    for (const c of predicates) collect(c.test)
    let fresh = 0
    for (const a of this.inputs.values()) {
      if (a.type !== "string" || (a.domain && !this.unrestricted.has(a.id))) continue
      let name: string
      do {
        const k = ++fresh
        name = a.intrinsic === "uuid-v4" ? "00000000-0000-4000-8000-" + String(k).padStart(12, "0") : "input " + k
      } while (this.names.has(name))
      this.add(name)
    }
  }

  private add(x: string): void {
    if (!this.names.has(x)) this.names.set(x, this.strings.push(x) - 1)
  }
  code(x: string): number | undefined {
    return this.names.get(x)
  }
  pin(x: Value): Scalar | undefined {
    if (x.kind !== "literal") return
    if (typeof x.value === "string") return this.names.get(x.value)
    return typeof x.value === "boolean" || typeof x.value === "number" ? x.value : undefined
  }
  decode(a: Atom, n: Scalar): Value | undefined {
    if (a.type !== "string") return js(n)
    const s = typeof n === "number" ? this.strings[n] : undefined
    return s === undefined ? undefined : js(s)
  }
  restrictions(input: Atom, x: Term): Term[] {
    const limits: Term[] = []
    const domain = this.unrestricted.has(input.id) ? undefined : input.domain
    if (input.type === "string") {
      const values = this.strings.flatMap((name, id) => {
        if (input.intrinsic === "uuid-v4" && !isV4Uuid(name)) return []
        if (domain && !domain.includes(name)) return []
        return [term("same", x, literal(id))]
      })
      limits.push(any(values))
    } else if (domain && domain.every((v) => typeof v === "boolean" || typeof v === "number")) {
      // TypeScript's zero literal type admits both signs of zero.
      limits.push(any(domain.map((v) => term(v === 0 ? "eq" : "same", x, literal(v as Scalar)))))
    }
    if (x.sort === "Float64" && input.type !== "string") {
      if (input.origin === "index") limits.push(all([term("integer", x), term("ge", x, literal(0)), not(term("same", x, literal(-0))), term("lt", x, literal(0xffffffff))]))
      if (input.intrinsic === "response-status" || input.intrinsic === "filtered-status") {
        const delivered = all([term("integer", x), term("ge", x, literal(200)), term("le", x, literal(999))])
        limits.push(input.intrinsic === "filtered-status" ? any([delivered, term("same", x, literal(0))]) : delivered)
      }
      if (input.intrinsic === "random") limits.push(term("ge", x, literal(0)), not(term("same", x, literal(-0))), term("lt", x, literal(1)))
      if (input.intrinsic === "clock") limits.push(term("integer", x), term("le", term("abs", x), literal(8.64e15)))
    }
    return limits
  }
}

export const replayValue = (v: Value, assignments: ReadonlyMap<string, Value>): Value => {
  const value = concrete(v)
  if (value.kind === "atom") return assignments.get(value.id) ?? value
  if (value.kind === "calc") return calc(value.op, ...value.args.map((arg) => replayValue(arg, assignments)))
  return value
}

export const replayPredicates = (predicates: readonly Choice[], assignments: ReadonlyMap<string, Value>): boolean =>
  predicates.every(({ test, positive }) => {
    const result = replayValue(test, assignments)
    return result.kind === "literal" && Boolean(result.value) === positive
  })

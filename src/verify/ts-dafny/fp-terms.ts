import { FpEnclosures } from "./fp-enclosure"
import { encodeFloat64Smt, FP_SORT } from "./fp-numeric"
import { FP_TEXT_SORT } from "./fp-utf16"
import type { IrType } from "./types"

export interface FpBool {
  readonly kind: "bool"
  readonly text: string
  readonly literal?: boolean
}
export interface FpNum {
  /** Known to be an integer in [0, 2^53-1]. */
  readonly natural?: true
  /** Exact Int denotation for a nonnegative safe integer. */
  readonly ordinal?: string
  readonly kind: "num"
  readonly text: string
  readonly literal?: number
}
export type FpScalar = FpBool | FpNum
export interface FpTextSlot {
  readonly kind: "utf16"
  readonly text: string
}
export type FpSlot = FpScalar | FpTextSlot
export type FpAccess = readonly [kind: "arg" | "field" | "index" | "map" | "variant", key: string | number]
export type FpLocation = readonly FpAccess[]
export type FpValue =
  | FpSlot
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "null" | "undefined" | "unknown" }
  | { readonly kind: "choice"; readonly cond: FpBool; readonly yes: FpValue; readonly no: FpValue }
  | { readonly kind: "record"; readonly fields: ReadonlyMap<string, FpValue>; readonly variant?: string; readonly base?: FpValue }
  | { readonly kind: "array"; readonly elems: readonly FpValue[] }
  | { readonly kind: "slice"; readonly source: FpValue; readonly offset: number; readonly length: FpNum }
  | { readonly kind: "input"; readonly location: FpLocation; readonly type: IrType; readonly variant?: string }

export const TRUE: FpBool = { kind: "bool", text: "true", literal: true }
export const FALSE: FpBool = { kind: "bool", text: "false", literal: false }
export const NULL: FpValue = { kind: "null" }
export const UNDEFINED: FpValue = { kind: "undefined" }
export const UNKNOWN: FpValue = { kind: "unknown" }
export const boolLiteral = (value: boolean): FpBool => (value ? TRUE : FALSE)
export const numberLiteral = (literal: number): FpNum => ({ kind: "num", literal, text: encodeFloat64Smt(literal) })
export const isFpScalar = (value: FpValue): value is FpScalar => value.kind === "num" || value.kind === "bool"

type Sort = FpSlot["kind"]
const sorts: Readonly<Record<Sort, string>> = { bool: "Bool", num: FP_SORT, utf16: FP_TEXT_SORT }
export class FpTerms {
  readonly enclosures = new FpEnclosures()
  readonly declarations: string[] = []
  readonly definitions: string[] = []
  readonly domain: FpBool[] = []
  private readonly named = new Map<string, string>()
  private variables = 0
  private hasText = false
  private hasRemainder = false
  private readonly lengths = new Map<string, string>()
  private readonly textInputs = new Map<string, string>()
  private readonly inverse = new WeakMap<FpBool, FpBool>()
  private readonly implied = new WeakMap<FpBool, readonly FpBool[]>()

  placeholder(kind: "num", prefix?: string): FpNum
  placeholder(kind: "bool", prefix?: string): FpBool
  placeholder(kind: FpScalar["kind"], prefix?: string): FpScalar
  placeholder(kind: "utf16", prefix?: string): FpTextSlot
  placeholder(kind: Sort, prefix?: string): FpSlot
  placeholder(kind: Sort, prefix = "fps"): FpSlot {
    const text = `${prefix}_${this.variables++}`
    const declaration = `(declare-const ${text} ${sorts[kind]})`
    if (kind === "utf16" && prefix === "fpv") this.textInputs.set(text, declaration)
    else this.declarations.push(declaration)
    if (kind === "utf16") this.hasText = true
    return { kind, text }
  }

  private intern(kind: Sort, source: string, force = false): string {
    if (!force && source.length < 160) return source
    const key = `${kind}:${source}`
    const existing = this.named.get(key)
    if (existing !== undefined) return existing
    const name = `fpt_${this.named.size}`
    this.named.set(key, name)
    // A defining equality shares the term in both the query and the model.
    // SMT equality preserves Float64 NaN and signed zero.
    this.definitions.push(`(declare-const ${name} ${sorts[kind]})`, `(assert (= ${name} ${source}))`)
    return name
  }

  // Project a bare symbolic input onto its length. Each integer n in
  // [0, MAX_SAFE_INTEGER] is inhabited by a sequence of n code units.
  // Reconnect the sequence when a proof also observes its contents.
  registerText(text: string): void {
    const length = "fpl_" + text.slice("fpv_".length)
    this.lengths.set(text, length)
    this.declarations.push("(declare-const " + length + " Int)")
    this.domain.push(this.bool("(and (<= 0 " + length + ") (<= " + length + " 9007199254740991))"))
  }

  lengthOf(text: string): string {
    return this.lengths.get(text) ?? "(seq.len " + text + ")"
  }

  useSequences(): void {
    this.hasText = true
  }

  utf16(source: string): FpTextSlot {
    this.useSequences()
    return { kind: "utf16", text: this.intern("utf16", source) }
  }

  bool(source: string): FpBool {
    return { kind: "bool", text: this.intern("bool", source) }
  }

  numericOperation(source: string, op: string, x: FpNum, y?: FpNum): FpNum {
    const result: FpNum = { kind: "num", text: this.intern("num", source, true) }
    if (op === "%") this.hasRemainder = true
    this.enclosures.track(op, x, y, result)
    return result
  }

  num(source: string): FpNum {
    return { kind: "num", text: this.intern("num", source) }
  }

  not(term: FpBool): FpBool {
    if (term.literal !== undefined) return boolLiteral(!term.literal)
    const prior = this.inverse.get(term)
    if (prior) return prior
    const complement = this.bool(`(not ${term.text})`)
    this.inverse.set(term, complement)
    this.inverse.set(complement, term)
    return complement
  }

  and(...terms: readonly FpBool[]): FpBool {
    if (terms.some((term) => term.literal === false)) return FALSE
    const args = terms.filter((term) => term.literal !== true)
    if (args.length === 0) return TRUE
    if (args.length === 1) return args[0]!
    // Keep the SMT expression as a DAG. Track only positive conjuncts
    // for local contradiction elimination. No unknown branch is discarded.
    const known = new Map<string, FpBool>()
    for (const arg of args) {
      for (const atom of [arg, ...(this.implied.get(arg) ?? [])]) {
        const contrary = this.inverse.get(atom)
        if (contrary && known.has(contrary.text)) return FALSE
        if (known.size < 64) known.set(atom.text, atom)
      }
    }
    const result = this.bool(`(and ${args.map((term) => term.text).join(" ")})`)
    this.implied.set(result, [...known.values()])
    return result
  }

  /** Syntactic check: does conjunction `under` directly imply `cond` (`true`) or `not(cond)` (`false`)? */
  implies(under: FpBool, cond: FpBool): boolean | undefined {
    if (cond.literal !== undefined) return cond.literal
    if (under === cond || under.text === cond.text) return true
    const neg = this.inverse.get(cond)
    if (neg !== undefined && (under === neg || under.text === neg.text)) return false
    const facts = this.implied.get(under)
    if (facts === undefined) return undefined
    if (facts.some((atom) => atom === cond || atom.text === cond.text)) return true
    if (neg !== undefined && facts.some((atom) => atom === neg || atom.text === neg.text)) return false
    return undefined
  }

  or(...terms: readonly FpBool[]): FpBool {
    if (terms.some((term) => term.literal === true)) return TRUE
    const args = terms.filter((term) => term.literal !== false)
    if (args.length === 0) return FALSE
    if (args.length === 1) return args[0]!
    return this.bool(`(or ${args.map((term) => term.text).join(" ")})`)
  }

  select(cond: FpBool, yes: FpValue, no: FpValue): FpValue {
    if (cond.literal !== undefined) return cond.literal ? yes : no
    if (yes === no) return yes
    if (yes.kind === "num" && no.kind === "num") return this.num(`(ite ${cond.text} ${yes.text} ${no.text})`)
    if (yes.kind === "bool" && no.kind === "bool") {
      if (yes.text === no.text) return yes
      if (yes.literal === false) return this.and(this.not(cond), no)
      if (no.literal === false) return this.and(cond, yes)
      if (yes.literal === true) return this.or(cond, no)
      if (no.literal === true) return this.or(this.not(cond), yes)
      return this.bool(`(ite ${cond.text} ${yes.text} ${no.text})`)
    }
    return { kind: "choice", cond, yes, no }
  }

  get logic(): "QF_FP" | "QF_FPBV" | "ALL" {
    return this.hasText ? "ALL" : this.hasRemainder ? "QF_FPBV" : "QF_FP"
  }

  script(assertions: readonly FpBool[], getModel: boolean, enclose = false): string {
    // Resolve def-use edges between generated SMT constants only. Source
    // identifiers never enter this namespace. Unused definitions contain
    // no restrictions on the inputs and can make feasibility as expensive
    // as proving every path.
    const needed = new Set<string>()
    const visit = (text: string) => {
      for (const token of text.matchAll(/\bfp[tv]_[0-9]+\b/g)) needed.add(token[0])
    }
    for (const term of [...this.domain, ...assertions]) visit(term.text)
    const live: string[] = []
    for (let i = this.definitions.length - 2; i >= 0; i -= 2) {
      const name = `fpt_${i / 2}`
      if (!needed.has(name)) continue
      const equation = (enclose ? this.enclosures.summary(name) : undefined) ?? this.definitions[i + 1]!
      visit(equation)
      live.push(equation, this.definitions[i]!)
    }
    return [
      `(set-logic ${this.logic})`,
      ...this.declarations,
      // Omit an unobserved body. Its unconstrained default value in a
      // model must not replace a solver-selected positive length.
      ...[...this.textInputs].flatMap(([text, decl]) => (needed.has(text) || !this.lengths.has(text) ? [decl] : [])),
      ...live.reverse(),
      ...(enclose ? this.enclosures.monotone.relations(needed) : []),
      ...(enclose ? this.enclosures.grid.relations(needed) : []),
      ...[...this.lengths].flatMap(([text, length]) => (needed.has(text) ? ["(assert (= " + length + " (seq.len " + text + ")))"] : [])),
      ...this.domain.map((term) => `(assert ${term.text})`),
      ...assertions.map((term) => `(assert ${term.text})`),
      "(check-sat)",
      ...(getModel ? ["(get-model)"] : []),
    ].join("\n")
  }
}

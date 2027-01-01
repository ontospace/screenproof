// Project scalar observations at structural locations. Human-readable labels
// are kept separate from symbolic keys.
import { instDecl } from "./lower-type-shapes"
import { createTypeEnv, resolveTypeAlias } from "./lower-types"
import { fpPredicate } from "./fp-numeric"
import { FALSE, NULL, UNDEFINED, boolLiteral, numberLiteral, type FpBool, type FpLocation, type FpNum, type FpSlot, type FpTerms, type FpTextSlot, type FpValue } from "./fp-terms"
import { utf16Term } from "./fp-utf16"
import { logicalFields, ownFlag } from "./record-own-properties"
import { noReplay, type Value } from "./replay-values"
import type { IrField, IrFunction, IrType, IrTypeDecl } from "./types"

interface Slot {
  readonly location: FpLocation
  readonly label: string
  readonly term: FpSlot
  readonly aspect: string
}
type FpInput = Extract<FpValue, { kind: "input" }>
export type Scalar = number | boolean | string
export const isFpText = (value: FpValue): boolean =>
  value.kind === "string" || value.kind === "utf16" || (value.kind === "input" && value.type.kind === "prim" && value.type.name === "string")

const keyFor = (location: FpLocation, aspect: string): string => JSON.stringify([location, aspect])

export class FpInputs {
  readonly slots = new Map<string, Slot>()
  // Compound index expressions need a stable model variable for replay.
  private readonly keys = new Map<string, FpNum>()
  private readonly aliases = new Map<string, Slot[]>()
  private readonly env = createTypeEnv()
  private readonly names: readonly string[]
  private readonly tags = new Map<string, { field: string; value: Scalar | string }>()
  readonly initial: ReadonlyMap<string, FpValue>

  constructor(
    readonly terms: FpTerms,
    readonly root: IrFunction,
    types: readonly IrTypeDecl[]
  ) {
    for (const type of types) {
      this.env.decls.set(type.name, type)
      if (type.kind !== "datatype" || type.tagField === undefined) continue
      for (const variant of type.variants) {
        if (variant.tag !== undefined) this.tags.set(variant.name, { field: type.tagField, value: variant.tag })
      }
    }
    this.names = root.params.map((param) => param.name)
    this.initial = new Map(root.params.map(({ name, type }, index) => [name, this.input([["arg", index]], type)]))
  }

  private label(location: FpLocation): string {
    const [first, ...rest] = location
    return (
      this.names[Number(first![1])] +
      rest
        .map(([kind, key]) => {
          if (kind === "variant") return ""
          if (kind === "field") return typeof key === "string" && /^[$A-Z_a-z][$\w]*$/.test(key) ? `.${key}` : `[${JSON.stringify(key)}]`
          if (kind === "index") return `[${key}]`
          return `.get(${JSON.stringify(key)})`
        })
        .join("")
    )
  }

  private symbolicKey(term: FpNum): string {
    const prior = this.keys.get(term.text)
    if (prior) return prior.text
    if ([...this.slots.values()].some((slot) => slot.term.text === term.text)) {
      this.keys.set(term.text, term)
      return term.text
    }
    const key = this.terms.placeholder("num", "fpv")
    this.terms.domain.push(this.terms.bool(`(= ${key.text} ${term.text})`))
    this.keys.set(term.text, key)
    return key.text
  }

  /** Eliminate finite array reads by congruence. At equal indices each
   * presence bit, tag and payload must agree, also for nested projections.
   * JavaScript coalesces -0 and +0 as keys. Payloads retain the sign bit. */
  private relate(slot: Slot): void {
    const { location, term, aspect } = slot
    if (!location.some(([kind]) => kind === "index")) return
    const pattern = location.map((step) => (step[0] === "index" ? ["index", null] : step))
    const key = JSON.stringify([pattern, aspect, term.kind])
    const related = this.aliases.get(key) ?? []
    const encoded = (k: number | string): string => (typeof k === "string" ? k : numberLiteral(k).text)
    for (const prior of related) {
      const equalities: FpBool[] = []
      let different = false
      for (const [i, step] of location.entries()) {
        const other = prior.location[i]![1]
        if (step[0] !== "index" || other === step[1]) continue
        if (typeof step[1] === "number" && typeof other === "number") {
          different = true
          break
        }
        equalities.push(this.terms.bool(`(fp.eq ${encoded(step[1])} ${encoded(other)})`))
      }
      if (different) continue
      const guard = this.terms.and(...equalities)
      this.terms.domain.push(this.terms.bool(`(=> ${guard.text} (= ${term.text} ${prior.term.text}))`))
    }
    related.push(slot)
    this.aliases.set(key, related)
  }

  private slot(location: FpLocation, kind: "bool", aspect?: string): FpBool
  private slot(location: FpLocation, kind: "num", aspect?: string): FpNum
  private slot(location: FpLocation, kind: "utf16", aspect?: string): FpTextSlot
  private slot(location: FpLocation, kind: FpSlot["kind"], aspect = ""): FpSlot {
    const key = keyFor(location, aspect)
    const prior = this.slots.get(key)
    if (prior !== undefined) return prior.term
    const term = this.terms.placeholder(kind, "fpv")
    const slot = { location, label: this.label(location) + aspect, term, aspect }
    this.relate(slot)
    // 2^53 - 1 code units is the language limit, not a search
    // horizon. Keep one length and one body for every symbolic string.
    if (kind === "utf16") this.terms.registerText(term.text)
    this.slots.set(key, slot)
    return term
  }

  /** Materialize a text sort only for a value actually compared in the VC. */
  text(value: FpValue): string | undefined {
    if (value.kind === "string") return utf16Term(value.value)
    if (value.kind === "utf16") return value.text
    if (value.kind === "input" && isFpText(value)) return this.slot(value.location, "utf16").text
    return undefined
  }

  private optional(location: FpLocation, type: Extract<IrType, { kind: "option" }>): FpValue {
    const some = type.absentOnly ? FALSE : this.slot(location, "bool", " is present")
    const absent = type.absence === "both" ? this.terms.select(this.slot(location, "bool", " is null when absent"), NULL, UNDEFINED) : type.absence === "null" ? NULL : UNDEFINED
    return type.absentOnly ? absent : this.terms.select(some, this.input(location, type.inner), absent)
  }

  private input(location: FpLocation, unresolved: IrType): FpValue {
    const type = resolveTypeAlias(unresolved, this.env.decls)
    if (type.kind === "option") return this.optional(location, type)
    if (type.kind === "literal") {
      if (typeof type.value === "number") return numberLiteral(type.value)
      if (typeof type.value === "boolean") return boolLiteral(type.value)
      return { kind: "string", value: type.value }
    }
    if (type.kind === "prim" && type.runtime !== "bigint") {
      if (type.name === "bool") return this.slot(location, "bool")
      if (type.name === "int" || type.name === "real" || type.name === "nat") return this.slot(location, "num")
      if (type.name === "unit") return UNDEFINED
    }
    const decl = instDecl(type, this.env.decls)
    if (decl?.kind === "datatype" && decl.tagField !== undefined && decl.variants.length > 0 && decl.variants.every((variant) => variant.tag !== undefined)) {
      const leaf = (name: string): FpValue => ({ kind: "input", location, type, variant: name })
      const terminal = leaf(decl.variants.at(-1)!.name)
      return decl.variants
        .slice(0, -1)
        .reduceRight((otherwise, variant) => this.terms.select(this.slot(location, "bool", ` is ${variant.name}`), leaf(variant.name), otherwise), terminal)
    }
    return { kind: "input", location, type }
  }

  field(target: FpInput, name: string): FpValue | undefined {
    const decl = instDecl(target.type, this.env.decls)
    if (decl?.kind === "record") {
      const field = decl.fields.find((entry) => entry.name === name)
      return field === undefined ? undefined : this.input([...target.location, ["field", name]], field.type)
    }
    if (decl?.kind !== "datatype" || target.variant === undefined) return undefined
    const variant = decl.variants.find((item) => item.name === target.variant)
    if (variant === undefined || variant.tag === undefined) return undefined
    if (decl.tagField === name) return this.input(target.location, { kind: "literal", value: variant.tag })
    const field = variant.fields.find((entry) => entry.name === name)
    return field === undefined ? undefined : this.input([...target.location, ["variant", target.variant], ["field", name]], field.type)
  }

  length(target: FpInput): FpNum | undefined {
    if (target.type.kind === "tuple") return numberLiteral(target.type.elems.length)
    if (target.type.kind !== "seq") return undefined
    const { location } = target
    const first = !this.slots.has(keyFor(location, ".length"))
    const term = this.slot(location, "num", ".length")
    if (first) {
      this.terms.domain.push(
        this.terms.bool(fpPredicate.IsSafeInt!.smt(term.text)),
        this.terms.bool(`(not (= ${term.text} ${numberLiteral(-0).text}))`),
        this.terms.bool(`(fp.geq ${term.text} ${numberLiteral(0).text})`),
        this.terms.bool(`(fp.leq ${term.text} ${numberLiteral(4294967295).text})`)
      )
    }
    return term
  }

  index(target: FpInput, index: FpNum): FpValue | undefined {
    const literal = index.literal
    if (literal !== undefined && (!Number.isInteger(literal) || literal < 0 || literal >= 4294967295)) return undefined
    const location = [...target.location, ["index", literal ?? this.symbolicKey(index)]] satisfies FpLocation
    if (target.type.kind === "tuple") {
      if (literal === undefined) return undefined
      const elem = target.type.elems[literal]
      return elem === undefined ? UNDEFINED : this.input(location, elem)
    }
    if (target.type.kind !== "seq") return undefined
    const first = !this.slots.has(keyFor(location, " exists"))
    const exists = this.slot(location, "bool", " exists")
    if (first) {
      const length = this.length(target)!
      const valid = this.terms.and(
        this.terms.bool(fpPredicate.IsInteger!.smt(index.text)),
        this.terms.bool(`(fp.geq ${index.text} ${numberLiteral(0).text})`),
        this.terms.bool(`(fp.lt ${index.text} ${length.text})`)
      )
      this.terms.domain.push(this.terms.bool(`(=> ${exists.text} ${valid.text})`))
    }
    return this.terms.select(exists, this.input(location, target.type.elem), UNDEFINED)
  }

  mapGet(target: FpInput, key: string): FpValue | undefined {
    if (target.type.kind !== "map" || target.type.objectProperties) return undefined
    const type = resolveTypeAlias(target.type.key, this.env.decls)
    if (!(type.kind === "prim" && type.name === "string") && !(type.kind === "literal" && key === type.value)) return undefined
    const location = [...target.location, ["map", key]] satisfies FpLocation
    const exists = this.slot(location, "bool", " exists")
    return this.terms.select(exists, this.input(location, target.type.value), UNDEFINED)
  }

  /** Reify one actual typed input from solver bindings. Unobserved fields
   * use a default only when the type has a constructible inhabitant. */
  /** Supply representative keys for derived expressions in a concrete
   * replay search. They are never added to the symbolic domain. Replay
   * recomputes each index from the actual candidate arguments. */
  sampleIndices(values: Map<string, Scalar>, seed?: ReadonlyMap<string, Scalar>): void {
    for (const key of this.keys.values()) {
      if (!values.has(key.text)) {
        const model = seed?.get(key.text)
        values.set(key.text, typeof model === "number" && Number.isInteger(model) && model >= 0 && model < 128 ? model : 0)
      }
    }
  }

  private concreteLocations(bindings: ReadonlyMap<string, Scalar>): Map<string, Slot> {
    if (!this.keys.size) return this.slots
    const result = new Map<string, Slot>()
    for (const slot of this.slots.values()) {
      const location: FpLocation = slot.location.map((step) => {
        if (step[0] !== "index" || typeof step[1] !== "string") return step
        const i = bindings.get(step[1])
        if (typeof i !== "number" || !Number.isInteger(i) || i < 0 || i >= 4294967295) return noReplay()
        return ["index", i]
      })
      result.set(keyFor(location, slot.aspect), { ...slot, location, label: this.label(location) + slot.aspect })
    }
    return result
  }

  /** Propose discarding an unobserved suffix of a model. This can change
   * the result of a length test. Only an independent replay can accept it. */
  trimSuffixes(bindings: ReadonlyMap<string, Scalar>): ReadonlyMap<string, Scalar> {
    const locations = this.concreteLocations(bindings)
    const needed = new Map<string, number>()
    for (const { location } of locations.values()) {
      const last = location.at(-1)
      if (last?.[0] !== "index" || typeof last[1] !== "number") continue
      const key = keyFor(location.slice(0, -1), ".length")
      needed.set(key, Math.max(needed.get(key) ?? 0, last[1] + 1))
    }
    let shorter: Map<string, Scalar> | undefined
    for (const [key, minimum] of needed) {
      const name = locations.get(key)?.term.text
      const length = name && bindings.get(name)
      if (name && typeof length === "number" && minimum < length) (shorter ??= new Map(bindings)).set(name, minimum)
    }
    return shorter ?? bindings
  }

  reconstruct(bindings: ReadonlyMap<string, Scalar>): Value[] {
    const slots = this.concreteLocations(bindings)
    const observed = (location: FpLocation, aspect: string): Scalar | undefined => {
      const slot = slots.get(keyFor(location, aspect))
      return slot === undefined ? undefined : (bindings.get(slot.term.text) ?? noReplay())
    }
    const children = (location: FpLocation, kind: FpLocation[number][0]): (number | string)[] => {
      const keys = new Set<number | string>()
      for (const slot of slots.values()) {
        const child = slot.location[location.length]
        if (child?.[0] === kind && keyFor(slot.location.slice(0, location.length), "") === keyFor(location, "")) keys.add(child[1])
      }
      return [...keys]
    }
    const materialize = (unresolved: IrType, location: FpLocation, depth: number): Value => {
      if (depth > 20) return noReplay()
      const type = resolveTypeAlias(unresolved, this.env.decls)
      const child = (inner: IrType, access: FpLocation[number]): Value => materialize(inner, [...location, access], depth + 1)
      switch (type.kind) {
        case "prim": {
          if (type.runtime === "bigint") return 0n
          if (type.name === "unit") return undefined
          if (type.name === "string") {
            const text = observed(location, "") ?? ""
            return typeof text === "string" ? text : noReplay()
          }
          const scalar = observed(location, "") ?? (type.name === "bool" ? false : 0)
          if (typeof scalar !== (type.name === "bool" ? "boolean" : "number")) return noReplay()
          if (type.name === "nat" && (typeof scalar !== "number" || !Number.isInteger(scalar) || scalar < 0)) return noReplay()
          return scalar
        }
        case "literal":
          return type.value
        case "option": {
          const some = !type.absentOnly && observed(location, " is present") === true
          if (some) return materialize(type.inner, location, depth + 1)
          return type.absence === "null" || (type.absence === "both" && observed(location, " is null when absent") === true) ? null : undefined
        }
        case "seq": {
          const length = observed(location, ".length") ?? 0
          if (typeof length !== "number" || !Number.isInteger(length) || Object.is(length, -0) || length < 0 || length > 4294967295) return noReplay()
          const elems = new Array<Value>(length)
          const known = new Set(children(location, "index").map(Number))
          if (length <= 128) {
            const elemType = resolveTypeAlias(type.elem, this.env.decls)
            const canFill = elemType.kind === "literal" || elemType.kind === "prim" || elemType.kind === "option"
            for (let i = 0; canFill && i < length; i += 1) {
              if (known.has(i)) continue
              // Prefer an ordinary concrete element for unobserved positions.
              // The solver's explicit absence flags still preserve holes.
              const number = elemType.kind === "prim" && elemType.runtime !== "bigint" && (elemType.name === "int" || elemType.name === "real")
              elems[i] = number ? NaN : child(elemType, ["index", i])
            }
          }
          for (const i of known) {
            if (observed([...location, ["index", i]], " exists") === true) {
              if (i >= length) return noReplay()
              elems[i] = child(type.elem, ["index", i])
            }
          }
          return elems
        }
        case "tuple":
          return type.elems.map((elem, i) => child(elem, ["index", i]))
        case "map": {
          if (type.objectProperties) return {}
          const map = new Map<Value, Value>()
          for (const key of children(location, "map")) {
            if (observed([...location, ["map", key]], " exists") === true) map.set(key, child(type.value, ["map", key]))
          }
          return map
        }
        case "set":
          return new Set()
        case "unknown":
          return undefined
        case "named": {
          const decl = instDecl(type, this.env.decls)
          const data = (fields: readonly IrField[], path: FpLocation): readonly (readonly [string, Value])[] =>
            logicalFields(fields).flatMap((field) => {
              const flag = ownFlag(fields, field.name)
              if (flag && observed([...path, ["field", flag.name]], "") === false) return []
              return [[field.name, materialize(field.type, [...path, ["field", field.name]], depth + 1)] as const]
            })
          if (decl?.kind === "record") return Object.fromEntries(data(decl.fields, location))
          if (decl?.kind !== "datatype" || decl.tagField === undefined || !decl.variants.length) return noReplay()
          const variant = decl.variants.slice(0, -1).find((item) => observed(location, ` is ${item.name}`) === true) ?? decl.variants.at(-1)!
          if (variant.tag === undefined) return noReplay()
          return Object.fromEntries([[decl.tagField, variant.tag], ...data(variant.fields, [...location, ["variant", variant.name]])])
        }
        case "result":
          return noReplay()
      }
    }
    return this.root.params.map((param, i) => materialize(param.type, [["arg", i]], 0))
  }

  visibleBindings(args: readonly Value[], bindings: ReadonlyMap<string, Scalar>): readonly [string, Value][] {
    const output = new Map<string, [string, Value]>()
    const observed = (location: FpLocation): { readonly value: Value } | undefined => {
      let value: Value
      for (const [kind, key] of location) {
        if (kind === "arg") value = args[Number(key)]
        else if (kind === "index" && Array.isArray(value)) value = value[Number(key)]
        else if (kind === "map" && value instanceof Map) value = value.get(key)
        else if (kind === "variant") {
          const tag = this.tags.get(String(key))
          if (tag === undefined || value === null || typeof value !== "object" || (value as Record<string, Value>)[tag.field] !== tag.value) return undefined
        } else if (kind === "field" && value !== null && typeof value === "object" && Object.hasOwn(value, key)) {
          value = (value as Record<string, Value>)[String(key)]
        } else return undefined
      }
      return { value }
    }
    for (const [i, arg] of args.entries()) {
      if (Array.isArray(arg)) output.set(keyFor([["arg", i]], ""), [this.names[i]!, arg])
    }
    for (const slot of this.concreteLocations(bindings).values()) {
      if (Array.isArray(args[Number(slot.location[0]?.[1])])) continue
      const accessor = observed(slot.location)
      if (accessor === undefined) continue
      const value = accessor.value
      const key = keyFor(slot.location, slot.aspect === ".length" ? ".length" : "")
      if (slot.aspect === ".length" && Array.isArray(value)) output.set(key, [slot.label, value.length])
      else if (slot.aspect === "" || value === undefined || value === null) output.set(key, [this.label(slot.location), value])
      else if (slot.aspect.startsWith(" is ") && value !== null && typeof value === "object") {
        const tag = this.tags.get(slot.aspect.slice(4))
        if (tag !== undefined) output.set(key, [`${this.label(slot.location)}.${tag.field}`, (value as Record<string, Value>)[tag.field]])
      }
    }
    return [...output.values()]
  }
}

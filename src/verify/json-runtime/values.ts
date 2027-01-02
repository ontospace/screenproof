import type { ArrowFunction, FunctionDeclaration, FunctionExpression, Node } from "../../lang/ts"
import { Domain, Fault, scalar, Unsupported, type Input, type Scalar, type Shape } from "./domain"

export type Local = FunctionDeclaration | FunctionExpression | ArrowFunction
type Reference = {
  kind: "ref"
  fields: Map<string, Value>
  json: boolean
  array: boolean
  shape?: Exclude<Shape, Scalar>
}
export type Value =
  | Scalar
  | Input
  | Reference
  | { kind: "local"; fn: Local }
  | { kind: "external"; name: string; stringResult: boolean }
  | { kind: "native"; name: string; receiver?: Value; member?: Node }
  | { kind: "caught"; fault: Fault }
  | { kind: "skip"; json: boolean }

export const native = (name: string): Value => ({ kind: "native", name })
export const ref = (array: boolean, json = false): Reference => ({ kind: "ref", fields: new Map(), json, array })
export const undefinedValue = scalar(undefined)
export const nullish = (v: Value) => v.kind === "skip" || (v.kind === "scalar" && (v.value === undefined || v.value === null))
export const unskip = (v: Value) => (v.kind === "skip" ? scalar(undefined, v.json) : v)
export const typeOf = (v: Value): string => {
  if (v.kind === "input") return "string"
  if (v.kind === "scalar") return typeof v.value
  if (v.kind === "native" && ["JSON", "console", "globalThis"].includes(v.name)) return "object"
  if (v.kind === "local" || v.kind === "native" || v.kind === "external") return "function"
  if (v.kind === "skip") return "undefined"
  return "object"
}

const allocate = (shape: Shape): Value => (shape.kind === "scalar" ? shape : { ...ref(shape.kind === "array", true), shape })
const literal = (raw: unknown, depth = 0): Value => {
  if (depth > 128) throw new Unsupported("Literal nesting exceeds the heap bound.")
  if (raw === null || typeof raw === "boolean" || typeof raw === "number" || typeof raw === "string") return scalar(raw, true)
  if (typeof raw !== "object") throw new Unsupported("Unsupported JSON value.")
  const target = ref(Array.isArray(raw), true)
  for (const [k, v] of Object.entries(raw)) target.fields.set(k, literal(v, depth + 1))
  return target
}
const isIndex = (key: string) => String(Number(key)) === key && Number.isInteger(Number(key)) && Number(key) >= 0 && Number(key) < 4294967295
const inherited = (proto: object, key: string, json: boolean): Value => {
  if (!(key in proto)) return scalar(undefined, json)
  if (key === "__proto__") throw new Unsupported("Inherited prototype read.")
  return native("prototype." + key)
}

export class Heap extends Domain {
  parses = 0
  projections = 0
  conversions = 0

  private observe(v: Value) {
    if ((v.kind === "ref" || v.kind === "scalar") && v.json) this.projections++
  }

  parseValue(value: Value, site: Node): Value {
    this.parses++
    this.trace.push("JSON.parse@" + site.getStart())
    if (value.kind === "input") {
      const tree = this.parse(value)
      if (tree !== "invalid") return allocate(tree)
    } else if (value.kind === "scalar" && !value.variation) {
      try {
        return literal(JSON.parse(String(value.value)))
      } catch (e) {
        if (!(e instanceof SyntaxError)) throw e
      }
    } else throw new Unsupported("JSON.parse needs an input string or a concrete primitive.")
    throw new Fault(site, "SyntaxError", "JSON.parse can receive malformed text.")
  }

  truth(value: Value): boolean {
    if (value.kind === "input") return this.nonempty(value)
    if (value.kind === "scalar") {
      if (value.variation === "unknown") throw new Unsupported("Branch depends on a converted value.")
      return Boolean(value.value)
    }
    return value.kind !== "skip"
  }

  equal(a: Value, b: Value): boolean {
    if (typeOf(a) !== typeOf(b)) return false
    if (a === b) return true
    if (a.kind === "input" || b.kind === "input") {
      if ((a.kind === "scalar" && a.value === "" && !a.variation) || (b.kind === "scalar" && b.value === "" && !b.variation)) return this.truth(a) === this.truth(b)
      throw new Unsupported("Raw text comparison requires an additional string partition.")
    }
    if (a.kind === "scalar" && b.kind === "scalar") {
      if (!a.variation && !b.variation) return a.value === b.value
      if (this.truth(a) !== this.truth(b)) return false
      throw new Unsupported("Equality distinguishes members of a JSON scalar class.")
    }
    if (a.kind === "local" && b.kind === "local") throw new Unsupported("Closure identity comparison.")
    if (a.kind === "native" || b.kind === "native" || a.kind === "external" || b.kind === "external") throw new Unsupported("Host identity comparison.")
    return false
  }

  read(receiver: Value, key: string, site: Node): Value {
    this.observe(receiver)
    if (receiver.kind === "input" && key === "length") return this.nonempty(receiver) ? scalar(1, false, "nonzero") : scalar(0)
    if (receiver.kind === "native") {
      const name = receiver.name + "." + key
      if (["JSON.parse", "Array.isArray", "Object.hasOwn", "console.log", "console.info", "console.warn", "console.error"].includes(name)) return native(name)
      if (receiver.name === "globalThis" && ["JSON", "String", "Object", "Array"].includes(key)) return native(key)
      throw new Unsupported("Unmodeled native property " + name + ".")
    }
    if (receiver.kind === "caught" && key === "name") return scalar(receiver.fault.exception)
    if (receiver.kind === "ref") {
      const { fields, shape } = receiver
      if (fields.has(key)) return fields.get(key)!
      if (shape?.kind === "array" && key === "length") {
        return this.present(shape, 0) ? scalar(1, true, "nonzero") : scalar(0, true)
      }
      if (receiver.array && key === "length") return scalar(fields.size, receiver.json)
      const child = shape?.kind === "object" ? this.readField(shape, key) : shape?.kind === "array" && isIndex(key) ? this.element(shape, Number(key)) : undefined
      if (child) {
        const value = allocate(child)
        fields.set(key, value)
        return value
      }
      return inherited(receiver.array ? Array.prototype : Object.prototype, key, receiver.json)
    }
    if (receiver.kind === "scalar") {
      const { value, json, variation } = receiver
      if (value === undefined || value === null) {
        if (!json) throw new Unsupported("Nullish access outside the parsed JSON tree.")
        throw new Fault(site, "TypeError", "Property access on " + String(value) + " after parsing.")
      }
      if (typeof value === "string") {
        if (key === "length") return scalar(value.length, json, variation)
        if (isIndex(key)) {
          // Index zero of any nonempty string is one nonempty UTF-16 unit.
          if (key === "0" && variation === "nonzero") return scalar("x", json, "nonzero")
          if (variation) throw new Unsupported("Indexing an unconstrained string.")
          return scalar(value[Number(key)], json)
        }
      }
      return inherited(Object(value), key, json)
    }
    throw new Unsupported("Unmodeled receiver for property " + key + ".")
  }

  has(receiver: Reference, key: string): boolean {
    if (receiver.fields.has(key)) return true
    if (receiver.shape?.kind === "object") return !!this.own(receiver.shape, key)
    if (receiver.array && key === "length") return true
    if (receiver.shape?.kind === "array" && isIndex(key)) return this.present(receiver.shape, Number(key))
    return false
  }

  write(receiver: Value, key: string, value: Value) {
    if (receiver.kind !== "ref" || receiver.array || key === "__proto__") throw new Unsupported("Write to a prototype, array or unknown target.")
    receiver.fields.set(key, value)
    if (receiver.json && value.kind === "ref") value.json = true
  }

  stringify(value: Value, site: Node): Scalar | Input {
    this.observe(value)
    this.conversions++
    this.trace.push("ToString@" + site.getStart())
    if (value.kind === "input" || (value.kind === "scalar" && typeof value.value === "string")) return value
    if (value.kind === "scalar") return value.variation ? scalar("", false, "unknown") : scalar(String(value.value))
    if (value.kind !== "ref") throw new Unsupported("Unmodeled string conversion.")
    this.convert(value, site, new Set())
    if (value.array) return scalar("", false, "unknown")
    return scalar("[object Object]")
  }

  private convert(value: Reference, site: Node, active: Set<Reference>) {
    if (active.has(value)) throw new Unsupported("Cyclic array conversion.")
    if (value.array) {
      active.add(value)
      // Another parse of the same source can have observed an element
      // while this allocation has yet to read it.
      if (value.shape?.kind === "array") {
        for (const [index, shape] of value.shape.items) if (!value.fields.has(String(index))) value.fields.set(String(index), allocate(shape))
      }
      for (const child of value.fields.values()) {
        if (child.kind === "ref") this.convert(child, site, active)
        else if (child.kind !== "scalar" && child.kind !== "input") throw new Unsupported("Unmodeled array element coercion.")
      }
      if (value.shape?.kind === "array" && this.restThrows(value.shape))
        throw new Fault(site, "TypeError", "Array join reaches an object whose own toString hides the inherited method.", true)
      active.delete(value)
      return
    }
    // Neither of JSON's ordinary data properties can be callable. If
    // toString is shadowed, valueOf is absent, noncallable, or inherited
    // from Object.prototype (returns the object). None returns a primitive.
    for (const key of ["toString", "valueOf"]) {
      const field = value.fields.get(key)
      if (field && typeOf(field) === "function") throw new Unsupported("User-defined primitive conversion hook.")
    }
    if (this.has(value, "toString")) {
      if (!value.json && ![...active].some((v) => v.json)) throw new Unsupported("Conversion failed outside the parsed JSON tree.")
      throw new Fault(site, "TypeError", "An own toString property hides the inherited method and valueOf cannot produce a primitive.", active.size > 0)
    }
  }
}

// A finite, demand-driven partition of strings for JSON.parse.
// JSON values form trees. Every finite combination of observed own fields,
// array elements and scalar classes has a JSON encoding. For an operation
// which can distinguish two values in a class we must split again or stop.
import type { Node } from "../../lang/ts"

export class Unsupported extends Error {}
export class Split {
  constructor(
    readonly label: string,
    readonly alternatives: readonly string[]
  ) {}
}
export class Fault {
  constructor(
    readonly site: Node,
    readonly exception: "TypeError" | "SyntaxError",
    readonly reason: string,
    readonly throughArray = false
  ) {}
}

type Primitive = null | boolean | string | number | undefined
export type Scalar = { kind: "scalar"; value: Primitive; json: boolean; variation?: "nonzero" | "unknown" }
export const scalar = (value: Primitive, json = false, variation?: Scalar["variation"]): Scalar => ({ kind: "scalar", value, json, variation })
type Cell = { value?: Shape }
type RecordShape = { kind: "object"; fields: Map<string, Cell | undefined> }
type ArrayShape = { kind: "array"; items: Map<number, Shape>; min: number; max: number; rest?: "safe" | "throws"; witness?: number }
type Shape = Scalar | RecordShape | ArrayShape
export type Input = { kind: "input"; label: string; nonempty?: boolean; tree?: Shape | "invalid" }

// The witness tree describes the original input only. Each parse allocates
// a fresh heap, even when two calls consume the exact same text.
const witness = (shape: Shape): unknown => {
  if (shape.kind === "scalar") return shape.value
  if (shape.kind === "object") {
    const entries = []
    for (const [key, cell] of shape.fields) if (cell) entries.push([key, cell.value ? witness(cell.value) : null])
    return Object.fromEntries(entries)
  }
  const entries: unknown[] = Array.from({ length: shape.min }, () => null)
  for (const [i, child] of shape.items) entries[i] = witness(child)
  if (shape.witness !== undefined) entries[shape.witness] = [{ toString: null }]
  return entries
}

export class Domain {
  readonly trace: string[] = []
  private readonly inputs = new Map<string, Input | Primitive>()
  private cursor = 0
  constructor(private readonly prefix: readonly number[]) {}
  choose<const T extends string>(label: string, alternatives: readonly T[]): T {
    const i = this.prefix[this.cursor++]
    if (i === undefined) throw new Split(label, alternatives)
    const result = alternatives[i]!
    this.trace.push(label + "=" + result)
    return result
  }
  text(label: string): Input {
    const value: Input = { kind: "input", label }
    this.inputs.set(label, value)
    return value
  }
  fixed(label: string, value: Primitive): Scalar {
    this.inputs.set(label, value)
    return scalar(value)
  }
  evidence(): Record<string, unknown> {
    return Object.fromEntries(
      [...this.inputs].map(([key, v]) => {
        if (!v || typeof v !== "object") return [key, v]
        const raw = !v.tree || v.tree === "invalid" ? (v.nonempty ? "!" : "") : JSON.stringify(witness(v.tree))
        return [key, raw]
      })
    )
  }
  nonempty(input: Input): boolean {
    return (input.nonempty ??= this.choose(input.label, ["empty", "nonempty"]) === "nonempty")
  }
  parse(input: Input): Shape | "invalid" {
    if (input.tree) return input.tree
    if (input.nonempty === false || this.choose(input.label, ["invalid", "valid"]) === "invalid") return (input.tree = "invalid")
    input.nonempty = true
    return (input.tree = this.shape(input.label))
  }
  private shape(label: string): Shape {
    switch (this.choose(label, ["null", "false", "true", "zero", "nonzero", "empty string", "nonempty string", "object", "array"])) {
      case "null":
        return scalar(null, true)
      case "false":
        return scalar(false, true)
      case "true":
        return scalar(true, true)
      // -0 belongs to the zero class. Overflowing exponents belong to
      // nonzero. Only typeof, truth and equality to zero observe this class.
      case "zero":
        return scalar(0, true)
      case "nonzero":
        return scalar(1, true, "nonzero")
      case "empty string":
        return scalar("", true)
      case "nonempty string":
        return scalar("x", true, "nonzero")
      case "object":
        return { kind: "object", fields: new Map() }
      case "array":
        return { kind: "array", items: new Map(), min: 0, max: 4294967295 }
    }
  }
  own(record: RecordShape, key: string): Cell | undefined {
    if (!record.fields.has(key)) record.fields.set(key, this.choose(key, ["missing", "own"]) === "own" ? {} : undefined)
    return record.fields.get(key)
  }
  readField(record: RecordShape, key: string): Shape | undefined {
    const cell = this.own(record, key)
    return cell ? (cell.value ??= this.shape(key)) : undefined
  }
  present(array: ArrayShape, index: number): boolean {
    if (index < array.min) return true
    if (index >= array.max) return false
    if (index > 4096) throw new Unsupported("Array index exceeds the replay bound.")
    if (this.choose("length > " + index, ["no", "yes"]) === "yes") {
      array.min = index + 1
      return true
    }
    array.max = index
    return false
  }
  element(array: ArrayShape, index: number): Shape | undefined {
    if (array.items.has(index)) return array.items.get(index)
    if (array.rest) throw new Unsupported("Array element read after a symbolic join requires refinement.")
    if (!this.present(array, index)) return undefined
    const shape = this.shape("[" + index + "]")
    array.items.set(index, shape)
    return shape
  }
  // Array.prototype.toString delegates to join. The least failure language
  // is object-with-own-toString | array-containing-a-failure. A join can
  // observe that bit for the uninspected tail, regardless of its depth.
  restThrows(array: ArrayShape): boolean {
    if (array.rest) return array.rest === "throws"
    let index = 0
    while (array.items.has(index)) index++
    if (index >= array.max) return false
    array.rest = this.choose("unread array elements", ["safe", "throws"])
    if (array.rest === "throws") {
      array.min = Math.max(index + 1, array.min)
      array.witness = index
      return true
    }
    return false
  }
}

export type { ArrayShape, RecordShape, Shape }

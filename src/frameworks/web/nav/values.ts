import type { FunctionLikeDeclaration, Node } from "../../../lang/ts"
import { Boundary } from "./model"

export type Primitive = string | number | boolean | bigint | null | undefined
export type Value = Primitive | Value[] | RecordValue | Closure | Native | BrowserPromise | ProjectedInput | ParsedURL | URLPart | VirtualElement
export type Evaluation<T = Value> = AsyncGenerator<Wait, T, Value>

export class RecordValue {
  readonly fields = new Map<string, Value>()
  constructor(readonly type = "Object") {}
}

export class ProjectedInput {
  constructor(
    readonly id: string,
    readonly inputName: string
  ) {}
}

export class QueryString extends ProjectedInput {
  constructor(
    id: string,
    readonly parameter: (key: string) => Value
  ) {
    super(id, "initial document query")
  }
}

export interface UrlOriginSymbol {
  readonly id: number
  readonly input: ProjectedInput
  readonly base: string | undefined
}

export class ParsedURL {
  constructor(
    public url: URL | undefined,
    public symbol: UrlOriginSymbol | undefined = undefined
  ) {}
}

export class URLPart {
  constructor(
    readonly target: ParsedURL,
    readonly field: "origin" | "protocol" | "href"
  ) {}
}

export class VirtualElement {
  constructor(
    readonly tag: string,
    readonly props: ReadonlyMap<string, Value>,
    readonly children: readonly Value[],
    readonly node: Node
  ) {}
}

const uninitialized = Symbol("uninitialized")
interface Cell {
  value: Value | typeof uninitialized
  readonly constant: boolean
}

export class Scope {
  private readonly bindings = new Map<string, Cell>()
  constructor(
    readonly parent?: Scope,
    readonly isFunction = false
  ) {}

  cell(key: string): Cell | undefined {
    return this.bindings.get(key) ?? this.parent?.cell(key)
  }

  private local(key: string): Cell | undefined {
    return this.bindings.get(key)
  }

  declare(key: string, constant: boolean): void {
    if (this.local(key) === undefined) this.bindings.set(key, { value: uninitialized, constant })
  }

  varScope(): Scope {
    return this.isFunction || this.parent === undefined ? this : this.parent.varScope()
  }

  allocateVar(key: string): void {
    const target = this.varScope()
    if (target.local(key) === undefined) target.bindings.set(key, { value: undefined, constant: false })
  }

  has(key: string): boolean {
    return this.cell(key) !== undefined
  }

  initialize(key: string, value: Value): void {
    const cell = this.local(key)
    if (cell === undefined) this.bindings.set(key, { value, constant: false })
    else cell.value = value
  }

  get(key: string): Value {
    const cell = this.cell(key)
    if (cell === undefined || cell.value === uninitialized) throw new JavaScriptThrow(undefined, "ReferenceError")
    return cell.value
  }

  set(key: string, value: Value): void {
    const cell = this.cell(key)
    if (cell === undefined || cell.value === uninitialized) throw new JavaScriptThrow(undefined, "ReferenceError")
    if (cell.constant) throw new JavaScriptThrow(undefined, "TypeError")
    cell.value = value
  }
}

export class Closure {
  constructor(
    readonly node: FunctionLikeDeclaration,
    readonly scope: Scope,
    readonly lexicalThis: Value
  ) {}
}

export class Native {
  constructor(
    readonly name: string,
    readonly call: (args: readonly Value[], site: Node, receiver: Value) => Value | Promise<Value>
  ) {}
}

export interface BrowserContext {
  readonly event?: RecordValue
  readonly form?: number
  readonly attempt?: number
  readonly popstate?: number
  readonly effect?: string
  readonly commit?: number
}

export class BrowserPromise {
  state: "pending" | "fulfilled" | "rejected" = "pending"
  value: Value
  readonly waiters: (() => void)[] = []
}

export interface Wait {
  readonly promise: BrowserPromise
  readonly node: Node
}

export class JavaScriptThrow {
  constructor(
    readonly value: Value,
    readonly name = "Error"
  ) {}
}

export type Flow = { readonly kind: "normal" | "break" | "continue" } | { readonly kind: "return"; readonly value: Value }
export const normal: Flow = { kind: "normal" }

export const isPrimitive = (value: Value): value is Primitive => value === null || typeof value !== "object"
export const asPrimitive = (value: Value, node: Node): Primitive => {
  if (!isPrimitive(value)) throw new Boundary("An object coercion requires an unmodeled conversion.", node)
  return value
}

export const truth = (value: Value): boolean => {
  if (value instanceof URLPart) throw new Boundary("A URL projection is used as an unmodeled truth value.")
  if (value instanceof ProjectedInput) throw new Boundary("A string input is used as a truth value outside the modeled equality fragment.")
  return Boolean(value)
}

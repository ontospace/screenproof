import type { FunctionLikeDeclaration, Node, SourceFile } from "../../../lang/ts"
import { Opaque } from "./model"

export type Primitive = number | bigint | string | boolean | null | undefined
export type AgentKind = "window" | "dedicated-worker" | "shared-worker"

export interface Scalar {
  readonly kind: "scalar"
  readonly raw: Primitive
  readonly reads: readonly number[]
  readonly weak: boolean
}

export const scalar = (raw: Primitive, reads: readonly number[] = [], weak = false): Scalar => ({ kind: "scalar", raw, reads, weak })
export const undef = scalar(undefined)
export const isScalar = (value: Value): value is Scalar => "kind" in value && value.kind === "scalar"

export class RecordValue {
  readonly properties = new Map<string, Value>()

  constructor(
    readonly type = "object",
    readonly nativeIdentity?: number
  ) {}

  setProperty(key: string, value: Value): void {
    this.properties.set(key, value)
  }
}

export class ListValue extends RecordValue {
  constructor(readonly elements: Value[]) {
    super("array")
  }
}

export class Unknown {
  constructor(readonly reason: string) {}
}

export interface ModuleInstance {
  readonly source: SourceFile
  readonly scope: Scope
  status: "pending" | "initializing" | "done"
}

export interface Realm {
  readonly id: number
  readonly agent: number
  readonly cluster: number
  readonly type: AgentKind
  readonly path: string
  readonly session: number
  readonly modules: Map<string, ModuleInstance>
  readonly global: RecordValue
  initialized: boolean
}

interface Binding {
  value?: Value
  readonly readonly: boolean
}

export class Scope {
  readonly bindings = new Map<string, Binding>()

  constructor(readonly parent?: Scope) {}

  get(key: string): Binding | undefined {
    return this.bindings.get(key) ?? this.parent?.get(key)
  }

  declare(key: string, readonly: boolean, initial?: Value): void {
    if (this.bindings.has(key)) return
    this.bindings.set(key, { readonly, value: initial })
  }

  initialize(key: string, value: Value): void {
    const binding = this.bindings.get(key)
    if (binding === undefined) this.bindings.set(key, { readonly: false, value })
    else binding.value = value
  }

  assign(key: string, value: Value, node: Node): void {
    const binding = this.get(key)
    if (binding === undefined) throw new Opaque(node, "An assignment targets an unresolved external binding.")
    if (binding.value === undefined) throw new ScriptThrow(undefined, "ReferenceError", "Binding is not initialized")
    if (binding.readonly) throw new ScriptThrow(undefined, "TypeError", "Assignment to constant variable")
    binding.value = value
  }
}

export class Closure {
  constructor(
    readonly node: FunctionLikeDeclaration,
    readonly scope: Scope,
    readonly realm: Realm,
    readonly lexicalThis: Value,
    readonly asynchronous: boolean
  ) {}
}

export class Builtin {
  constructor(
    readonly name: string,
    readonly receiver?: Value
  ) {}
}

export class Future {
  completion?: Completion
  /** Direct promise dependency while this promise is being adopted or suspended. */
  dependencies: Future[] = []
  readonly reactions: ((completion: Completion) => void)[] = []
}

export type Value = Scalar | RecordValue | Closure | Builtin | Future | Unknown
export type Completion = { readonly ok: true; readonly value: Value } | { readonly ok: false; readonly error: ScriptThrow }

export class ScriptThrow {
  readonly value: Value

  constructor(
    value?: Value,
    readonly name = "Error",
    message = ""
  ) {
    if (value !== undefined) this.value = value
    else {
      const error = new RecordValue("error")
      error.properties.set("name", scalar(name))
      error.properties.set("message", scalar(message))
      this.value = error
    }
  }
}

export class Return {
  constructor(readonly value: Value) {}
}

export class LoopControl {
  constructor(readonly kind: "break" | "continue") {}
}

export type Effect = { readonly kind: "pause" } | { readonly kind: "wait" | "block"; readonly future: Future }
export type Run<T = Value> = AsyncGenerator<Effect, T, Value>

export const runAction = async function* <T>(pending: T | Promise<T> | Run<T>): Run<T> {
  const result = await pending
  if (typeof result === "object" && result !== null && "next" in result && typeof result.next === "function") return yield* result as Run<T>
  return result as T
}

export const primitive = (value: Value, node: Node): Scalar => {
  if (isScalar(value)) return value
  throw new Opaque(node, value instanceof Unknown ? value.reason : "The operation requires unsupported object coercion.")
}

export const raw = (value: Value, node: Node): Primitive => primitive(value, node).raw

export const known = (value: Value, node: Node): Value => {
  if (value instanceof Unknown) throw new Opaque(node, value.reason)
  return value
}

export const truth = (value: Value, node: Node): boolean => {
  const test = known(value, node)
  if (!isScalar(test)) return true
  if (test.weak) throw new Opaque(node, "A branch depends on an unresolved weak-memory read.")
  return Boolean(test.raw)
}

export const readsOf = (value: Value): readonly number[] => {
  if (isScalar(value)) return value.reads
  if (value instanceof RecordValue) return origins.get(value) ?? []
  return []
}

const origins = new WeakMap<RecordValue, readonly number[]>()
export const withReads = (value: Value, sources: readonly number[]): Value => {
  if (sources.length === 0) return value
  const all = [...new Set([...sources, ...readsOf(value)])]
  if (isScalar(value)) return scalar(value.raw, all, value.weak)
  if (value instanceof RecordValue) origins.set(value, all)
  return value
}

export const prop = (value: Value | undefined, key: string): Value => (value instanceof RecordValue ? (value.properties.get(key) ?? undef) : undef)

export const string = (value: Value, node: Node): string => {
  const atom = primitive(value, node)
  if (atom.weak) throw new Opaque(node, "A resource name or message depends on an unresolved weak-memory read.")
  return String(atom.raw)
}

export const finiteInteger = (value: Value, node: Node): number => {
  const number = Number(raw(value, node))
  if (!Number.isSafeInteger(number)) throw new Opaque(node, "The host operation requires a bounded integer argument.")
  return number
}

export const identityEquals = (a: Value, b: Value, node: Node): Scalar => {
  const left = known(a, node)
  const right = known(b, node)
  const equal = isScalar(left) && isScalar(right) ? left.raw === right.raw : left === right
  return scalar(equal, [...readsOf(left), ...readsOf(right)], (isScalar(left) && left.weak) || (isScalar(right) && right.weak))
}

export const propertyIndex = (key: string): number | undefined => {
  if (key === "-0") return -0
  const value = Number(key)
  return String(value) === key ? value : undefined
}

import type { Expression, FunctionLikeDeclaration, Identifier, Node, Statement } from "../../../lang/ts"
import type { Resume, Suspension } from "./model-check"
import { ModelLimit, modelFuel } from "./model-check"
import type { SourceModel } from "./source"

export class UnknownValue {
  constructor(readonly reason: string) {}
}
export class ObjectValue {
  readonly properties: Map<string, Value>

  constructor(
    readonly type: string,
    properties: Readonly<Record<string, Value>> = {}
  ) {
    this.properties = new Map(Object.entries(properties))
  }
}
export class ApiValue {
  constructor(
    readonly name: string,
    readonly receiver?: Value,
    readonly knownTruth?: boolean
  ) {}
}
export class FunctionValue {
  constructor(
    readonly fn: FunctionLikeDeclaration,
    readonly scope: Scope,
    readonly thisValue?: Value
  ) {}
}
export class PromiseValue {
  constructor(
    readonly wait: Suspension,
    readonly provenance?: Value,
    readonly chain?: { readonly parent: PromiseValue; readonly node: Node; readonly fulfilled?: Value; readonly rejected?: Value; readonly finalizer?: Value }
  ) {}
}
export class JsThrow {
  constructor(readonly value: Value) {}
}
export class JsReturn {
  constructor(readonly value: Value) {}
}

export type Value = string | number | boolean | bigint | null | undefined | ObjectValue | Value[] | ApiValue | FunctionValue | UnknownValue | PromiseValue
export type Eval<T = Value> = AsyncGenerator<Suspension, T, Resume>

export const evaluateResult = async function* <T>(value: T | Eval<T>): Eval<T> {
  if (value !== null && typeof value === "object" && "next" in value && typeof value.next === "function") return yield* value as Eval<T>
  return value as T
}

export class Scope {
  readonly values = new Map<string, Value>()

  constructor(readonly parent?: Scope) {}

  owner(key: string): Scope | undefined {
    if (this.values.has(key)) return this
    return this.parent?.owner(key)
  }
}

export interface RuntimeHooks {
  readonly binding?: (node: Identifier, key: string, ctx: RuntimeContext) => Value | typeof UNMODELED
  readonly ambient?: (name: string, node: Identifier, ctx: RuntimeContext) => Value | typeof UNMODELED
  readonly construct?: (api: ApiValue, args: readonly Value[], node: Node, ctx: RuntimeContext) => Value | typeof UNMODELED
  readonly call?: (api: ApiValue, args: readonly Value[], node: Node, ctx: RuntimeContext) => Value | typeof UNMODELED | Eval<Value | typeof UNMODELED>
  readonly read?: (recv: Value, property: string, node: Node, ctx: RuntimeContext) => Value | typeof UNMODELED
  readonly write?: (recv: Value, property: string, value: Value, node: Node, ctx: RuntimeContext) => void
  readonly await?: (value: Value, node: Node, ctx: RuntimeContext) => void
}

export const UNMODELED = Symbol("unmodeled operation")
export const EXPLICIT_UNDEFINED = Symbol("explicit undefined value")

export interface RuntimeHeap {
  readonly root: Scope
  readonly roots: Map<Node, Scope>
  readonly initializing: Set<string>
  readonly fuel: () => void
}

export const runtimeHeap = (): RuntimeHeap => ({ root: new Scope(), roots: new Map(), initializing: new Set(), fuel: modelFuel() })

export const truth = function (value: Value): boolean {
  if (value instanceof UnknownValue) throw new ModelLimit(value.reason)
  if (value instanceof ApiValue) {
    if (value.knownTruth !== undefined) return value.knownTruth
    throw new ModelLimit(`Unknown truth value of ${value.name}.`)
  }
  return Boolean(value)
}

export const concretePrimitive = function (value: Value, expression: Expression): string | number | boolean | bigint | null | undefined {
  if (value === null || value === undefined || typeof value !== "object") return value
  throw new ModelLimit(`Cannot lower primitive coercion at line ${expression.getSourceFile().getLineAndCharacterOfPosition(expression.getStart()).line + 1}.`)
}

export const requireString = function (value: Value, why: string): string {
  if (typeof value !== "string") throw new ModelLimit(why)
  return value
}

export const objectProperty = function (value: Value, key: string): Value {
  return value instanceof ObjectValue ? value.properties.get(key) : undefined
}

export const resolveTask = function (label: string, value: Value, error?: Value): PromiseValue {
  return new PromiseValue(
    {
      label,
      kind: "task",
      resume: () =>
        error === undefined
          ? [{ label, value }]
          : [
              { label, value },
              { label: `${label} rejects`, value: error, throws: true },
            ],
    },
    value
  )
}

export const componentScope = (model: SourceModel, fn: Node): Node | undefined => {
  const { ts } = model
  let parent = fn.parent
  while (parent && !ts.isFunctionLike(parent) && !ts.isSourceFile(parent)) parent = parent.parent
  return parent
}

export interface RuntimeContext {
  readonly model: SourceModel
  readonly heap: RuntimeHeap
  readonly hooks: RuntimeHooks
  readonly actor: number
  readonly execute: (stmt: Statement, scope: Scope, thisValue?: Value) => Eval<void>
  readonly evaluate: (expr: Expression, scope: Scope, thisValue?: Value) => Eval
  readonly invoke: (fn: Value, args: readonly Value[], node: Node) => Eval
  readonly read: (recv: Value, key: string, node: Node) => Value
  readonly write: (recv: Value, key: string, value: Value, node: Node) => void
  readonly wait: (value: Value, node: Node) => Eval
  readonly lookup: (node: Identifier, scope: Scope) => Eval
  readonly ambientScope: (node: Node) => Scope
}

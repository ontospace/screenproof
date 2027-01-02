import type { Expression, FunctionLikeDeclaration, Identifier, Node, Statement } from "../../../lang/ts"
import type { Actor, Resume, Suspension } from "./model-check"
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
  readonly detach?: (value: PromiseValue, node: Node, ctx: RuntimeContext) => void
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

export interface DetachedQueue {
  readonly entries: Array<{ readonly value: PromiseValue; readonly node: Node }>
  readonly active: boolean[]
  readonly done: boolean[]
  spawned: number
  bodyDone: boolean
  abortReported: boolean
  readonly busy: () => boolean
  readonly enqueue: (value: PromiseValue, node: Node) => void
  readonly mount: (
    index: number,
    name: string,
    runFn: () => Eval,
    ctx: RuntimeContext,
    node: Node,
    opts: { readonly enabled: () => boolean; readonly isAborted: () => boolean; readonly onDone: () => void; readonly onAbort: (node: Node, unhandled: boolean) => void }
  ) => { readonly main: Actor; readonly detached: Actor[] }
}

export const createDetachedQueue = (slots = 4, maxChains = 16): DetachedQueue => {
  const entries: Array<{ readonly value: PromiseValue; readonly node: Node }> = []
  const active = Array<boolean>(slots).fill(false)
  const done = Array<boolean>(slots).fill(false)
  const busy = () => entries.length > 0 || active.some(Boolean)
  const nextSlot = () => active.findIndex((isActive, i) => !isActive && !done[i])
  const queue: DetachedQueue = {
    entries,
    active,
    done,
    spawned: 0,
    bodyDone: false,
    abortReported: false,
    busy,
    enqueue(value, node) {
      if (++queue.spawned > maxChains) throw new ModelLimit(`Detached Promise chain exceeded the ${maxChains}-chain limit.`)
      entries.push({ value, node })
    },
    mount(index, name, runFn, ctx, node, opts) {
      const finish = () => {
        if (!queue.bodyDone || busy()) return
        opts.onDone()
        if (opts.isAborted() && !queue.abortReported) {
          queue.abortReported = true
          opts.onAbort(node, false)
        }
      }
      const reject = (site: Node) => {
        if (!opts.isAborted()) return
        queue.abortReported = true
        opts.onAbort(site, true)
      }
      const main: Actor = {
        name,
        initiallyEnabled: opts.enabled,
        async *run() {
          try {
            const result = yield* runFn()
            queue.bodyDone = true
            if (result instanceof PromiseValue) yield* ctx.wait(result, node)
          } catch (error) {
            if (!(error instanceof JsThrow)) throw error
            reject(node)
          } finally {
            queue.bodyDone = true
            finish()
          }
        },
      }
      const detached = Array.from({ length: slots }, (_, slot) => ({
        name: `Request #${index + 1} detached microtask #${slot + 1}`,
        initiallyEnabled: () => queue.bodyDone && entries.length > 0 && nextSlot() === slot,
        async *run() {
          active[slot] = true
          try {
            while (entries.length > 0) {
              const entry = entries.shift()!
              try {
                yield* ctx.wait(entry.value, entry.node)
              } catch (error) {
                if (!(error instanceof JsThrow)) throw error
                reject(entry.node)
              }
              if (entries.length > 0 && nextSlot() !== -1) break
            }
          } finally {
            active[slot] = false
            done[slot] = true
            finish()
          }
        },
      }))
      return { main, detached }
    },
  }
  return queue
}

import type { FunctionLikeDeclaration, Node } from "../../../lang/ts"
import type { CssSite } from "../../../extract/css/syntax"
import { DomNode, Unsupported, type DomSite } from "./model"

export type Primitive = string | number | bigint | boolean | null | undefined
export type Value = Primitive | DomNode | Value[] | RecordValue | Closure | Native | Collection | DomEvent | PendingPromise | UnknownValue

export class UnknownValue {
  constructor(readonly reason: string) {}
}

export class RecordValue {
  constructor(readonly fields = new Map<string, Value>()) {}
}

export class Scope {
  readonly slots = new Map<string, Value>()
  constructor(
    readonly parent?: Scope,
    readonly receiver?: Value
  ) {}
  owner(key: string): Scope | undefined {
    return this.slots.has(key) ? this : this.parent?.owner(key)
  }
  thisValue(): Value {
    return this.receiver ?? this.parent?.thisValue()
  }
}

export class Closure {
  constructor(
    readonly node: FunctionLikeDeclaration,
    readonly scope: Scope
  ) {}
}

export class Native {
  constructor(
    readonly op: string,
    readonly owner?: Value,
    readonly invoke?: (args: readonly Value[], site: CssSite) => Value | Promise<Value>
  ) {}
}

export class Collection {
  constructor(
    readonly owner: DomNode,
    readonly values: () => readonly DomNode[],
    readonly live: boolean,
    readonly filter: string = "children"
  ) {}
}

export class DomEvent {
  receiver: DomNode | undefined
  target: DomNode
  path: readonly DomNode[] = []
  stopped = false
  immediate = false
  defaultPrevented = false
  phase: 0 | 1 | 2 | 3 = 0
  constructor(
    readonly type: string,
    public origin: DomNode,
    readonly bubbles: boolean,
    readonly composed: boolean,
    readonly cancelable: boolean,
    readonly fields: ReadonlyMap<string, Value> = new Map()
  ) {
    this.target = origin
  }
}

export class PendingPromise {
  status: "pending" | "fulfilled" | "rejected" = "pending"
  value: Value
  readonly handlers: ((promise: PendingPromise) => Promise<unknown>)[] = []
  readonly eventTypes = new Set<string>()
  readonly dependencies = new Set<PendingPromise>()
  locked = false
  constructor(readonly site: CssSite) {}
}

export class JsError {
  constructor(readonly value: Value) {}
}

export type Flow = { readonly kind: "normal" | "break" | "continue" } | { readonly kind: "return"; readonly value: Value }
export const normal: Flow = { kind: "normal" }

export const isPrimitive = (value: Value): value is Primitive => value === null || typeof value !== "object"
export const truth = (value: Value, site: CssSite): boolean => {
  if (value instanceof UnknownValue) throw new Unsupported(site, value.reason)
  return Boolean(value)
}
export const expectPrimitive = (value: Value, site: CssSite): Primitive => {
  if (value instanceof UnknownValue) throw new Unsupported(site, value.reason)
  if (!isPrimitive(value)) throw new Unsupported(site, "Object-to-primitive coercion may call application code.")
  return value
}
export const expectNode = (value: Value, site: CssSite): DomNode => {
  if (!(value instanceof DomNode)) {
    if (value == null) throw new JsError("TypeError: expected a DOM node.")
    throw new Unsupported(site, "Cannot resolve this DOM node identity.")
  }
  return value
}
export const expectString = (value: Value, site: CssSite): string => String(expectPrimitive(value, site))

export interface Reference {
  readonly get: () => Value
  readonly set: (value: Value) => void
}

export interface Context {
  invoke(fn: Value, args: readonly Value[], site: CssSite, receiver?: DomNode): Promise<Value>
  site(node: Node): DomSite
}

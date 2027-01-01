import type { Expression, FunctionLikeDeclaration, JsxOpeningLikeElement, Node, Symbol } from "../../lang/ts"
import { FOCUS_BODY } from "../../check/focus/lifecycle"
import type { DataflowProgram } from "../../verify/ts-dataflow"

export type Scalar = string | number | boolean | null | undefined
export type Values = ReadonlyMap<string, Value>
export type Value = Scalar | readonly Value[] | Unknown | PackageValue | Closure | Ref | RefBundle | Host | ElementValue | RecordValue | NativeFunction | FocusEvent
export interface Unknown {
  readonly kind: "unknown"
  readonly reason: string
  readonly textOnly?: boolean
}
export interface PackageValue {
  readonly kind: "package"
  readonly from: string
  readonly names: readonly string[]
}
export interface Closure {
  readonly kind: "closure"
  readonly fn: FunctionLikeDeclaration
  readonly env: Environment
  readonly forwardRef?: boolean
}
export interface Ref {
  readonly kind: "ref"
  readonly id: string
}
export interface RefBundle {
  readonly kind: "refs"
  readonly values: readonly Value[]
}
export interface Host {
  readonly kind: "host"
  readonly id: string
}
export interface ElementValue {
  readonly kind: "element"
  readonly tag: string | Value
  readonly attrs: Values
  readonly children: readonly Value[]
  readonly at: JsxOpeningLikeElement
}
export interface RecordValue {
  readonly kind: "record"
  readonly fields: Values
}
export interface NativeFunction {
  readonly kind: "call"
  readonly signature?: string
  readonly requiresReceiver?: boolean
  readonly captures?: readonly Value[]
  readonly invoke: (args: readonly Value[], at: Node, runtime: Runtime) => Promise<Value>
}
export interface FocusEvent {
  readonly kind: "event"
  readonly key?: string
  readonly shiftKey?: boolean
  readonly target: Host
  currentTarget: Host
  readonly relatedTarget?: Host
  prevented: boolean
  stopped: boolean
  immediate: boolean
}
export type Stored = Scalar | Host

export interface SourceLocation {
  readonly file: string
  readonly line: number
  readonly column: number
  readonly id: string
}
export const siteOf = (node: Node): SourceLocation => {
  const file = node.getSourceFile()
  const start = node.getStart(file)
  const pos = file.getLineAndCharacterOfPosition(start)
  return { file: file.fileName.slice(1), line: pos.line + 1, column: pos.character + 1, id: `${file.fileName}:${start}` }
}

export class FocusUnsupported extends Error {
  constructor(node: Node | undefined, reason: string) {
    const site = node && siteOf(node)
    super(site ? `${site.file}:${site.line} ${reason}` : reason)
  }
}
export class FocusLimit extends Error {}
export class NeedInput extends Error {
  constructor(
    readonly id: string,
    readonly domain: readonly Scalar[]
  ) {
    super(id)
  }
}

export const unknown = (reason: string, textOnly = false): Unknown => ({ kind: "unknown", reason, textOnly })
export const host = (id: string): Host => ({ kind: "host", id })
export const frozenRecords = new WeakSet<object>()
export const record = (entries: Values): RecordValue => ({ kind: "record", fields: entries })
export const native = (invoke: NativeFunction["invoke"], signature?: string, captures?: readonly Value[]): NativeFunction => ({ kind: "call", invoke, signature, captures })
export const is = <K extends Exclude<Value, Scalar | readonly Value[]>["kind"]>(value: Value, kind: K): value is Extract<Value, { kind: K }> =>
  value !== null && typeof value === "object" && "kind" in value && value.kind === kind
export const isArray = (value: Value): value is readonly Value[] => Array.isArray(value)
export const checked = (value: Value, at: Node): Value => {
  if (is(value, "unknown")) throw new FocusUnsupported(at, value.reason)
  return value
}
export const truth = (value: Value, at: Node): boolean => Boolean(checked(value, at))
export const scalar = (value: Value, at: Node): Scalar => {
  checked(value, at)
  if (value === null || typeof value !== "object") return value as Scalar
  throw new FocusUnsupported(at, "Focus behavior depends on coercion of a nonprimitive value.")
}
export const stored = (value: Value, at: Node): Stored => (is(value, "host") ? value : scalar(value, at))
export const equal = (lhs: Value, rhs: Value, at: Node): boolean => {
  checked(lhs, at)
  checked(rhs, at)
  if (is(lhs, "host") && is(rhs, "host")) return lhs.id === rhs.id
  if (is(lhs, "ref") && is(rhs, "ref")) return lhs.id === rhs.id
  return lhs === rhs
}

export class Environment {
  readonly values = new Map<Symbol, Value>()
  readonly visiting = new Set<Symbol>()
  constructor(
    readonly parent?: Environment,
    readonly instance = "module",
    readonly frame: object = {}
  ) {}
  owner(symbol: Symbol): Environment | undefined {
    if (this.values.has(symbol)) return this
    return this.parent?.owner(symbol)
  }
  block(): Environment {
    return new Environment(this, this.instance, this.frame)
  }
}

export interface HostNode {
  readonly id: string
  readonly tag: string
  readonly at: Node
  readonly label: string
  readonly attrs: Values
  readonly parent?: string
  readonly eventParent?: string
  readonly overlay?: string
  readonly family: "dom" | "native"
  readonly role?: "trigger" | "close" | "dialog-root"
  readonly compound?: string
  readonly rolePart?: string
  readonly disabled: boolean
  readonly hidden: boolean
  readonly invisible: boolean
  readonly inert: boolean
  readonly tabIndex: number | undefined
  readonly focusable: boolean
  readonly activatable: boolean
  readonly form?: string
}

export interface Overlay {
  readonly id: string
  readonly site: SourceLocation
  readonly root: string
  readonly parent?: string
  readonly driver: "aria" | "html" | "radix" | "alert" | "headless" | "native"
  readonly attrs: Values
  readonly mode: "modal" | "nonmodal" | "native"
  readonly active: boolean
  readonly trigger?: string
  readonly onChange?: Value
  readonly compound?: string
}

export interface Effect {
  readonly id: string
  readonly callback: Value
  readonly deps: readonly Value[] | undefined
  readonly phase: "layout" | "passive"
  readonly at: Node
}
export interface Listener {
  readonly target: string
  readonly event: string
  readonly callback: Value
  readonly capture: boolean
}
export interface CompoundState {
  readonly active: boolean
  readonly binding?: string
  readonly onChange?: Value
}
export interface View {
  readonly hookOrder: Map<string, string[]>
  readonly instances: Set<string>
  readonly compounds: Map<string, CompoundState>
  readonly hosts: Map<string, HostNode>
  readonly overlays: Map<string, Overlay>
  readonly bindings: Map<string, string>
  readonly refCallbacks: Map<string, { readonly value: Value; readonly at: Node }>
  readonly effects: Map<string, Effect>
  readonly portals: (() => Promise<unknown>)[]
  readonly finalize: (() => void)[]
  readonly opaque: { readonly at: Node; readonly reason: string; readonly overlay?: string }[]
}
export interface DialogState {
  readonly mode: "modal" | "nonmodal"
  readonly opener: string
}
export interface Store {
  focus: string
  readonly hooks: Map<string, Scalar>
  readonly refs: Map<string, Stored>
  readonly dialogs: Map<string, DialogState>
  readonly closedDialogs: Set<string>
  readonly checked: Map<string, boolean>
  readonly openers: Map<string, string>
  readonly activation: string[]
}
export const emptyView = (): View => ({
  hookOrder: new Map(),
  instances: new Set(),
  compounds: new Map(),
  hosts: new Map(),
  overlays: new Map(),
  bindings: new Map(),
  refCallbacks: new Map(),
  effects: new Map(),
  portals: [],
  finalize: [],
  opaque: [],
})
export const emptyStore = (): Store => ({
  focus: FOCUS_BODY,
  hooks: new Map(),
  refs: new Map(),
  dialogs: new Map(),
  closedDialogs: new Set(),
  checked: new Map(),
  openers: new Map(),
  activation: [],
})
export const cloneStore = (state: Store): Store => ({
  focus: state.focus,
  hooks: new Map(state.hooks),
  refs: new Map(state.refs),
  dialogs: new Map(state.dialogs),
  closedDialogs: new Set(state.closedDialogs),
  checked: new Map(state.checked),
  openers: new Map(state.openers),
  activation: [...state.activation],
})

export interface Runtime {
  readonly state: Store
  readonly program: DataflowProgram
  readonly phase: "module" | "render" | "event" | "commit"
  readonly view: View
  readonly budget: { tick: () => void }
  readonly globals: Map<Symbol, Value>
  readonly initializing: Set<Symbol>
  readonly evaluate: (expr: Expression, env: Environment) => Promise<Value>
  readonly call: (value: Value, args: readonly Value[], at: Node, instance?: string, method?: boolean) => Promise<Value>
  readonly member: (receiver: Value, key: string, at: Node) => Promise<Value>
  readonly moduleBinding: (node: Node, env: Environment) => Promise<Value>
  readonly queueState: (id: string, update: Value, at: Node) => Promise<unknown>
  readonly queueMicrotask: (callback: Value, at: Node) => Promise<unknown>
  readonly focus: (id: string) => Promise<unknown>
  readonly blur: (id: string, at: Node) => Promise<unknown>
  readonly open: (id: string, mode: DialogState["mode"], at: Node) => Promise<unknown>
  readonly close: (id: string, request: boolean, at: Node) => Promise<unknown>
  readonly listen: (listener: Listener, add: boolean, at: Node) => Promise<unknown>
}

export const eventFor = (target: string, key?: string, shiftKey?: boolean): FocusEvent => ({
  kind: "event",
  target: host(target),
  currentTarget: host(target),
  key,
  shiftKey,
  prevented: false,
  stopped: false,
  immediate: false,
})

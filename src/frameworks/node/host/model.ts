import type { FunctionLikeDeclaration, Node, SourceFile } from "../../../lang/ts"

export const TICK = "node/nexttick-io-starvation"
export const EMITTER = "node/eventemitter-unhandled-error"
export const ALS = "node/als-context-loss"
export const STREAM = "node/stream-backpressure-pipe"
export const FILE = "node/fs-toctou-shell-exec"
export type Rule = typeof TICK | typeof EMITTER | typeof ALS | typeof STREAM | typeof FILE
export type Phase = "NextTick" | "Microtask" | "Timers" | "Poll" | "Check"

export interface Site {
  readonly file: string
  readonly line: number
  readonly column: number
  readonly offset: number
}

export interface TraceStep {
  readonly event: string
  readonly at: Site
  readonly data: Readonly<Record<string, unknown>>
}

export interface Observation {
  readonly rule: Rule
  readonly site: Site
  readonly subject: string
  readonly property: string
  readonly message: string
  readonly proposition: string
  readonly facts: Readonly<Record<string, unknown>>
  readonly trace: readonly TraceStep[]
  readonly sufficient?: boolean
}

export interface Issue {
  readonly rule: Rule
  readonly site: Site
  readonly reason: string
}

export type Primitive = undefined | null | boolean | number | string | bigint
export interface TextPart {
  readonly text: string
  readonly argument: boolean
}
export interface Text {
  readonly kind: "text"
  readonly parts: readonly TextPart[]
  readonly open: boolean
}
export interface Ref {
  readonly kind: "ref"
  readonly id: number
}

export interface Native {
  readonly kind: "native"
  readonly module: string
  readonly name: string
}
export interface FunctionValue {
  readonly kind: "closure"
  readonly id: number
  readonly node: FunctionLikeDeclaration
  readonly env: Environment
  readonly captured: Stores
}
export interface Bound {
  readonly kind: "bound"
  readonly id: number
  readonly target: Callable
  readonly receiver: Value
  readonly args: readonly Value[]
  readonly context?: Stores
  readonly dynamicReceiver?: true
}
export interface Internal {
  readonly kind: "internal"
  readonly id: number
  readonly name: string
  readonly captures: readonly Value[]
  readonly run: (args: readonly Value[], node: Node) => Code<Value> | Value | Promise<Value>
}
export interface QueuedCallback {
  readonly kind: "queued"
  readonly id: number
  readonly target: Callable
  readonly context: Stores
}
export type Callable = Native | FunctionValue | Bound | Internal | QueuedCallback
export type Value = Primitive | Text | Ref | Callable

export const textOf = (value: Value): string | undefined => (typeof value === "string" ? value : isText(value) ? value.parts.map((part) => part.text).join("") : undefined)

export const isText = (value: Value): value is Text => value !== null && typeof value === "object" && value.kind === "text"
export const isRef = (value: Value): value is Ref => value !== null && typeof value === "object" && value.kind === "ref"
export const callable = (value: Value): value is Callable => value !== null && typeof value === "object" && value.kind !== "ref" && value.kind !== "text"
export const unbox = (value: Value): Value => (isText(value) ? textOf(value) : value)
export const queueTarget = (fn: Callable): Callable => (fn.kind === "queued" ? queueTarget(fn.target) : fn)
export const same = (left: Value, right: Value): boolean => (callable(left) && callable(right) ? queueTarget(left) === queueTarget(right) : unbox(left) === unbox(right))

export const Uninitialized = Symbol("uninitialized")
export interface Cell {
  value: Value | typeof Uninitialized
}

export class Environment {
  readonly values = new Map<string, Cell>()
  readonly readOnly = new Set<string>()
  constructor(
    readonly parent?: Environment,
    readonly receiver: Value = undefined,
    readonly strict: boolean = parent?.strict ?? false,
    readonly receiverExact: boolean = parent?.receiverExact ?? true
  ) {}
  find(key: string): Cell | undefined {
    return this.values.get(key) ?? this.parent?.find(key)
  }
  canAssign(key: string): boolean {
    return this.values.has(key) ? !this.readOnly.has(key) : (this.parent?.canAssign(key) ?? false)
  }
}

export interface Suspension {
  readonly promise: Ref
  readonly node: Node
}

export type Code<T> = AsyncGenerator<Suspension, T, Value>
export const isCode = (result: Value | Code<Value>): result is Code<Value> => result !== null && typeof result === "object" && "next" in result
export type Stores = ReadonlyMap<number, Value>

export class RuntimeThrow {
  constructor(readonly value: Value) {}
}

export class Opaque extends Error {}
export class Choice {
  constructor(
    readonly label: string,
    readonly count: number
  ) {}
}
export type Flow = { readonly kind: "normal" | "break" | "continue" } | { readonly kind: "return"; readonly value: Value }
export const normal: Flow = { kind: "normal" }

export interface Listener {
  readonly event: string
  readonly callback: Callable
  readonly once: boolean
  readonly ticket: number
  readonly source: Node
  readonly intended: Stores
}

export type ListenerOp =
  | {
      readonly kind: "Attach"
      readonly event: number
      readonly emitter: number
      readonly callback: number
      readonly once: boolean
      readonly prepend: boolean
      readonly site: number
      readonly ticket: number
    }
  | { readonly kind: "Detach"; readonly emitter: number; readonly event: number; readonly callback: number }
  | { readonly kind: "Clear"; readonly emitter: number; readonly event: number }
  | { readonly kind: "Consume"; readonly ticket: number }

export interface PromiseState {
  status: "pending" | "resolved" | "rejected"
  result: Value
  observed: boolean
  adopting: boolean
  readonly reactions: ((state: PromiseState) => void)[]
}

export interface EmitterState {
  readonly listeners: Listener[]
  readonly transport: "EventEmitter" | "Socket" | "Readable" | "Writable" | "Duplex" | "PassThrough" | "Transform" | "ReadStream" | "WriteStream"
  ended: boolean
  destroyed: boolean
  captureRejections: boolean
  readonly pipeLinks: PipeLink[]
  readonly incoming: PipeLink[]
}

export interface EmitterFailure {
  readonly target: Ref
  readonly origin: Node
  readonly thrown: Value
  readonly operations: readonly ListenerOp[]
  readonly errorEvent: number
}

export interface PipeLink {
  readonly source: Ref
  readonly destination: Ref
  readonly node: Node
  readonly pipeline: boolean
  readonly autoEnd: boolean
  active: boolean
  waiting: boolean
}

export type PipeOp =
  | { readonly kind: "PipeFailure"; readonly endpoint: number; readonly error: number }
  | { readonly kind: "DestinationDestroyed"; readonly destination: number; readonly error: number }
  | { readonly kind: "PipelineCompleted"; readonly destination: number; readonly error: number }

export interface PipeFault {
  readonly link: PipeLink
  readonly endpoint: number
  readonly other: number
  readonly offset: number
}

export type FlowOp = { readonly kind: "Enqueue" | "Complete"; readonly bytes: number } | { readonly kind: "WriteResult" | "Drain" | "Close" }

export interface StreamState {
  readonly highWaterMark: number
  readonly objectMode: boolean
  readonly decodeStrings: boolean
  readonly readHighWaterMark: number
  readonly readObjectMode: boolean
  readonly write: Value
  readonly writev: Value
  readonly read: Value
  readonly operations: FlowOp[]
  readonly waiting: { readonly chunk: Value; readonly size: number; readonly encoding: Value; readonly node: Node; readonly callback: Value }[]
  readonly file?: string
  readonly readQueue: Value[]
  readonly sourceItems?: readonly Value[]
  readIndex: number
  readRequested: boolean
  readDone: boolean
  endEmitted: boolean
  readLength: number
  afterRead?: Callable
  ready: boolean
  buffered: number
  pressured: boolean
  writing: boolean
  flushing: boolean
  ending: boolean
  flowing: boolean
  flowBlocked: boolean
}

export interface HeapObject {
  readonly tag: "object" | "array" | "error" | "namespace" | "storage" | "resource" | "emitter" | "promise" | "timer" | "buffer" | "filehandle"
  readonly fields: Map<string, Value>
  readonly bindings?: ReadonlyMap<string, Cell>
  readonly items?: Value[]
  readonly module?: string
  readonly emitter?: EmitterState
  readonly stream?: StreamState
  readonly promise?: PromiseState
  readonly capture?: Stores
  readonly byteLength?: number
  readonly fault?: number
}

export interface Task {
  readonly id: number
  readonly phase: Phase
  readonly callback: Callable
  readonly args: readonly Value[]
  readonly site: Node
  readonly stores: Stores
  readonly intended: Stores
  readonly request: number
  readonly delay: number
}

export interface Turn {
  readonly phase: Phase
  readonly before: number
  readonly after: number
  readonly pendingTicks: number
  readonly waiting: readonly number[]
  readonly running: number
}

export const location = (site: Site): string => `${site.file}:${site.line}:${site.column}`
export const keyOf = (node: Node): string => `${node.getSourceFile().fileName}:${node.getStart()}`

export const point = (source: SourceFile, offset: number): Site => {
  const { line, character } = source.getLineAndCharacterOfPosition(offset)
  return { file: source.fileName.replace(/^\//, ""), line: line + 1, column: character + 1, offset }
}

export const seq = (items: readonly (string | number)[]): string => "[" + items.join(",") + "]"
export const constructor = (name: string, ...args: readonly (string | number | boolean)[]): string => name + "(" + args.join(",") + ")"

import { flatMapAsync, reduceAsync } from "../../lang/ts/async"
import type * as TypeScript from "../../lang/ts"
import { lineOf, type TsNode } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import type { ReactEffectKind, ReactFinding, ReactVerifyOptions } from "./types"

export type Primitive = null | undefined | string | number | boolean | bigint
export type Fn = TypeScript.FunctionLikeDeclaration
export interface Frame {
  readonly id: number
  readonly fn?: Fn
  readonly site?: TsNode
  readonly depth?: number
  readonly lexical?: ReadonlySet<string>
  readonly outer?: Frame
}

export type Binary = "and" | "or" | "+" | "-" | "*" | "/" | "%" | "**" | "<" | "<=" | ">" | ">=" | "===" | "!==" | "==" | "!=" | "same" | "|" | "&" | "^"
export type Unary = "!" | "-" | "+" | "typeof" | "truth" | "nullish" | "trunc" | "ceil" | "floor" | "abs" | "finite" | "integer" | "safe" | "string"
export type Operator = Binary | Unary
export type Phase = "module" | "render" | "memo" | "setup" | "cleanup" | "callback" | "after-unmount" | "snapshot" | "updater"
export type Rule =
  | "react/hook-order"
  | "react/lost-updates"
  | "react/effect-termination"
  | "react/async-unmount-race"
  | "react/strict-mode-idempotency"
  | "react/ref-purity"
  | "react/sync-external-store-stability"
  | "react/unstable-list-key"
  | "react/provider-key-composition"

export interface FnValue {
  readonly kind: "function"
  readonly id: string
  readonly node: Fn
  readonly outer: Frame
}

export interface Atom {
  readonly kind: "atom"
  readonly id: string
  readonly label: string
  readonly type: "boolean" | "number" | "string" | "unknown" | "object" | "function"
  readonly domain?: readonly Primitive[]
  readonly nullable?: { readonly present: Atom["type"]; readonly absent: readonly (null | undefined)[] }
  readonly producer?: TsNode
  readonly intrinsic?: "uuid-v4" | "clock" | "random" | "external-promise" | "response-status" | "filtered-status"
  readonly origin: "input" | "reactive" | "element" | "index" | "global" | "opaque" | "snapshot"
  readonly root?: string
}

export interface Calc {
  readonly kind: "calc"
  readonly op: Operator
  readonly args: readonly Value[]
}

export interface Element {
  readonly kind: "jsx"
  readonly id: string
  readonly node: TsNode
  readonly tag: string
  readonly type?: Value
  readonly props: ReadonlyMap<string, Value>
  readonly children: readonly Value[]
}

export type Value =
  | { readonly kind: "literal"; readonly value: Primitive; readonly refSample?: true; readonly slot?: { readonly array: string; readonly cell: number } }
  | Atom
  | Calc
  | FnValue
  | Element
  | { readonly kind: "state-read"; readonly slot: string; readonly current: Value; readonly path?: readonly string[] }
  | { readonly kind: "context-read"; readonly context: string; readonly current: Value }
  | {
      readonly kind: "heap"
      readonly id: string
      readonly type: "object" | "array" | "ref" | "context" | "controller"
      readonly intrinsic?:
        | "HostElement"
        | "Response"
        | "Error"
        | "Set"
        | "Map"
        | "WeakMap"
        | "WeakSet"
        | "Date"
        | "RegExp"
        | "Binary"
        | "CompilerCache"
        | "SyntheticEvent"
        | "NativeDragEvent"
        | "NativeDataTransfer"
    }
  | { readonly kind: "api"; readonly name: string; readonly receiver?: Value; readonly owner?: string }
  | { readonly kind: "setter"; readonly slot: string }
  | { readonly kind: "resource"; readonly id: string }
  | {
      readonly kind: "promise"
      readonly id: string
      readonly result: Value
      readonly response?: ResponseKey
      readonly resource?: string
      readonly rejected?: boolean
      readonly pending?: true
    }
  | { readonly kind: "list"; readonly id: string; readonly site: string; readonly trials: readonly ListTrial[]; readonly materialized?: readonly Value[] }
  | { readonly kind: "component"; readonly id: string; readonly name: string; readonly fn: FnValue; readonly comparator?: Value; readonly wrapper?: TsNode }

export interface ListTrial {
  readonly length?: Value
  readonly item: Value
  readonly index: Value
  readonly output: Value
  readonly choices: readonly Choice[]
}
export interface Choice {
  readonly test: Value
  readonly positive: boolean
}

export interface ReadEvent {
  readonly site: string
  readonly value: Value
  readonly control?: boolean
}
export const observe = (state: RunState, node: TsNode, role: string, values: readonly Value[]): void => {
  const base = loc(node) + ":" + role
  for (const [index, value] of values.entries()) state.observed.push({ site: base + ":" + index, value, ...(role === "control" ? { control: true } : {}) })
}
export interface HookEvent {
  readonly node: TsNode
  readonly slot: string
  readonly name: string
  readonly helper?: string
}
export interface SetterEvent {
  readonly caller?: TsNode
  readonly node: TsNode
  readonly slot: string
  readonly value: Value
  readonly phase: Phase
  readonly owner?: string
}
export interface MemoEntry {
  readonly value: Value
  readonly deps: readonly Value[]
  readonly captured?: readonly ReadEvent[]
}
export interface HookEffect {
  readonly reused?: MemoEntry
  readonly atMemo?: Pick<RunState, "env" | "heap">

  readonly node: TsNode
  readonly slot: string
  readonly callback: Value
  readonly deps: readonly Value[] | undefined
  readonly frame: Frame
  readonly role: "effect" | "memo" | "callback"
  readonly timing?: "insertion" | "layout" | "passive"
}
export interface Resource {
  readonly id: string
  readonly node: TsNode
  readonly api: string
  readonly family: "timer" | "listener" | "subscription" | "fetch"
  readonly receiver: Value
  readonly args: readonly Value[]
  /** DOM snapshots capture when the listener is registered, even if options later mutate. */
  readonly capture?: Value
  readonly controller?: string
  readonly active: boolean
  readonly owner?: string
}
export interface ResponseKey {
  readonly provider: string
  readonly key: string
}
export interface Deferred {
  readonly node: TsNode
  readonly description: string
  readonly resource?: string
  readonly causal: boolean
  /** An unsettled input whose continuation can be delayed independently of the render. */
  readonly external?: string
  readonly network?: string
  readonly response?: ResponseKey
  readonly waitsFor?: string
  readonly owner?: string
  readonly transitionOrigin?: TsNode
  readonly run: (state: RunState) => Promise<readonly Outcome<Value>[]>
}
export interface Settlement {
  readonly kind: "fulfilled" | "rejected"
  readonly value: Value
}
export interface RefWrite {
  readonly node: TsNode
  readonly id: string
  readonly before: Value
  readonly after: Value
  readonly path: string
}
export interface ContextRead {
  readonly node: TsNode
  readonly context: Value
}
export interface StoreProbe {
  readonly node: TsNode
  readonly read: Value
  readonly server: boolean
}
export interface RefSlot {
  readonly node: TsNode
  readonly ref: Value
}
/** Execution events recorded only for callers that request the source trace. */
export type RuntimeEvent = { readonly node: TsNode; readonly phase: Phase; readonly transitionOrigin?: TsNode; readonly transitionScope?: TsNode } & (
  | { readonly kind: "call"; readonly target: Value; readonly args: readonly Value[]; readonly frame: Frame; readonly suspension?: RunState }
  | { readonly kind: "read"; readonly address: string; readonly value: Value; readonly presence?: true }
  | { readonly kind: "write"; readonly address: string; readonly value: Value; readonly before: Value }
  | { readonly kind: "map-entry"; readonly operation: "lookup" | "assign"; readonly receiver: string; readonly key: Value; readonly value: Value; readonly before: Value }
  | { readonly kind: "resume" }
  | { readonly kind: "notification"; readonly listener: Value; readonly env: ReadonlyMap<string, Value>; readonly heap: ReadonlyMap<string, Value> }
  | {
      readonly kind: "action-result"
      readonly value: Value
      readonly delivery: "ActionHook" | "TransitionHook" | "StandaloneTransition"
      readonly owner?: string
      readonly threw: boolean
    }
)

/** Optional host semantics layered over the shared JavaScript evaluator. */
export interface RuntimeAdapter {
  /** A property-specific quotient of the completed outer render, before path truncation. */
  readonly projectReturns?: (before: RunState, paths: readonly Outcome<Value>[]) => readonly Outcome<Value>[]
  readonly globalValue?: (rt: Runtime, s: RunState, name: string, node: TsNode) => Value | undefined
  readonly importValue?: (module: string, name: string) => Value | undefined
  readonly call?: (rt: Runtime, s: RunState, frame: Frame, node: TsNode, target: Value, args: readonly Value[]) => Promise<readonly Outcome<Value>[] | undefined>
  readonly construct?: (rt: Runtime, s: RunState, node: TsNode, target: Value, args: readonly Value[]) => readonly Outcome<Value>[] | undefined
  readonly member?: (rt: Runtime, s: RunState, target: Value, key: string, node: TsNode) => Value | undefined
  readonly iterate?: (s: RunState, target: Value, node: TsNode) => readonly Value[] | undefined
}
export class ReactExplorationLimit extends Error {}
export interface ModelState {
  work?: { remaining: number; signal: AbortSignal | undefined }
  nextId: number
  fuel: number
  phase: Phase
  inputRevision?: number
  view?: Value
  priorRender?: { readonly hooks: readonly HookEvent[]; readonly effects: readonly HookEffect[]; readonly view?: Value }
  effectOwner?: string | undefined
  retiredEffects: Map<string, string>
  env: Map<string, Value>
  initializedModules: Set<string>
  heap: Map<string, Value>
  writtenHostTargets?: ReadonlySet<string>
  choices: Map<string, Choice>
  pathLimitReached?: boolean
  gaps: Map<string, { readonly node: TsNode; readonly reason: string; readonly rule?: Rule; readonly opaqueCall?: true }>
  hooks: HookEvent[]
  updates: SetterEvent[]
  effects: HookEffect[]
  deferred: Deferred[]
  resources: Map<string, Resource>
  settled: Map<string, Settlement>
  /** Fresh promise objects allocated by async calls and derived chains. */
  localPromises?: ReadonlySet<string>
  effectsUsed: Set<ReactEffectKind>
  refReads: Set<string>
  refWrites: RefWrite[]
  refs: RefSlot[]
  contexts: ContextRead[]
  contextValues?: ReadonlyMap<string, Value>
  contextControls: Set<string>
  contextFaults: Set<string>
  stores: StoreProbe[]
  observed: ReadEvent[]
  stateReducers: Map<string, Value>
  stateSlots: Map<string, Value>
  stateLabels: Map<string, string>
  refSlots: Map<string, Value>
  memoSlots: Map<string, MemoEntry>
  compilerCacheIndex: number
  resumeRender: boolean
  trace: string[]
  dispatchTrace?: readonly string[]
  events?: RuntimeEvent[]
  transitionOrigin?: TsNode | undefined
  transitionScope?: TsNode | undefined
}
export type RunState = ModelState

export interface Component {
  readonly name: string
  readonly fn: Fn
  readonly node: TsNode
}

export interface Runtime {
  /** Shared across all candidate environments for a component. */
  readonly work?: RunState["work"]
  readonly captureDependencies?: true
  readonly program: DataflowProgram
  readonly options: ReactVerifyOptions
  readonly onRenderLimit?: (state: RunState, update: SetterEvent) => void
  readonly component: Component
  readonly global: Frame
  readonly scopeIds: WeakMap<TsNode, Fn | null>
  readonly adapter?: RuntimeAdapter
  readonly instanceKey?: string
}

export type Outcome<T> =
  | { readonly kind: "done"; readonly state: RunState; readonly value: T }
  | { readonly kind: "throw"; readonly state: RunState; readonly value: Value }
  | {
      readonly kind: "await"
      readonly state: RunState
      readonly node: TsNode
      readonly promise: Value
      readonly resume: (state: RunState, rejected: boolean, resolved?: Value) => Promise<readonly Outcome<T>[]>
    }

export const createState = (): RunState => ({
  nextId: 1,
  fuel: 2500,
  phase: "module",
  retiredEffects: new Map(),
  env: new Map(),
  initializedModules: new Set(),
  heap: new Map(),
  choices: new Map(),
  gaps: new Map(),
  hooks: [],
  updates: [],
  effects: [],
  deferred: [],
  resources: new Map(),
  settled: new Map(),
  effectsUsed: new Set(),
  refReads: new Set(),
  refWrites: [],
  refs: [],
  contexts: [],
  contextControls: new Set(),
  contextFaults: new Set(),
  stores: [],
  observed: [],
  stateReducers: new Map(),
  stateSlots: new Map(),
  stateLabels: new Map(),
  refSlots: new Map(),
  memoSlots: new Map(),
  compilerCacheIndex: 0,
  resumeRender: false,
  trace: [],
})
// The existing step bound is path local. Account for the *sum* of
// materialized branches too. A cap never authorizes a proof on a prefix.
export const fork = (s: RunState): RunState => {
  if (s.work) {
    if (s.work.signal?.aborted) throw new ReactExplorationLimit("React verification was cancelled.")
    s.work.remaining -=
      48 + s.env.size + s.heap.size + s.gaps.size + s.choices.size + s.initializedModules.size + s.hooks.length + s.effects.length + s.trace.length + (s.events?.length ?? 0)
    if (s.work.remaining < 0) throw new ReactExplorationLimit("React exploration exceeded maxStateCells across symbolic paths.")
  }
  return {
    ...s,
    env: new Map(s.env),
    retiredEffects: new Map(s.retiredEffects),
    initializedModules: new Set(s.initializedModules),
    heap: new Map(s.heap),
    choices: new Map(s.choices),
    gaps: new Map(s.gaps),
    hooks: [...s.hooks],
    updates: [...s.updates],
    effects: [...s.effects],
    deferred: [...s.deferred],
    resources: new Map(s.resources),
    settled: new Map(s.settled),
    effectsUsed: new Set(s.effectsUsed),
    refReads: new Set(s.refReads),
    refWrites: [...s.refWrites],
    refs: [...s.refs],
    contexts: [...s.contexts],
    contextControls: new Set(s.contextControls),
    contextFaults: new Set(s.contextFaults),
    stores: [...s.stores],
    observed: [...s.observed],
    stateReducers: new Map(s.stateReducers),
    stateSlots: new Map(s.stateSlots),
    stateLabels: new Map(s.stateLabels),
    refSlots: new Map(s.refSlots),
    memoSlots: new Map(s.memoSlots),
    trace: [...s.trace],
    ...(s.events === undefined ? {} : { events: [...s.events] }),
  }
}

export const loc = (n: TsNode): string => `${n.getSourceFile().fileName}:${n.pos}:${n.end}`
export const line = (n: TsNode): number => lineOf(n.getSourceFile(), n)
export const fresh = (s: RunState, hint = "v"): string => `${hint}#${s.nextId++}`
export const literal = (value: Primitive): Value => ({ kind: "literal", value })
export const UNDEFINED = literal(undefined)
export const atom = (id: string, label: string, origin: Atom["origin"], type: Atom["type"] = "unknown", root?: string): Atom => ({
  kind: "atom",
  id,
  label,
  origin,
  type,
  ...(root !== undefined ? { root } : {}),
})
export const api = (name: string, receiver?: Value): Value => ({ kind: "api", name, ...(receiver !== undefined ? { receiver } : {}) })
export const opaque = (s: RunState, n: TsNode, label = n.getText()): Value => atom(fresh(s, loc(n)), label, "opaque")
export const gap = (s: RunState, node: TsNode, reason: string, rule?: Rule, opaqueCall?: true): void => {
  s.gaps.set(`${loc(node)}:${rule ?? "all"}:${reason}`, { node, reason, ...(rule !== undefined ? { rule } : {}), ...(opaqueCall ? { opaqueCall } : {}) })
}
export const done = <T>(state: RunState, value: T): readonly Outcome<T>[] => [{ kind: "done", state, value }]

export const chain = async <T, U>(
  xs: readonly Outcome<T>[],
  fn: (s: RunState, value: T) => readonly Outcome<U>[] | Promise<readonly Outcome<U>[]>
): Promise<readonly Outcome<U>[]> =>
  await flatMapAsync(xs, async (x): Promise<readonly Outcome<U>[]> => {
    if (x.kind === "done") return await fn(x.state, x.value)
    if (x.kind === "throw") return [x]
    return [{ ...x, resume: async (s, rejected, resolved) => await chain(await x.resume(s, rejected, resolved), fn) }]
  })

export const sequence = async <T, U>(
  s: RunState,
  values: readonly T[],
  step: (state: RunState, value: T, index: number) => readonly Outcome<U>[] | Promise<readonly Outcome<U>[]>
): Promise<readonly Outcome<readonly U[]>[]> =>
  await reduceAsync<T, readonly Outcome<readonly U[]>[]>(
    values,
    async (next, v, i) => await chain(next, async (state, acc) => await chain(await step(state, v, i), async (out, item) => done(out, [...acc, item]))),
    done(s, [])
  )

export const describeValue = (v: Value): string => {
  switch (v.kind) {
    case "literal":
      return typeof v.value === "string" ? JSON.stringify(v.value) : Object.is(v.value, -0) ? "-0" : String(v.value)
    case "atom":
      return v.label
    case "calc":
      return `${v.op}(${v.args.map(describeValue).join(", ")})`
    case "state-read":
    case "context-read":
      return describeValue(v.current)
    case "api":
      return v.name
    case "setter":
      return v.slot
    case "list":
      return "mapped list"
    case "component":
      return v.name
    default:
      return v.id
  }
}

export const finding = (
  rt: Runtime,
  node: TsNode,
  code: ReactFinding["code"],
  severity: ReactFinding["severity"],
  message: string,
  level: ReactFinding["level"] = "static-ir-proved",
  counterexample?: string
): ReactFinding => ({
  code,
  severity,
  component: rt.component.name,
  fileName: node.getSourceFile().fileName,
  line: line(node),
  column: node.getSourceFile().getLineAndCharacterOfPosition(node.getStart()).character + 1,
  level,
  message,
  ...(counterexample !== undefined ? { counterexample } : {}),
})

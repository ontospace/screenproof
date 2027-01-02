import type { FunctionLikeDeclaration, Node } from "../../../lang/ts"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import {
  ALS,
  Choice,
  Environment,
  Opaque,
  callable,
  constructor,
  isRef,
  isText,
  keyOf,
  point,
  queueTarget,
  seq,
  type Callable,
  type Code,
  type EmitterFailure,
  type FunctionValue,
  type HeapObject,
  type Internal,
  type ListenerOp,
  type Native,
  type Observation,
  type Phase,
  type PipeFault,
  type PipeOp,
  type Ref,
  type Rule,
  type Site,
  type Stores,
  type Task,
  type TraceStep,
  type Value,
} from "./model"

export interface ExecutionLimits {
  readonly steps: number
  readonly turns: number
  readonly deadline: number
  readonly signal?: AbortSignal
}

export const describe = (value: Value): unknown => {
  if (isText(value)) return value.parts.map((part) => part.text).join("")
  if (isRef(value)) return { object: value.id }
  if (callable(value)) {
    const target = queueTarget(value)
    return target.kind === "native" ? [target.module, target.name] : { callable: target.id }
  }
  if (typeof value === "bigint" || (typeof value === "number" && !Number.isFinite(value))) return String(value)
  return value === undefined ? { undefined: true } : Object.is(value, -0) ? { number: "-0" } : value
}

export class Runtime {
  readonly modules = new Map<string, Environment>()
  readonly initialized = new Set<string>()
  readonly heap = new Map<number, HeapObject>()
  readonly tasks: Task[] = []
  readonly observations: Observation[] = []
  readonly notes = new Set<string>()
  readonly ruleNotes = new Map<Rule, Set<string>>()
  readonly trace: TraceStep[] = []
  readonly choices: { readonly label: string; readonly alternative: number }[] = []
  readonly listenerOps: ListenerOp[] = []
  readonly emitterFailures: EmitterFailure[] = []
  readonly listenerSites = new Map<number, Node>()
  readonly consumedListeners = new Set<number>()
  readonly pipeOps: PipeOp[] = []
  readonly pipeFaults: PipeFault[] = []
  readonly resources = new Map<string, Value>()
  readonly handledErrors = new Set<number>()
  readonly escapedErrors = new Set<number>()
  readonly inspectedErrors = new Set<number>()
  readonly cancelledTasks = new Set<number>()
  readonly symbols = new Map<string, number>()
  readonly identities = new Map<Value, number>()
  readonly nativeFunctions = new Map<string, Native>()
  stores: Stores = new Map()
  intended: Stores = new Map()
  request = 0
  thisPhase: Phase | "Call" = "Call"
  patchLevel = 0
  now = 0
  steps = 0
  #id = 1

  constructor(
    readonly program: DataflowProgram,
    readonly tape: readonly number[],
    readonly limits: ExecutionLimits,
    readonly enabled: ReadonlySet<Rule>,
    readonly selected?: ReadonlySet<string>
  ) {}
  get ts(): DataflowProgram["ts"] {
    return this.program.ts
  }
  id(): number {
    return this.#id++
  }
  step(node: Node): void {
    this.steps++
    if (this.steps > this.limits.steps || this.limits.signal?.aborted || Date.now() > this.limits.deadline)
      this.unsupported(node, this.limits.signal?.aborted ? "Node host verification was cancelled." : "The Node host execution budget was exhausted.")
  }
  choose(label: string, count: number): number {
    if (count <= 1) return 0
    const index = this.choices.length
    if (index >= this.tape.length) throw new Choice(label, count)
    const alternative = this.tape[index]!
    if (alternative >= count) throw new Error("Node host schedule no longer matches its replay.")
    this.choices.push({ label, alternative })
    return alternative
  }
  site(node: Node): Site {
    return point(node.getSourceFile(), node.getStart())
  }
  sourceId(node: Node): number {
    return this.symbol("site:" + keyOf(node))
  }
  symbol(name: string): number {
    const old = this.symbols.get(name)
    if (old !== undefined) return old
    const id = this.id()
    this.symbols.set(name, id)
    return id
  }
  identity(value: Value): number {
    if (value === undefined) return 0
    if (isRef(value)) return value.id
    if (callable(value)) {
      const target = queueTarget(value)
      if (target.kind !== "native") return target.id
      value = target
    }
    const semantic = isText(value) ? value.parts.map((part) => part.text).join("") : value
    const old = this.identities.get(semantic)
    if (old !== undefined) return old
    const id = this.id()
    this.identities.set(semantic, id)
    return id
  }
  alloc(tag: HeapObject["tag"], details: Omit<HeapObject, "tag" | "fields"> = {}): Ref {
    const id = this.id()
    this.heap.set(id, { tag, fields: new Map(), ...details })
    return { kind: "ref", id }
  }
  object(ref: Ref): HeapObject {
    return this.heap.get(ref.id)!
  }
  closure(node: FunctionLikeDeclaration, env: Environment): FunctionValue {
    return { kind: "closure", id: this.id(), node, env, captured: this.stores }
  }
  native(module: string, name: string): Native {
    const key = module + ":" + name
    const old = this.nativeFunctions.get(key)
    if (old !== undefined) return old
    const value: Native = { kind: "native", module, name }
    this.nativeFunctions.set(key, value)
    return value
  }
  internal(name: string, captures: readonly Value[], run: Internal["run"]): Internal {
    return { kind: "internal", id: this.id(), name, captures, run }
  }
  bool(value: Value): boolean {
    if (isRef(value) && this.object(value).tag === "error") this.inspectedErrors.add(value.id)
    if (isText(value)) {
      if (value.open) this.notes.add("A branch tests an open string domain. Evidence uses the recorded concrete string inputs.")
      return value.parts.some((part) => part.text.length > 0)
    }
    return Boolean(value)
  }
  error(message: string, code?: string, fault?: number): Ref {
    const result = this.alloc("error", fault === undefined ? {} : { fault })
    const fields = this.object(result).fields
    fields.set("message", message)
    fields.set("name", "Error")
    if (code !== undefined) fields.set("code", code)
    return result
  }
  record(node: Node, event: string, data: TraceStep["data"] = {}): void {
    this.trace.push({ event, at: this.site(node), data })
  }
  issue(node: Node, reason: string): void {
    const { file, line, column } = this.site(node)
    this.notes.add(`${file}:${line}:${column} ${reason}`)
  }
  issueRule(rule: Rule, node: Node, reason: string): void {
    const reasons = this.ruleNotes.get(rule) ?? new Set()
    const { file, line, column } = this.site(node)
    reasons.add(`${file}:${line}:${column} ${reason}`)
    this.ruleNotes.set(rule, reasons)
  }
  unsupported(node: Node, reason: string): never {
    const { file, line, column } = this.site(node)
    throw new Opaque(`${file}:${line}:${column} ${reason}`)
  }
  async sourceBinding(node: Node): Promise<string> {
    // Keep import aliases as local cells, even when TypeScript resolves their
    // terminal declaration to a symbol shared with another module.
    const symbol = await this.program.checker.getSymbolAtLocation(node)
    const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0]
    return declaration === undefined ? ((await this.program.symbolId(node)) ?? "global:" + node.getText()) : `${keyOf(declaration)}:${symbol?.name ?? node.getText()}`
  }
  capture(callableValue: Callable): Stores {
    if (callableValue.kind === "queued") return callableValue.context
    if (callableValue.kind === "closure") return new Map([...this.stores, ...callableValue.captured])
    if (callableValue.kind === "bound") return callableValue.context ?? this.capture(callableValue.target)
    return this.intended.size === 0 ? this.stores : this.intended
  }
  queueValue(value: Value, node: Node): Value {
    if (!callable(value) || this.stores.size === 0) return value
    const target = queueTarget(value)
    if (target.kind === "bound" && target.context !== undefined) return target
    this.record(node, "store manual callback", { callback: this.identity(target), context: [...this.stores].map(([id, store]) => [id, describe(store)]) })
    return { kind: "queued", id: this.id(), target, context: this.stores }
  }
  enqueue(phase: Phase, cb: Callable, args: readonly Value[], node: Node, delay = 0, stores: Stores = this.stores, intended: Stores = this.capture(cb), report = true): Task {
    const task: Task = { id: this.id(), phase, callback: cb, args, site: node, stores, intended, request: this.request, delay }
    this.tasks.push(task)
    if (report) this.record(node, "queue", { phase, task: task.id, delay, stores: [...stores].map(([id, value]) => [id, describe(value)]) })
    return task
  }
  observe(rule: Rule, node: Node, subject: string, property: string, message: string, proposition: string, facts: Observation["facts"], sufficient = false): void {
    if (!this.enabled.has(rule)) return
    const site = this.site(node)
    if (this.selected !== undefined && !this.selected.has(site.file)) return
    this.observations.push({ rule, site, subject, property, message, proposition, facts, trace: this.trace.slice(), ...(sufficient ? { sufficient } : {}) })
  }
  readStore(ref: Ref, node: Node): Value {
    const actual = this.stores.has(ref.id) ? this.stores.get(ref.id) : this.object(ref).fields.get("defaultValue")
    const expected = this.intended.get(ref.id)
    if (this.intended.has(ref.id)) {
      const operations = (stores: Stores): string => seq([...stores].map(([id, value]) => constructor("Enter", id, this.identity(value))))
      this.record(node, "getStore", { storage: ref.id, expected: describe(expected), actual: describe(actual) })
      this.observe(
        ALS,
        node,
        "AsyncLocalStorage callback",
        "The callback retains the store captured for its AsyncLocalStorage instance.",
        "The callback reads a different store from the one captured at its request boundary.",
        constructor("ContextPreserved", ref.id, operations(this.intended), operations(new Map([...this.stores, [ref.id, actual]]))),
        { storage: ref.id, captured: describe(expected), actual: describe(actual), phase: this.thisPhase, request: this.request }
      )
    }
    return actual
  }
}

export interface Interpreter {
  readonly runtime: Runtime
  expr(node: import("../../../lang/ts").Expression, env: Environment): Code<Value>
  invoke(fn: Callable, args: readonly Value[], receiver: Value, source: Node): Code<Value>
}

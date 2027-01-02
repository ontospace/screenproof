import { flatMapAsync } from "../../../lang/ts/async"
import { computeDigest } from "../../../receipt"
import type { FunctionLikeDeclaration, Node, SourceFile } from "../../../lang/ts"
import type { SourceBatch } from "../../../standard/define"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../../../verify/ts-dataflow"
import { and, constant, not, type Bool, type Integer, type Num, type Witness } from "./numeric"

export const SORT = "web/sort-comparator-intransitive"
export const NAN = "web/nan-guard-bypass"
export const REGEXP = "web/regexp-stateful-lastindex"
export const TEXT = "web/regexp-redos-utf16-slice"
export const JSON_RULE = "web/json-stringify-loss-crash"
export const LIFECYCLE = "web/cross-engine-date-weakref-using"
export type Rule = typeof SORT | typeof NAN | typeof REGEXP | typeof TEXT | typeof JSON_RULE | typeof LIFECYCLE
export interface Site {
  readonly file: string
  readonly line: number
  readonly column: number
  readonly offset: number
}
export interface Evidence extends Record<string, unknown> {
  readonly model: string
}
export interface PathAtom {
  readonly branchId: number
  readonly side: "then" | "else"
  readonly term: Bool
}
export interface GuardRecord {
  readonly site: Site
  readonly branchId: number
  readonly side: "then" | "else"
  readonly condition: Bool
}
export interface GuardBranchMeta {
  readonly branchId: number
  readonly side: "then" | "else"
  readonly sources: readonly Num[]
}
export interface GuardMeta {
  readonly sources: readonly Num[]
  readonly branches: readonly GuardBranchMeta[]
  readonly pathAtoms: readonly PathAtom[]
  readonly valueTerm: Num
}
interface Observation {
  readonly rule: Rule
  readonly site: Site
  readonly subject: string
  readonly property: string
  readonly violation: string
  readonly evidence: Evidence
  readonly reach: Bool
  readonly approximation?: "sample" | "overapproximation"
  readonly guardMeta?: GuardMeta
}
export interface GroundObservation extends Observation {
  readonly kind: "ground"
  readonly proposition: string
  readonly replay: () => Promise<Readonly<Record<string, unknown>> | undefined>
}
export interface SymbolicObservation extends Observation {
  readonly kind: "symbolic"
  readonly condition: Bool
  readonly replay: (w: Witness) => Promise<Readonly<Record<string, unknown>> | undefined>
}
export interface BoundedObservation extends Observation {
  readonly kind: "bounded"
  readonly status: "holds" | "violated"
  readonly replay: () => Promise<Readonly<Record<string, unknown>> | undefined>
}
export type Result = GroundObservation | SymbolicObservation | BoundedObservation
export interface Issue {
  readonly rule: Rule
  readonly site: Site
  readonly reason: string
}

export interface NumberValue {
  readonly kind: "number"
  readonly term: Num
}
export interface BigValue {
  readonly kind: "integer"
  readonly term: Integer
}
export interface BooleanValue {
  readonly kind: "bool"
  readonly term: Bool
}
export interface InputString {
  readonly kind: "text"
  readonly id: string
  readonly name: string
}
export interface NumberArray {
  readonly kind: "number-array"
  readonly name: string
}
export interface Fn {
  readonly kind: "function"
  readonly node: FunctionLikeDeclaration
  readonly env: Env
  readonly arrow: boolean
}
export interface Ref {
  readonly kind: "ref"
  readonly id: number
  readonly weak?: { readonly pinTurn: number; readonly turn: number; readonly strong: boolean }
}
export interface Intrinsic {
  readonly kind: "intrinsic"
  readonly name: string
  readonly receiver?: Value
}
export interface Unknown {
  readonly kind: "unknown"
  readonly reason: string
}
export interface WeakMissing {
  readonly kind: "weak-missing"
  readonly target: number
  readonly pinTurn: number
  readonly turn: number
}
export interface Exception {
  readonly kind: "exception"
  readonly value: Value
}
type Tagged = NumberValue | BigValue | BooleanValue | InputString | NumberArray | Fn | Ref | Intrinsic | Unknown | WeakMissing | Exception
export type Value = string | bigint | symbol | null | undefined | Tagged
export type ObjectKey = string | symbol
export type ObjectKind = "record" | "array" | "regexp" | "map" | "set" | "weak" | "promise" | "error" | "suppressed"
export interface HeapObject {
  readonly kind: ObjectKind
  readonly properties: ReadonlyMap<ObjectKey, Value>
  readonly elements?: readonly Value[]
  readonly regex?: { readonly source: string; readonly flags: string; readonly lastIndex: Value; readonly uses: number }
  readonly target?: number
  readonly promise?: Value
  readonly pending?: boolean
  readonly settledAt?: number
  readonly resource?: { readonly site: Site; readonly disposed: boolean }
}
export interface Env {
  readonly id: number
  readonly owner: Node
  readonly parent?: Env
  readonly thisValue?: Value
}
export interface Job {
  readonly callback: Value
  readonly args: readonly Value[]
  readonly site: Node
  readonly order: number
  readonly due: number
  readonly microtask: boolean
}
export interface State {
  readonly cells: Map<string, Value>
  readonly heap: Map<number, HeapObject>
  readonly guards: Map<Num, readonly GuardRecord[]>
  readonly pathAtoms: readonly PathAtom[]
  readonly precision: Set<Num>
  readonly pins: Map<number, number>
  readonly collected: Set<number>
  readonly initialized: Set<SourceFile>
  readonly externals: Map<string, InputString | NumberValue | BooleanValue>
  readonly trace: string[]
  readonly samples: Map<string, string>
  readonly jobs: Job[]
  readonly clock: number
  readonly path: Bool
  readonly turn: number
  readonly opaque?: string
  readonly overapproximation?: boolean
  readonly moduleFailed?: boolean
}
export interface Frame {
  readonly env: Env
  readonly depth: number
  readonly anchor: Node
  readonly pure?: boolean
  readonly awaited?: boolean
}
export interface Step<T = Value> {
  readonly state: State
  readonly value: T
}
export type Steps<T = Value> = Step<T>[]
export interface Completion {
  readonly kind: "next" | "return" | "throw" | "break" | "continue"
  readonly value?: Value
}
export interface Resource {
  readonly id?: number
  readonly method?: Value
  readonly receiver?: Value
  readonly asynchronous: boolean
  readonly fallback?: boolean
  readonly site: Site
}
export interface Engine {
  readonly model: Model
  readonly eval: (node: import("../../../lang/ts").Expression, state: State, frame: Frame) => Promise<Steps>
  readonly invoke: (callee: Value, args: readonly Value[], receiver: Value, state: State, frame: Frame, node: Node) => Promise<Steps>
  readonly turn: (state: State, frame: Frame) => State
  readonly awaitValue: (value: Value, state: State, frame: Frame) => Promise<Steps>
}

export const num = (term: number | Num): NumberValue => ({ kind: "number", term: typeof term === "number" ? constant<number>(term) : term })
export const bool = (term: boolean | Bool): BooleanValue => ({ kind: "bool", term: typeof term === "boolean" ? constant<boolean>(term) : term })
export const unknown = (reason: string): Unknown => ({ kind: "unknown", reason })
export const intrinsic = (name: string, receiver?: Value): Intrinsic => ({ kind: "intrinsic", name, ...(receiver === undefined ? {} : { receiver }) })
export const isKind = <K extends Tagged["kind"]>(v: Value, kind: K): v is Extract<Tagged, { kind: K }> => typeof v === "object" && v !== null && v.kind === kind
export const nullish = (v: Value): boolean => v === undefined || v === null || isKind(v, "weak-missing")
export const step = <T>(state: State, value: T): Steps<T> => [{ state, value }]
export const then = async (steps: Steps, next: (value: Value, state: State) => Steps | Promise<Steps>): Promise<Steps> =>
  await flatMapAsync(steps, async ({ value, state }) => (isKind(value, "exception") ? step(state, value) : await next(value, state)))
export const numeric = (v: Value): Num | undefined => (isKind(v, "number") ? v.term : undefined)
export const scalar = (v: Value): string | number | boolean | bigint | symbol | null | undefined => {
  if (isKind(v, "number") || isKind(v, "bool")) return v.term.literal
  return typeof v !== "object" || v === null ? v : undefined
}
export const concrete = (v: Value): boolean => typeof v !== "object" || v === null || ((isKind(v, "number") || isKind(v, "bool")) && v.term.literal !== undefined)
export const primitive = (value: ReturnType<typeof scalar>): Value => (typeof value === "number" ? num(value) : typeof value === "boolean" ? bool(value) : value)
export const noProperties: ReadonlyMap<ObjectKey, Value> = new Map()
export const newState = (): State => ({
  cells: new Map(),
  heap: new Map(),
  guards: new Map(),
  pathAtoms: [],
  precision: new Set(),
  pins: new Map(),
  collected: new Set(),
  initialized: new Set(),
  externals: new Map(),
  trace: [],
  samples: new Map(),
  jobs: [],
  clock: 0,
  path: constant<boolean>(true),
  turn: 0,
})
export const fork = (s: State, path = s.path): State => ({
  ...s,
  path,
  cells: new Map(s.cells),
  heap: new Map(s.heap),
  guards: new Map(s.guards),
  pathAtoms: [...s.pathAtoms],
  precision: new Set(s.precision),
  pins: new Map(s.pins),
  collected: new Set(s.collected),
  initialized: new Set(s.initialized),
  externals: new Map(s.externals),
  trace: [...s.trace],
  samples: new Map(s.samples),
  jobs: [...s.jobs],
})
export const widen = (s: State, reason: string): State => ({ ...s, opaque: s.opaque ?? reason })

export class Model {
  readonly modules = new Map<SourceFile, Env>()
  readonly rows: Result[] = []
  readonly issues: Issue[] = []
  readonly opaqueBranches = new Set<string>()
  readonly enabled: ReadonlySet<Rule>
  readonly selected: ReadonlySet<string> | undefined
  readonly rootFiles: ReadonlyMap<SourceFile, string>
  readonly snapshotDigest: string
  #id = 0
  #steps = 0
  readonly #limit: number

  static async create(ctx: SourceBatch, enabled: ReadonlySet<Rule>): Promise<Model> {
    return new Model(ctx, enabled, await getOrCreateDataflowProgram(ctx.ts, ctx.codeFiles))
  }
  private constructor(
    readonly ctx: SourceBatch,
    enabled: ReadonlySet<Rule>,
    readonly program: DataflowProgram
  ) {
    this.enabled = enabled
    this.selected = ctx.opts.onlyFiles
    this.snapshotDigest = computeDigest(JSON.stringify(ctx.codeFiles.toSorted((a, b) => a.path.localeCompare(b.path))))
    this.#limit = Math.min(100000, Math.max(64, (ctx.opts.maxStates ?? 512) * 40))
    this.rootFiles = new Map(
      ctx.codeFiles.flatMap(({ path }) => {
        const file = this.program.getSourceFile(path)
        return file === undefined ? [] : [[file, path] as const]
      })
    )
    for (const file of this.rootFiles.keys()) this.modules.set(file, { id: this.id(), owner: file })
  }
  get ts() {
    return this.program.ts
  }
  id(): number {
    return ++this.#id
  }
  tick(): void {
    if (this.ctx.opts.signal?.aborted) throw new Error("JavaScript runtime verification was cancelled.")
    if (++this.#steps > this.#limit) throw new Error(`JavaScript lowering reached the ${this.#limit} transition budget.`)
  }
  resetSteps(): void {
    this.#steps = 0
  }
  location(node: Node): Site {
    const sf = node.getSourceFile()
    const offset = node.getStart(sf)
    const { line, character } = sf.getLineAndCharacterOfPosition(offset)
    return { file: this.rootFiles.get(sf) ?? sf.fileName, line: line + 1, column: character + 1, offset }
  }
  alloc(s: State, object: HeapObject): Ref {
    const id = this.id()
    s.heap.set(id, object)
    return { kind: "ref", id }
  }
  noteOpaque(state: State): void {
    if (state.opaque === undefined) return
    for (const atom of state.pathAtoms) this.opaqueBranches.add(`${atom.branchId}:${atom.side}`)
  }
  split(state: State, condition: Bool, at: Node): readonly [State | undefined, State | undefined] {
    if (condition.literal !== undefined) return condition.literal ? [state, undefined] : [undefined, state]
    const branchId = this.id()
    const site = this.location(at)
    const onTrue = fork(state, and(state.path, condition))
    const onFalse = fork(state, and(state.path, not(condition)))
    ;(onTrue.pathAtoms as PathAtom[]).push({ branchId, side: "then", term: condition })
    ;(onFalse.pathAtoms as PathAtom[]).push({ branchId, side: "else", term: not(condition) })
    if (condition.relational) {
      for (const n of condition.dependencies) {
        const prev = state.guards.get(n) ?? []
        onTrue.guards.set(n, [...prev, { site, branchId, side: "then", condition }])
        onFalse.guards.set(n, [...prev, { site, branchId, side: "else", condition }])
      }
    }
    return [onTrue, onFalse]
  }
  emit(state: State, result: Omit<GroundObservation, "reach"> | Omit<SymbolicObservation, "reach"> | Omit<BoundedObservation, "reach">): void {
    if (!this.enabled.has(result.rule) || (this.selected !== undefined && !this.selected.has(result.site.file))) return
    if (state.opaque !== undefined) {
      this.noteOpaque(state)
      this.issue(result.rule, result.site, state.opaque)
      return
    }
    const approximation = state.samples.size > 0 ? "sample" : state.overapproximation ? "overapproximation" : result.approximation
    this.rows.push({
      ...result,
      approximation,
      evidence: { ...result.evidence, sourceDigest: this.snapshotDigest, ...(state.samples.size === 0 ? {} : { stringInputs: Object.fromEntries(state.samples) }) },
      reach: state.path,
    })
  }
  issue(rule: Rule, site: Node | Site, reason: string): void {
    const location = "getSourceFile" in site ? this.location(site) : site
    if (this.enabled.has(rule) && (this.selected === undefined || this.selected.has(location.file))) this.issues.push({ rule, site: location, reason })
  }
  async cell(node: Node, env: Env, declaration?: Node): Promise<string | undefined> {
    const sym = await this.program.symbolOf(node)
    const decl = declaration ?? sym?.valueDeclaration ?? sym?.declarations?.[0]
    const id = await this.program.symbolId(node)
    if (id === undefined || decl === undefined) return undefined
    const owner = this.owner(decl)
    for (let frame: Env | undefined = env; frame !== undefined; frame = frame.parent) {
      if (frame.owner === owner) return `${frame.id}:${id}`
    }
    const module = this.modules.get(decl.getSourceFile())
    return owner === decl.getSourceFile() && module !== undefined ? `${module.id}:${id}` : undefined
  }
  owner(node: Node): Node {
    const { ts } = this
    const varDecl = ts.isVariableDeclaration(node) && ts.isVariableDeclarationList(node.parent) && (node.parent.flags & ts.NodeFlags.BlockScoped) === 0
    for (let p = node.parent; p !== undefined; p = p.parent) {
      if (ts.isFunctionLike(p) || ts.isSourceFile(p)) return p
      if (!varDecl && (ts.isBlock(p) || ts.isCatchClause(p) || ts.isForStatement(p) || ts.isForOfStatement(p) || ts.isForInStatement(p) || ts.isCaseBlock(p))) return p
    }
    return node.getSourceFile()
  }
  env(owner: Node, parent: Env, thisValue?: Value): Env {
    return { id: this.id(), owner, parent, ...(thisValue === undefined ? {} : { thisValue }) }
  }
}

export const globalNames = new Set([
  "JSON",
  "Date",
  "Number",
  "BigInt",
  "Boolean",
  "Array",
  "RegExp",
  "String",
  "Map",
  "Set",
  "WeakRef",
  "Promise",
  "Symbol",
  "Math",
  "Object",
  "Error",
  "SuppressedError",
  "TypeError",
  "RangeError",
  "parseInt",
  "parseFloat",
  "isNaN",
  "isFinite",
  "globalThis",
  "console",
  "setTimeout",
  "clearTimeout",
  "queueMicrotask",
])

export const fromScalar = (value: unknown): Value =>
  value === null ||
  value === undefined ||
  typeof value === "number" ||
  typeof value === "boolean" ||
  typeof value === "string" ||
  typeof value === "bigint" ||
  typeof value === "symbol"
    ? primitive(value)
    : unknown("The result is not a modeled scalar.")

import type { FunctionLikeDeclaration, Node, Type } from "../../lang/ts"
import type { DataflowProgram } from "../ts-dataflow"
import { asConstant, equalTerms, not, type Origin, type Term, type Terms } from "./terms"

export type World = "ssr" | "csr"
export interface Site {
  readonly file: string
  readonly line: number
  readonly key: string
}

export interface Frame {
  readonly id: string
  readonly caller?: Frame
  readonly fn?: FunctionLikeDeclaration
}

export interface RenderIssue {
  readonly site: Site
  readonly reason: string
  readonly conditions?: readonly Term[]
}

export interface RenderState {
  readonly frame: Frame
  readonly slots: ReadonlyMap<string, Value>
  readonly writes: ReadonlyMap<string, ReadonlyMap<string, Value>>
  readonly guards: readonly Term[]
  readonly origins: readonly Origin[]
  readonly issues: readonly RenderIssue[]
  readonly allocation: number
  readonly invocations: number
  readonly arrayIteration?: boolean
  readonly initializingModule?: boolean
}

export interface RenderContext {
  readonly program: DataflowProgram
  readonly terms: Terms
  readonly world: World
  readonly pass: "server" | "client" | "initial" | "update"
  readonly containerLookup?: Node
  readonly purpose: "hydration" | "cost"
  readonly maxArrayLength?: number
  readonly pureHelpers: ReadonlySet<string>
  readonly contextValues: ReadonlyMap<string, Value>
  readonly maxPaths: number
  readonly onPathLimit: (site: Site, reason: string) => void
}

export interface Branch<T> {
  readonly state: RenderState
  readonly value: T
}

export type Value =
  | { readonly tag: "scalar"; readonly term: Term }
  | { readonly tag: "undefined" | "null" | "optional-short" }
  | { readonly tag: "opaque"; readonly issue: RenderIssue }
  | { readonly tag: "assumed-external"; readonly site: Site; readonly label: string }
  | { readonly tag: "error"; readonly site: Site; readonly message: string }
  | { readonly tag: "input"; readonly path: string; readonly type: Type }
  | Collection
  | { readonly tag: "object"; readonly ref: string; readonly fields: ReadonlyMap<string, Value>; readonly input?: { readonly path: string; readonly type: Type } }
  | { readonly tag: "function"; readonly ref: string; readonly declaration: FunctionLikeDeclaration; readonly closure: Frame; readonly boundThis?: Value }
  | { readonly tag: "builtin"; readonly name: string; readonly receiver?: Value }
  | { readonly tag: "date"; readonly ref: string; readonly time: Term }
  | { readonly tag: "formatter"; readonly ref: string; readonly type: "date" | "number"; readonly args: readonly Value[] }
  | { readonly tag: "context"; readonly ref: string; readonly defaultValue: Value }
  | { readonly tag: "provider"; readonly context: Extract<Value, { tag: "context" }> }
  | { readonly tag: "memo"; readonly ref: string; readonly component: Value; readonly compare?: Value }
  | { readonly tag: "element"; readonly node: Node; readonly ref: string; readonly site: Site; readonly target: string | Value; readonly props: ReadonlyMap<string, Value> }

export type Collection =
  | { readonly tag: "array"; readonly ref: string; readonly items: readonly (Value | undefined)[] }
  | {
      readonly tag: "input-array"
      readonly ref: string
      readonly indexPath: string
      readonly length: Term
      readonly offset: Term
      readonly bounded: boolean
      readonly origin: string
      readonly elementType: Type
      readonly selection?: ArraySelection
    }
  | {
      readonly tag: "mapped-array"
      readonly ref: string
      readonly source: Extract<Collection, { tag: "input-array" }>
      readonly alternatives: readonly Branch<Value>[]
      readonly index: Term
      readonly indexUsed: boolean
      readonly flat?: boolean
      readonly site: Site
    }

export interface ArraySelection {
  readonly source: Extract<Collection, { tag: "input-array" }>
  readonly predicate: Value
  readonly at: Node
  readonly indexDependent: boolean
}

export const UNDEFINED: Value = { tag: "undefined" }
export const NULL: Value = { tag: "null" }
export const scalar = (term: Term): Value => ({ tag: "scalar", term })
export const branch = <T>(state: RenderState, value: T): Branch<T> => ({ state, value })
export const valueConstant = (value: Value | undefined) => (value?.tag === "scalar" ? asConstant(value.term) : undefined)
export const isCollection = (value: Value): value is Collection => value.tag === "array" || value.tag === "input-array" || value.tag === "mapped-array"
export const isMissing = (value: Value): boolean => value.tag === "null" || value.tag === "undefined"
export const isError = (value: Value): boolean => value.tag === "error"
export const isOpaque = (value: Value): boolean => value.tag === "opaque" || value.tag === "assumed-external"

export const sourceSite = (node: Node): Site => {
  const file = node.getSourceFile()
  const offset = node.getStart(file)
  return { file: file.fileName.replace(/^\//, ""), line: file.getLineAndCharacterOfPosition(offset).line + 1, key: `${file.fileName}:${offset}` }
}

export const globalFrame = (file: string): Frame => ({ id: `module:${file}` })
export const initialState = (file: string): RenderState => ({
  frame: globalFrame(file),
  slots: new Map(),
  writes: new Map(),
  guards: [],
  origins: [],
  issues: [],
  allocation: 0,
  invocations: 0,
})

export const opaque = (node: Node, reason: string): Value => ({ tag: "opaque", issue: { site: sourceSite(node), reason } })
export const attachIssue = (state: RenderState, site: Site, reason: string, conditions?: readonly Term[]): RenderState => ({
  ...state,
  issues: [...state.issues, { site, reason, conditions }],
})
export const attachOrigin = (state: RenderState, origin: Origin): RenderState => ({ ...state, origins: [...state.origins, origin] })
export const slot = (state: RenderState, key: string, value: Value): RenderState => ({ ...state, slots: new Map(state.slots).set(key, value) })

export const allocate = (ctx: RenderContext, state: RenderState, node: Node): Branch<string> => {
  const allocation = state.allocation + 1
  const scope = state.initializingModule || !state.frame.fn ? "module" : ctx.pass
  return branch({ ...state, allocation }, `${scope}:${state.frame.id}:${sourceSite(node).key}:${allocation}`)
}

export const addGuard = (state: RenderState, condition: Term): RenderState | undefined => {
  const known = asConstant(condition)
  if (known === false) return undefined
  if (known === true) return state
  // A lowered guard and its negation cannot hold on the same trace.
  // Compare terms from this execution, never the source expression.
  const opposite = not(condition)
  for (const guard of state.guards) {
    if (equalTerms(guard, opposite)) return undefined
    if (equalTerms(guard, condition)) return state
  }
  return { ...state, guards: [...state.guards, condition] }
}

export const select = async <T>(
  state: RenderState,
  condition: Term,
  yes: (state: RenderState) => readonly Branch<T>[] | Promise<readonly Branch<T>[]>,
  no: (state: RenderState) => readonly Branch<T>[] | Promise<readonly Branch<T>[]>
): Promise<Branch<T>[]> => {
  const positive = addGuard(state, condition)
  const negative = addGuard(state, not(condition))
  return [...(positive ? await yes(positive) : []), ...(negative ? await no(negative) : [])]
}

export const writeMember = (state: RenderState, ref: string, name: string, value: Value): RenderState => ({
  ...state,
  writes: new Map(state.writes).set(ref, new Map(state.writes.get(ref)).set(name, value)),
})

type PathBudget = Pick<RenderContext, "maxPaths" | "onPathLimit">

export const cap = <T>(ctx: PathBudget, at: Node, branches: Branch<T>[]): Branch<T>[] => {
  if (branches.length <= ctx.maxPaths) return branches
  // Coverage belongs to the entire entry. The last retained branch
  // may itself be pruned by a later guard or another path split.
  ctx.onPathLimit(sourceSite(at), `Render path limit exceeded. The limit is ${ctx.maxPaths} paths.`)
  return branches.slice(0, ctx.maxPaths)
}

// Keep the same ordered prefix as cap(input.flatMap(step)). A branch
// with no successors cannot witness overflow, so stop only after a real
// extra output, and still report the lost coverage on the entry.
export const expandPaths = async <I, O>(
  ctx: PathBudget,
  at: Node,
  input: readonly I[],
  step: (value: I) => readonly Branch<O>[] | Promise<readonly Branch<O>[]>
): Promise<Branch<O>[]> => {
  const out: Branch<O>[] = []
  for (const item of input) {
    for (const next of await step(item)) {
      out.push(next)
      if (out.length > ctx.maxPaths) return cap(ctx, at, out)
    }
  }
  return out
}

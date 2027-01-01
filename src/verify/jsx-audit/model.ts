import type { Expression, FunctionLikeDeclaration, Node, SourceFile, Type } from "../../lang/ts"
import { asConstant, encode, not, TRUE, type Term, type Terms } from "../hydration/terms"
import type { DataflowProgram } from "../ts-dataflow"

export type Value =
  | { readonly kind: "scalar"; readonly term: Term }
  | { readonly kind: "null" | "undefined" | "optional-short" }
  | { readonly kind: "opaque"; readonly reason: string }
  | { readonly kind: "throw"; readonly reason: string }
  | { readonly kind: "input-record"; readonly type: Type; readonly label: string }
  | { readonly kind: "record"; readonly id: number; readonly arrayLength?: number }
  | { readonly kind: "builtin"; readonly name: string; readonly receiver?: Value }
  | { readonly kind: "function"; readonly id: string; readonly fn: FunctionLikeDeclaration; readonly frame: Frame }
  | { readonly kind: "element"; readonly target: Value; readonly props: Props; readonly children: readonly Value[]; readonly node: Node; readonly id: number }

export interface Frame {
  readonly id: number
  readonly file: SourceFile
  readonly fn?: FunctionLikeDeclaration
  readonly closure?: Frame
  readonly depth: number
}

export interface Field {
  readonly value: Value
  readonly node: Node
  readonly accessor?: true
}

/** An open record may have unknown own keys. Explicit later fields override that uncertainty. */
export interface Props {
  readonly fields: ReadonlyMap<string, Field>
  readonly open?: Field
  readonly absent?: ReadonlySet<string>
}

export interface State {
  readonly slots: ReadonlyMap<string, Value>
  readonly heap: ReadonlyMap<number, Props>
  readonly modules: ReadonlyMap<string, "loading" | "loaded">
  readonly conditions: readonly Term[]
  readonly entryTrace: readonly string[]
  readonly frame: Frame
  readonly nextId: number
  readonly uncertain?: string
  readonly effectsUnknown?: string
}

export interface Path<T = Value> {
  readonly state: State
  readonly value: T
}

export interface Gap {
  readonly node: Node
  readonly state?: State
  readonly reason: string
  readonly file: SourceFile
}

export interface DynamicImport {
  readonly node: Expression
  readonly state: State
  readonly source: Value
}

export type Element = Extract<Value, { kind: "element" }>
export interface Observations {
  readonly elements: Map<Node, Path<Element>[]>
  readonly imports: DynamicImport[]
  readonly gaps: Gap[]
}

export interface Model {
  readonly program: DataflowProgram
  readonly terms: Terms
  readonly maxPaths: number
  readonly maxSteps: number
  readonly signal?: AbortSignal
  readonly files: ReadonlySet<string>
  readonly observed: Observations
  readonly candidates: ReadonlyMap<SourceFile, readonly Node[]>
  readonly importSites: ReadonlyMap<SourceFile, readonly Node[]>
  readonly moduleFrames: Map<SourceFile, Frame>
  readonly jsxText: Map<string, string>
  readonly approximateInputs: Map<string, string>
  steps: number
}

export const NIL: Value = { kind: "null" }
export const UNDEFINED: Value = { kind: "undefined" }
export const ARRAY_HOLE: Value = { kind: "undefined" }
export const OPTIONAL_SHORT: Value = { kind: "optional-short" }
export const EMPTY_PROPS: Props = { fields: new Map() }
export const scalar = (term: Term): Value => ({ kind: "scalar", term })
export const opaque = (reason: string): Value => ({ kind: "opaque", reason })
export const thrown = (reason: string): Value => ({ kind: "throw", reason })
export const builtin = (name: string, receiver?: Value): Value => ({ kind: "builtin", name, ...(receiver ? { receiver } : {}) })
export const path = <T>(state: State, value: T): Path<T> => ({ state, value })
export const done = <T>(state: State, value: T): Path<T>[] => [path(state, value)]
export const constant = (value: Value | undefined) => (value?.kind === "scalar" ? asConstant(value.term) : undefined)
export const nullish = (value: Value): boolean => value.kind === "null" || value.kind === "undefined" || value.kind === "optional-short"

export const slot = (state: State, key: string, value: Value): State => ({ ...state, slots: new Map(state.slots).set(key, value) })
export const heap = (state: State, id: number, props: Props): State => ({ ...state, heap: new Map(state.heap).set(id, props) })
export const unknownEffects = (state: State, reason: string): State => ({ ...state, uncertain: state.uncertain ?? reason, effectsUnknown: state.effectsUnknown ?? reason })

export const guard = (state: State, condition: Term): State | undefined => {
  const known = asConstant(condition)
  if (known === false) return undefined
  if (known === true) return state
  const key = encode(condition)
  const opposite = encode(not(condition))
  if (state.conditions.some((predicate) => encode(predicate) === opposite)) return undefined
  return state.conditions.some((predicate) => encode(predicate) === key) ? state : { ...state, conditions: [...state.conditions, condition] }
}

export const select = async <T>(
  state: State,
  test: Term | undefined,
  yes: (state: State) => Path<T>[] | Promise<Path<T>[]>,
  no: (state: State) => Path<T>[] | Promise<Path<T>[]>
): Promise<Path<T>[]> => {
  if (!test) {
    const unknown = { ...state, uncertain: state.uncertain ?? "A control condition depends on an unresolved runtime value." }
    return [...(await yes(unknown)), ...(await no(unknown))]
  }
  const positive = guard(state, test)
  const negative = guard(state, not(test))
  return [...(positive ? await yes(positive) : []), ...(negative ? await no(negative) : [])]
}

export const modelGap = (model: Model, node: Node, reason: string, state?: State): void => {
  model.observed.gaps.push({ node, file: node.getSourceFile(), reason, ...(state ? { state } : {}) })
}

export const bounded = <T>(model: Model, node: Node, paths: Path<T>[]): Path<T>[] => {
  if (paths.length <= model.maxPaths) return paths
  modelGap(model, node, `Execution exceeded the ${model.maxPaths}-path bound.`)
  return paths.slice(0, model.maxPaths)
}

export const positionKey = (node: Node): string => `${node.getSourceFile().fileName}:${node.getStart()}`

export const setField = (props: Props, name: string, value: Value, node: Node): Props => ({ ...props, fields: new Map(props.fields).set(name, { value, node }) })

export const ownField = (props: Props, key: string): Field | undefined => props.fields.get(key) ?? (props.absent?.has(key) ? undefined : props.open)

export const copyFields = (target: Props, source: Props, at: Node): Props => {
  const fields = new Map(source.open ? [...target.fields].filter(([name]) => source.absent?.has(name)) : target.fields)
  for (const [name, field] of source.fields) fields.set(name, { ...field, node: at })
  const open = source.open ? { value: source.open.value, node: at } : target.open
  const absent = source.open ? new Set([...(source.absent ?? [])].filter((name) => !ownField(target, name))) : target.absent
  return { fields, ...(open ? { open } : {}), ...(absent?.size ? { absent } : {}) }
}

export const TRUE_TERM = TRUE

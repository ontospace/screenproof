import type * as ts from "../lang/ts"
import type { I18nCatalogGuard, I18nKeyUse, I18nOpenObligation } from "../check/i18n/types"
import type { DataflowProgram } from "../verify/ts-dataflow/index"

export type Scalar = string | number | bigint | boolean | null | undefined
export type RuntimeFunction = ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration

export interface Opaque {
  readonly kind: "opaque"
  readonly reason: string
  readonly translation?: boolean
  readonly typeTag?: "number" | "bigint" | "symbol" | "object" | "function"
}

interface InputString {
  readonly input: string
}

export type StringPart = string | InputString
export interface StringTerm {
  readonly kind: "string"
  readonly parts: readonly StringPart[]
}

type Formula =
  | { readonly kind: "equals"; readonly input: string; readonly value: string }
  | { readonly kind: "choice"; readonly options: readonly Formula[] }
  | { readonly kind: "and"; readonly options: readonly Formula[] }
  | { readonly kind: "not"; readonly formula: Formula }
  | { readonly kind: "catalog"; readonly guard: Omit<I18nCatalogGuard, "expected"> }

export interface Condition {
  readonly kind: "condition"
  readonly formula: Formula
}

export interface Ref {
  readonly kind: "ref"
  readonly id: number
}

export interface Closure {
  readonly kind: "closure"
  readonly declaration: RuntimeFunction
  readonly env: Env
  readonly thisValue?: Value
}

export interface Translator {
  readonly kind: "translator"
  readonly api: "i18next" | "next-intl" | "react-intl" | "ambient"
  readonly namespaces: readonly string[]
  readonly prefix: string
  readonly instance?: number
  readonly selectorNamespaces?: readonly string[]
  readonly locales?: readonly string[]
  readonly reason?: string
}

export interface ArrayHole {
  readonly kind: "hole"
}

export interface SelectorProxy {
  readonly kind: "selector"
  readonly id: number
  readonly version: number
}

export interface Adapter {
  readonly kind: "adapter"
  readonly packageName: string
  readonly name?: string
  readonly instance?: number
}

export interface ImportNamespace {
  readonly kind: "module"
  readonly symbol: ts.Symbol
}

export interface PromiseValue {
  readonly kind: "promise"
  readonly value: Value
  readonly rejected?: true
  readonly continuation?: { readonly before: State; readonly after: State }
}

export interface NativeMethod {
  readonly kind: "native"
  readonly receiver: Value
  readonly name: string
}

export type Value = Scalar | Opaque | StringTerm | Condition | Ref | Closure | Translator | Adapter | ImportNamespace | PromiseValue | NativeMethod | SelectorProxy | ArrayHole

export interface ObjectData {
  readonly fields: Map<string, Value>
  readonly length?: number
  readonly open?: string
  readonly frozen?: boolean
  readonly collection?: { readonly kind: "set"; readonly values: readonly Value[] }
}

export interface Env {
  readonly cells: Map<ts.Symbol, number>
  readonly parent?: Env
  readonly isFunction?: boolean
  readonly module: ts.SourceFile
}

export interface StringConstraint {
  readonly fixed?: string
  readonly excludes: ReadonlySet<string>
}

export interface State {
  readonly cells: Map<number, Value>
  readonly heap: Map<number, ObjectData>
  readonly constraints: Map<string, StringConstraint>
  readonly inputs: Map<string, string>
  path: readonly string[]
  guards: readonly I18nCatalogGuard[]
  provisional: boolean
  /** i18next instance configuration shared by aliases of the singleton. */
  readonly configurations: Map<number, Value>
  readonly selectors: Map<number, { readonly version: number; readonly segments: readonly string[] }>
  readonly firstAwaits: Map<number, State>
}

export interface Step {
  readonly state: State
  readonly value: Value
  readonly thrown?: true
  readonly short?: true
}

export interface Completion extends Step {
  readonly kind: "next" | "return" | "throw" | "break" | "continue"
  readonly label?: string
}

export interface Execution {
  readonly program: DataflowProgram
  readonly modules: ReadonlyMap<ts.SourceFile, Env>
  readonly uses: Map<string, I18nKeyUse>
  readonly open: Map<string, I18nOpenObligation>
  readonly legacy: boolean
  readonly maxSteps: number
  readonly maxPaths: number
  readonly signal?: AbortSignal
  readonly activeFiles: ReadonlySet<ts.SourceFile>
  readonly pathOf: (sf: ts.SourceFile) => string
  nextId: number
  steps: number
  exhausted: boolean
}

export interface Context {
  readonly execution: Execution
  readonly env: Env
  readonly depth: number
  readonly catchUnknown?: boolean
  readonly asyncFrame?: number
  readonly asyncEnv?: Env
  readonly thisValue?: Value
}

export const opaque = (reason: string, translation = false): Opaque => ({ kind: "opaque", reason, ...(translation ? { translation: true } : {}) })

export const hasKind = <K extends Exclude<Value, Scalar>["kind"]>(value: Value, kind: K): value is Extract<Value, { kind: K }> =>
  typeof value === "object" && value !== null && value.kind === kind

export const scalar = (value: Value): value is Scalar => value === null || typeof value !== "object"

export const freshState = (): State => ({
  cells: new Map(),
  heap: new Map(),
  constraints: new Map(),
  inputs: new Map(),
  configurations: new Map(),
  selectors: new Map(),
  firstAwaits: new Map(),
  path: [],
  guards: [],
  provisional: false,
})

export const fork = (state: State): State => ({
  cells: new Map(state.cells),
  heap: new Map(state.heap),
  constraints: new Map(state.constraints),
  inputs: new Map(state.inputs),
  configurations: new Map(state.configurations),
  selectors: new Map(state.selectors),
  firstAwaits: new Map(state.firstAwaits),
  path: state.path,
  guards: state.guards,
  provisional: state.provisional,
})

export const allocate = (ctx: Context, state: State, fields: Map<string, Value>, length?: number, open?: string): Ref => {
  const id = ctx.execution.nextId++
  state.heap.set(id, { fields, ...(length === undefined ? {} : { length }), ...(open === undefined ? {} : { open }) })
  return { kind: "ref", id }
}

export const arrayOf = (ctx: Context, state: State, values: readonly Value[]): Ref => {
  const fields = new Map<string, Value>()
  values.forEach((value, index) => {
    if (!hasKind(value, "hole")) fields.set(String(index), value)
  })
  return allocate(ctx, state, fields, values.length)
}

export const listOf = (state: State, value: Value): Value[] | undefined => {
  if (!hasKind(value, "ref")) return undefined
  const data = state.heap.get(value.id)
  if (data?.length === undefined || data.open) return undefined
  return Array.from({ length: data.length }, (_, index) => data.fields.get(String(index)))
}

export const position = (ctx: Context, node: ts.Node): { readonly file: string; readonly line: number; readonly column: number } => {
  const sf = node.getSourceFile()
  const loc = sf.getLineAndCharacterOfPosition(node.getStart(sf))
  return { file: ctx.execution.pathOf(sf), line: loc.line + 1, column: loc.character + 1 }
}

export const at = (ctx: Context, node: ts.Node): string => {
  const loc = position(ctx, node)
  return `${loc.file}:${loc.line}:${loc.column}`
}

export const markOpen = (ctx: Context, node: ts.Node, reason: string, callee?: string): void => {
  if (!ctx.execution.activeFiles.has(node.getSourceFile())) return
  const location = at(ctx, node)
  const key = `${location}\0${reason}`
  ctx.execution.open.set(key, { location, reason, ...(callee ? { site: { ...position(ctx, node), callee } } : {}) })
}

export const budget = (ctx: Context, node: ts.Node): boolean => {
  const { execution } = ctx
  if (execution.exhausted) return false
  const cancelled = execution.signal?.aborted
  if (++execution.steps <= execution.maxSteps && !cancelled) return true
  execution.exhausted = true
  markOpen(ctx, node, cancelled ? "Translation analysis was cancelled." : `Translation analysis exceeded ${execution.maxSteps} evaluation steps.`)
  return false
}

export const cap = <T>(ctx: Context, node: ts.Node, values: T[]): T[] => {
  if (values.length <= ctx.execution.maxPaths) return values
  markOpen(ctx, node, `Translation analysis exceeded ${ctx.execution.maxPaths} simultaneous execution paths.`)
  return values.slice(0, ctx.execution.maxPaths)
}

export const asStringParts = (state: State, value: Value): readonly StringPart[] | undefined => {
  if (scalar(value)) return [String(value)]
  if (hasKind(value, "string")) return value.parts.map((part) => (typeof part === "string" ? part : (state.constraints.get(part.input)?.fixed ?? part)))
  return undefined
}

export const concrete = (state: State, value: Value): Value => {
  if (!hasKind(value, "string")) return value
  const parts = asStringParts(state, value)!
  return parts.every((part) => typeof part === "string") ? parts.join("") : { kind: "string", parts }
}

export const combine = (parts: readonly StringPart[]): string | StringTerm => {
  if (parts.every((part) => typeof part === "string")) return parts.join("")
  const combined: StringPart[] = []
  for (const part of parts) {
    const last = combined.at(-1)
    if (typeof part === "string" && typeof last === "string") combined[combined.length - 1] = last + part
    else if (part !== "") combined.push(part)
  }
  return { kind: "string", parts: combined }
}

const solveStringEquality = (term: StringTerm, value: string): boolean | Formula | undefined => {
  const inputs = term.parts.filter((part): part is InputString => typeof part !== "string")
  const first = inputs[0]
  if (!first) return term.parts.join("") === value
  if (inputs.some((input) => input.input !== first.input)) return undefined
  const knownLength = term.parts.reduce((sum, part) => sum + (typeof part === "string" ? part.length : 0), 0)
  const inputLength = (value.length - knownLength) / inputs.length
  if (inputLength < 0 || !Number.isSafeInteger(inputLength)) return false
  const initial = typeof term.parts[0] === "string" ? term.parts[0].length : 0
  const fixed = value.slice(initial, initial + inputLength)
  if (term.parts.map((part) => (typeof part === "string" ? part : fixed)).join("") !== value) return false
  return { kind: "equals", input: first.input, value: fixed }
}

export const strictEqual = (state: State, a: Value, b: Value): Value => {
  const left = concrete(state, a)
  const right = concrete(state, b)
  if (scalar(left) && scalar(right)) return left === right
  if (hasKind(left, "ref") && hasKind(right, "ref")) return left.id === right.id
  if (hasKind(left, "closure") && hasKind(right, "closure")) return left === right
  const term = hasKind(left, "string") ? left : hasKind(right, "string") ? right : undefined
  const other = term === left ? right : left
  if (term && typeof other === "string") {
    const equality = solveStringEquality(term, other)
    if (typeof equality === "boolean") return equality
    return equality ? { kind: "condition", formula: equality } : opaque("equality of a multi-input string expression")
  }
  if (term && scalar(other)) return false
  if (term && hasKind(other, "string") && JSON.stringify(term.parts) === JSON.stringify(other.parts)) return true
  if (hasKind(left, "opaque") && left.typeTag && scalar(right) && (right === null || typeof right !== left.typeTag)) return false
  if (hasKind(right, "opaque") && right.typeTag && scalar(left) && (left === null || typeof left !== right.typeTag)) return false
  if ((scalar(left) && hasKind(right, "ref")) || (scalar(right) && hasKind(left, "ref"))) return false
  return opaque("unresolved strict equality")
}

export const negate = (value: Value): Value => {
  if (hasKind(value, "condition")) return { kind: "condition", formula: { kind: "not", formula: value.formula } }
  return typeof value === "boolean" ? !value : opaque("unresolved boolean negation")
}

export const disjunction = (values: readonly Value[]): Value => {
  if (values.some((value) => value === true)) return true
  const conditions = values.filter((value) => value !== false)
  if (conditions.length === 0) return false
  if (conditions.every((value): value is Condition => hasKind(value, "condition"))) {
    return { kind: "condition", formula: { kind: "choice", options: conditions.map((condition) => condition.formula) } }
  }
  return opaque("unresolved membership comparison")
}

const applyFormula = (state: State, formula: Formula, holds: boolean): State[] => {
  if (formula.kind === "not") return applyFormula(state, formula.formula, !holds)
  if (formula.kind === "catalog") {
    const next = fork(state)
    next.guards = [...next.guards, { ...formula.guard, expected: holds }]
    return [next]
  }
  if (formula.kind !== "equals") {
    const conjunction = (formula.kind === "and") === holds
    if (conjunction) return formula.options.reduce<State[]>((states, option) => states.flatMap((candidate) => applyFormula(candidate, option, holds)), [state])
    // Partition the disjunction into first matching alternatives, retaining correlations.
    const outcomes: State[] = []
    let rest = [state]
    for (const option of formula.options) {
      outcomes.push(...rest.flatMap((candidate) => applyFormula(candidate, option, holds)))
      rest = rest.flatMap((candidate) => applyFormula(candidate, option, !holds))
    }
    return outcomes
  }
  const existing = state.constraints.get(formula.input)
  if (existing?.fixed !== undefined) return (existing.fixed === formula.value) === holds ? [state] : []
  if (holds && existing?.excludes.has(formula.value)) return []
  const next = fork(state)
  if (holds) {
    next.constraints.set(formula.input, { fixed: formula.value, excludes: existing?.excludes ?? new Set() })
    next.inputs.set(formula.input, formula.value)
  } else next.constraints.set(formula.input, { excludes: new Set([...(existing?.excludes ?? []), formula.value]) })
  return [next]
}

export const truthValue = (state: State, arg: Value): Value => {
  const value = concrete(state, arg)
  if (scalar(value)) return Boolean(value)
  if (hasKind(value, "string")) return negate(strictEqual(state, value, ""))
  if (hasKind(value, "opaque") && (value.typeTag === "object" || value.typeTag === "function" || value.typeTag === "symbol")) return true
  if (!hasKind(value, "opaque") && !hasKind(value, "condition")) return true
  return value
}

export const assume = (ctx: Context, state: State, value: Value, holds: boolean, node: ts.Node): State[] => {
  const truth = truthValue(state, value)
  let states: State[]
  if (typeof truth === "boolean") states = truth === holds ? [fork(state)] : []
  else if (hasKind(truth, "condition")) states = applyFormula(state, truth.formula, holds)
  else {
    const provisional = fork(state)
    provisional.provisional = true
    states = [provisional]
  }
  const location = `${at(ctx, node)} ${holds ? "true" : "false"}`
  for (const branch of states) branch.path = [...branch.path, location]
  return cap(ctx, node, states)
}

import type { FunctionLikeDeclaration } from "../../../lang/ts"
import type { TsExpression, TsNode } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"

export type NumericComparison = "<" | "<=" | ">" | ">="
type Scalar = string | number | boolean | null | undefined
export type FunctionNode = FunctionLikeDeclaration & { readonly body: NonNullable<FunctionLikeDeclaration["body"]> }
type ReferenceKind = "object" | "array" | "dom" | "style" | "classList" | "event" | "controller" | "signal" | "xhr" | "external" | "data" | "react-ref"
export interface Reference {
  readonly kind: ReferenceKind
  readonly id: string
  readonly length?: number
  readonly itemKind?: ReferenceKind
  readonly boundedArray?: boolean
}
export interface Unknown {
  readonly kind: "unknown"
  readonly id: string
  readonly domain: "any" | "boolean" | "string" | "number"
  readonly iterationDependent?: boolean
  readonly opaque?: boolean
}
export type Value =
  | Scalar
  | Reference
  | Unknown
  | { readonly kind: "function"; readonly node: FunctionNode; readonly id: string }
  | { readonly kind: "builtin"; readonly api: string; readonly receiver?: Reference }
  | {
      readonly kind: "predicate"
      readonly value: Unknown
      readonly test: "truth" | "equality" | "nullish" | NumericComparison
      readonly expected?: Scalar
      readonly negated: boolean
    }

export interface LoopVisit {
  readonly node: TsNode
  readonly index: number
  readonly symbolic: boolean
}
export interface Site {
  readonly node: TsNode
  readonly loops: readonly LoopVisit[]
}
type EffectData =
  | { readonly kind: "read"; readonly receiver: Reference; readonly key: string }
  | { readonly kind: "write"; readonly receiver: Reference; readonly key: string; readonly value: Value; readonly prior: Value }
  | { readonly kind: "call"; readonly api: string; readonly receiver?: Reference; readonly args: readonly Value[]; readonly result: Value; readonly heap: Heap }
  | { readonly kind: "iteration" }
  | { readonly kind: "yield"; readonly mayRunTask: boolean; readonly ambient: State }
  | { readonly kind: "jsx"; readonly property: string; readonly value: Value; readonly heap: Heap; readonly target?: Reference }
export type Effect = Site & EffectData
export type Heap = ReadonlyMap<string, ReadonlyMap<string, Value>>
type Constraint = { readonly predicate: Extract<Value, { kind: "predicate" }>; readonly result: boolean }
export interface State {
  env: Map<string, Value>
  heap: Heap
  effects: Effect[]
  loops: readonly LoopVisit[]
  facts: readonly Constraint[]
  issues: readonly string[]
  active: readonly FunctionNode[]
  cardinality: boolean
  steps: number
  completion: "normal" | "return" | "throw" | "break" | "continue"
  label: string | undefined
  value: Value
}
export interface Path {
  readonly state: State
  readonly value: Value
}
export interface ExecutionContext {
  readonly program: DataflowProgram
  readonly itemCount: number
  readonly maxSteps: number
  readonly maxPaths: number
  readonly signal: AbortSignal | undefined
  nextId: number
  truncated: boolean
  work: number
  observedCardinality: boolean
  readonly iterateCall: (state: State, node: TsNode, callee: Extract<Value, { kind: "builtin" }>, args: readonly Value[]) => Promise<Path[]>
  readonly execFunction: (state: State, fn: Extract<Value, { kind: "function" }>, args: readonly Value[]) => Promise<Path[]>
}

export const isScalar = (value: Value): value is Scalar => value === null || typeof value !== "object"
export const isReference = (value: Value): value is Reference =>
  !isScalar(value) && value.kind !== "function" && value.kind !== "builtin" && value.kind !== "predicate" && value.kind !== "unknown"
export const isKind = <K extends Exclude<Value, Scalar>["kind"]>(value: Value, kind: K): value is Exclude<Value, Scalar> & { readonly kind: K } =>
  !isScalar(value) && value.kind === kind
export const isFunctionNode = (prog: DataflowProgram, node: TsNode): node is FunctionNode => {
  const { ts } = prog
  return (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)) && node.body !== undefined
}
export const callRef = (fn: FunctionNode): Extract<Value, { kind: "function" }> => ({
  kind: "function",
  node: fn,
  id: `${fn.getSourceFile().fileName}:${fn.pos}`,
})
export const cloneState = (state: State): State => ({ ...state, env: new Map(state.env), effects: [...state.effects] })
export const issue = (state: State, reason: string): void => {
  if (!state.issues.includes(reason)) state.issues = [...state.issues, reason]
}
export const emit = (state: State, node: TsNode, data: EffectData): void => {
  state.effects.push({ node, loops: state.loops, ...data })
}
export const fresh = (ctx: ExecutionContext, tag: string): string => `${tag}#${ctx.nextId++}`
export const unknown = (id: string, domain: Unknown["domain"] = "any", iterationDependent = false, opaque = false): Unknown => ({
  kind: "unknown",
  id,
  domain,
  iterationDependent,
  opaque,
})
export const initialState = (): State => ({
  env: new Map(),
  heap: new Map(),
  effects: [],
  facts: [],
  issues: [],
  loops: [],
  active: [],
  cardinality: false,
  steps: 0,
  completion: "normal",
  label: undefined,
  value: undefined,
})
export const putProperty = (state: State, receiver: Reference, key: string, value: Value): void => {
  const props = new Map(state.heap.get(receiver.id))
  props.set(key, value)
  state.heap = new Map(state.heap).set(receiver.id, props)
}
export const truth = (value: Value): boolean | Extract<Value, { kind: "predicate" }> =>
  isKind(value, "predicate") ? value : isKind(value, "unknown") ? { kind: "predicate", value, test: "truth", negated: false } : Boolean(value)
export const nullish = (value: Value): boolean | Extract<Value, { kind: "predicate" }> =>
  isKind(value, "unknown") && value.domain === "any" ? { kind: "predicate", value, test: "nullish", negated: false } : value === null || value === undefined
export const negate = (test: ReturnType<typeof truth>): ReturnType<typeof truth> => (typeof test === "boolean" ? !test : { ...test, negated: !test })
export const compareNumbers = (left: number, operator: NumericComparison, right: number): boolean => {
  if (operator === "<") return left < right
  if (operator === "<=") return left <= right
  if (operator === ">") return left > right
  return left >= right
}

const accepts = (constraint: Constraint, candidate: Scalar | object): boolean => {
  const { predicate, result } = constraint
  let tested: boolean
  switch (predicate.test) {
    case "truth":
      tested = Boolean(candidate)
      break
    case "nullish":
      tested = candidate === null || candidate === undefined
      break
    case "equality":
      tested = candidate === predicate.expected
      break
    default:
      tested = typeof candidate === "number" && typeof predicate.expected === "number" && compareNumbers(candidate, predicate.test, predicate.expected)
  }
  return (tested !== predicate.negated) === result
}

// One representable point between thresholds is sufficient for comparisons against literals.
// The successor uses the IEEE-754 representation, including subnormals and both signed zeroes.
const nextNumber = (value: number): number => {
  if (value === -Infinity) return -Number.MAX_VALUE
  if (value === Infinity || Number.isNaN(value)) return value
  if (value === 0) return Number.MIN_VALUE
  const bits = new DataView(new ArrayBuffer(8))
  bits.setFloat64(0, value)
  bits.setBigUint64(0, bits.getBigUint64(0) + (value > 0 ? 1n : -1n))
  return bits.getFloat64(0)
}
const viable = (domain: Unknown["domain"], constraints: readonly Constraint[]): boolean => {
  const constants = constraints.map((c) => c.predicate.expected)
  let otherString = ""
  while (constants.includes(otherString)) otherString += "#"
  const numeric = [...constants.filter((n): n is number => typeof n === "number"), 0, -Infinity, Infinity]
  const candidates = [...constants, undefined, null, true, false, NaN, "", otherString, {}, ...numeric, ...numeric.map(nextNumber)]
  return candidates.some((c) => (domain === "any" || typeof c === domain) && constraints.every((constraint) => accepts(constraint, c)))
}
export const constrain = (state: State, test: ReturnType<typeof truth>, result: boolean): State | undefined => {
  if (typeof test === "boolean") return test === result ? state : undefined
  const constraint = { predicate: test, result }
  const relevant = state.facts.filter((f) => f.predicate.value.id === test.value.id)
  if (!viable(test.value.domain, [...relevant, constraint])) return undefined
  const next = cloneState(state)
  if (test.value.opaque) issue(next, `Guard depends on an opaque value (${test.value.id}).`)
  if (test.value.iterationDependent) issue(next, "A collection element or index controls a branch across iterations.")
  next.facts = [...state.facts, constraint]
  return next
}
export const strictEquals = (left: Value, right: Value): Value => {
  if (isScalar(left) && isScalar(right)) return left === right
  if (isReference(left) && isReference(right)) return left.id === right.id
  if (isKind(left, "function") && isKind(right, "function")) return left.id === right.id
  if (isKind(left, "unknown") && isKind(right, "unknown") && left.id === right.id && left.domain !== "any" && left.domain !== "number") return true
  if (isKind(left, "unknown") && isScalar(right)) return { kind: "predicate", value: left, test: "equality", expected: right, negated: false }
  if (isKind(right, "unknown") && isScalar(left)) return { kind: "predicate", value: right, test: "equality", expected: left, negated: false }
  if (isKind(left, "unknown") || isKind(right, "unknown") || isKind(left, "predicate") || isKind(right, "predicate")) return unknown("relational equality", "boolean", false, true)
  return false
}
export const describeFacts = (state: State): string =>
  state.facts
    .map(({ predicate, result }) => {
      const value =
        predicate.test === "equality"
          ? ` === ${String(predicate.expected)}`
          : predicate.test === "nullish"
            ? " is nullish"
            : predicate.test === "truth"
              ? " is truthy"
              : ` ${predicate.test} ${String(predicate.expected)}`
      return `${predicate.value.id}${value}: ${result !== predicate.negated}`
    })
    .join(", ")
export const keyOf = (value: Value): string | undefined => (typeof value === "string" || typeof value === "number" ? String(value) : undefined)
export const symbolKey = async (ctx: ExecutionContext, expr: TsExpression | TsNode, fallback: string): Promise<string> => (await ctx.program.symbolId(expr)) ?? `global:${fallback}`

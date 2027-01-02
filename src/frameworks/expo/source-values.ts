import type * as TS from "../../lang/ts"
import { always, both, negate, never, searchCondition, type RouteCondition } from "../../check/routing/condition"
import { lineOf } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"

export type Primitive = string | number | bigint | boolean | null | undefined
export type FunctionNode = TS.FunctionDeclaration | TS.FunctionExpression | TS.ArrowFunction | TS.MethodDeclaration
export type ScopeNode = FunctionNode | TS.Block | TS.ForStatement | TS.ForInStatement | TS.ForOfStatement
export type JsxNode = TS.JsxElement | TS.JsxSelfClosingElement | TS.JsxFragment

export type Datum =
  | { readonly kind: "literal"; readonly value: Primitive }
  | { readonly kind: "symbolic"; readonly key: string; readonly label: string; readonly base?: string; readonly path?: readonly string[] }
  | { readonly kind: "condition"; readonly value: RouteCondition }
  | { readonly kind: "object"; readonly id: number }
  | { readonly kind: "list"; readonly items: readonly { readonly value: Datum; readonly spread: boolean }[] }
  | { readonly kind: "function"; readonly node: FunctionNode; readonly identity: number; readonly scopes: ReadonlyMap<ScopeNode, number> }
  | { readonly kind: "api"; readonly module: string; readonly names: readonly string[]; readonly recv?: Datum }
  | { readonly kind: "jsx"; readonly node: JsxNode; readonly tag: Datum; readonly props: ReadonlyMap<string, Datum>; readonly children: readonly Datum[] }

export interface ObjectValue {
  readonly array: boolean
  readonly fields: Map<string, Datum>
}
export interface FlowEvent {
  readonly kind: string
  readonly node: TS.Node
  readonly values: readonly Datum[]
}
export interface FlowIssue {
  readonly node: TS.Node
  readonly reason: string
}
export interface FlowState {
  readonly locals: Map<string, Datum>
  readonly heap: Map<number, ObjectValue>
  readonly globalObjects: Set<number>
  readonly scopes: ReadonlyMap<ScopeNode, number>
  readonly guard: RouteCondition
  readonly events: FlowEvent[]
  readonly issues: FlowIssue[]
  readonly pendingThrow?: Datum
  readonly depth: number
  readonly steps: { count: number }
}
export interface Outcome<T = Datum> {
  readonly state: FlowState
  readonly value: T
}

export type Test = { readonly kind: "truth" | "nullish"; readonly arg: Datum } | { readonly kind: "compare"; readonly op: string; readonly left: Datum; readonly right: Datum }

export type NativeCall = (
  api: Extract<Datum, { kind: "api" }>,
  args: readonly Datum[],
  state: FlowState,
  site: TS.CallExpression | TS.NewExpression | TS.TaggedTemplateExpression
) => Promise<readonly Outcome[] | undefined>
export type NativeRead = (base: Datum, key: string, state: FlowState, site: TS.Node) => Datum | undefined

export interface FlowHooks {
  readonly call?: NativeCall
  readonly read?: NativeRead
  readonly symbolicList?: (value: Datum) => boolean
  readonly await?: (value: Datum, state: FlowState, site: TS.AwaitExpression) => readonly Outcome[] | undefined
  readonly allowOpaqueCall?: (site: TS.CallExpression, args: readonly Datum[], callee: Datum) => boolean
}
export interface FlowRuntime {
  readonly program: DataflowProgram
  readonly hooks: FlowHooks
  readonly tests: Map<string, Test>
  readonly inputs: Map<string, Extract<Datum, { kind: "symbolic" }>>
  readonly evaluate: (state: FlowState, expr: TS.Expression) => Promise<readonly Outcome[]>
  readonly invoke: (state: FlowState, fn: FunctionNode | Extract<Datum, { kind: "function" }>, args: readonly Datum[]) => Promise<readonly Outcome[]>
  readonly input: (node: TS.Node, label: string, key?: string) => Extract<Datum, { kind: "symbolic" }>
  readonly activation: () => number
  readonly alloc: (state: FlowState, array: boolean, fields: Iterable<readonly [string, Datum]>) => Datum
}

export const literal = (value: Primitive): Datum => ({ kind: "literal", value })
export const empty = literal(undefined)
export const asCondition = (value: RouteCondition): Datum => (value.kind === "constant" ? literal(value.value) : { kind: "condition", value })
export const external = (module: string, ...names: readonly string[]): Extract<Datum, { kind: "api" }> => ({ kind: "api", module, names })
export const at = (node: TS.Node): string => `${node.getSourceFile().fileName.replace(/^\//, "")}:${lineOf(node.getSourceFile(), node.getStart())}`

export const freshState = (): FlowState => ({
  locals: new Map(),
  heap: new Map(),
  globalObjects: new Set(),
  scopes: new Map(),
  guard: always,
  events: [],
  issues: [],
  depth: 0,
  steps: { count: 0 },
})

export const choose = (state: FlowState, condition: RouteCondition): FlowState | undefined => {
  const guard = both(state.guard, condition)
  if (searchCondition(guard, 256).status === "unsat") return undefined
  return {
    ...state,
    guard,
    locals: new Map(state.locals),
    globalObjects: new Set(state.globalObjects),
    heap: new Map([...state.heap].map(([id, object]) => [id, { ...object, fields: new Map(object.fields) }])),
    events: [...state.events],
    issues: [...state.issues],
  }
}

export const one = <T>(state: FlowState, value: T): readonly Outcome<T>[] => [{ state, value }]

export const opaque = (rt: FlowRuntime, state: FlowState, site: TS.Node, reason: string): readonly Outcome[] => {
  state.issues.push({ node: site, reason })
  return one(state, rt.input(site, reason))
}

export const keyOf = (value: Datum): string => {
  if (value.kind === "symbolic") return value.key
  if (value.kind === "object") return `object:${value.id}`
  if (value.kind === "literal") return `literal:${typeof value.value}:${String(value.value)}`
  if (value.kind === "condition") return JSON.stringify(value.value)
  if (value.kind === "function") return `function:${value.identity}`
  if (value.kind === "jsx") return `${value.kind}:${at(value.node)}:${value.node.pos}`
  if (value.kind === "list") return JSON.stringify(value.items.map((item) => [item.spread, keyOf(item.value)]))
  return JSON.stringify([value.module, value.names])
}

const recordTest = (rt: FlowRuntime, test: Test, key: string, label: string): RouteCondition => {
  rt.tests.set(key, test)
  return { kind: "input", key, label }
}

const modeledObjects = new Set(["tanstack-cache", "tanstack-client", "tanstack-mutation", "serialization", "storage", "react-navigation", "fetch"])
const knownReference = (value: Datum): boolean =>
  value.kind === "object" || value.kind === "function" || value.kind === "jsx" || value.kind === "list" || (value.kind === "api" && modeledObjects.has(value.module))

export const truth = (rt: FlowRuntime, v: Datum): RouteCondition => {
  if (v.kind === "literal") return v.value ? always : never
  if (v.kind === "condition") return v.value
  if (knownReference(v)) return always
  return recordTest(rt, { kind: "truth", arg: v }, `truth:${keyOf(v)}`, describe(v))
}
export const isNullish = (rt: FlowRuntime, v: Datum): RouteCondition => {
  if (v.kind === "literal") return v.value == null ? always : never
  if (knownReference(v) || v.kind === "condition") return never
  return recordTest(rt, { kind: "nullish", arg: v }, `nullish:${keyOf(v)}`, `${describe(v)} is nullish`)
}

const equals = (rt: FlowRuntime, a: Datum, b: Datum): RouteCondition => {
  if (a.kind === "literal" && b.kind === "literal") return a.value === b.value ? always : never
  if (a.kind === "object" && b.kind === "object") return a.id === b.id ? always : never
  if (a.kind === "function" && b.kind === "function") return a.identity === b.identity ? always : never
  if ((a.kind === "literal" && knownReference(b)) || (b.kind === "literal" && knownReference(a))) return never
  if (a.kind === "condition" && b.kind === "literal") {
    if (b.value === true) return a.value
    if (b.value === false) return negate(a.value)
    return never
  }
  if (b.kind === "condition" && a.kind === "literal") return equals(rt, b, a)
  if (a.kind === "symbolic" && b.kind === "literal" && typeof b.value !== "bigint" && (typeof b.value !== "number" || Number.isFinite(b.value))) {
    return { kind: "equals", key: a.key, label: a.label, value: b.value }
  }
  if (b.kind === "symbolic" && a.kind === "literal") return equals(rt, b, a)
  const pair = [keyOf(a), keyOf(b)].sort()
  return recordTest(rt, { kind: "compare", op: "===", left: a, right: b }, JSON.stringify(["===", ...pair]), `${describe(a)} == ${describe(b)}`)
}

export const compare = (rt: FlowRuntime, op: string, a: Datum, b: Datum): RouteCondition => {
  if (op === "===" || op === "!==") {
    const value = equals(rt, a, b)
    return op === "===" ? value : negate(value)
  }
  if (a.kind === "literal" && b.kind === "literal") {
    const left = a.value,
      right = b.value
    if (op === "==") return left == right ? always : never
    if (op === "!=") return left != right ? always : never
    if (
      (typeof left === "number" && typeof right === "number") ||
      (typeof left === "bigint" && typeof right === "bigint") ||
      (typeof left === "string" && typeof right === "string")
    ) {
      if (op === "<") return left < right ? always : never
      if (op === "<=") return left <= right ? always : never
      if (op === ">") return left > right ? always : never
      if (op === ">=") return left >= right ? always : never
    }
  }
  return recordTest(rt, { kind: "compare", op, left: a, right: b }, JSON.stringify([op, keyOf(a), keyOf(b)]), `${describe(a)} ${op} ${describe(b)}`)
}

export const describe = (value: Datum): string => {
  if (value.kind === "literal") return typeof value.value === "string" ? JSON.stringify(value.value) : String(value.value)
  if (value.kind === "symbolic") return value.label
  if (value.kind === "api") return `${value.module}:${value.names.join(".")}`
  if (value.kind === "function" || value.kind === "jsx") return value.node.getText().slice(0, 80)
  return keyOf(value)
}

export const field = (s: FlowState, v: Datum, name: string): Datum | undefined => (v.kind === "object" ? s.heap.get(v.id)?.fields.get(name) : undefined)
export const fields = (s: FlowState, v: Datum): ReadonlyMap<string, Datum> | undefined => (v.kind === "object" ? s.heap.get(v.id)?.fields : undefined)
export const stringOf = (v: Datum | undefined): string | undefined => (v?.kind === "literal" && typeof v.value === "string" ? v.value : undefined)
export const numberOf = (v: Datum | undefined): number | undefined => (v?.kind === "literal" && typeof v.value === "number" ? v.value : undefined)
export const functionNode = (ts: typeof TS, n: TS.Node): n is FunctionNode =>
  ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)

const nearestVariable = (ts: typeof TS, node: TS.Node): TS.VariableDeclaration | undefined => {
  let current: TS.Node | undefined = node
  while (current !== undefined) {
    if (ts.isVariableDeclaration(current)) return current
    if (ts.isParameter(current)) return undefined
    current = current.parent
  }
  return undefined
}

export const bindSlot = async (rt: FlowRuntime, state: FlowState, node: TS.Identifier): Promise<string | undefined> => {
  const sym = await rt.program.symbolOf(node)
  const id = await rt.program.symbolId(node)
  if (id === undefined) return undefined
  const { ts } = rt.program
  const declaration = sym?.valueDeclaration ?? sym?.declarations?.[0]
  const variable =
    declaration !== undefined && ts.isVariableDeclaration(declaration)
      ? declaration
      : declaration !== undefined && ts.isBindingElement(declaration)
        ? nearestVariable(ts, declaration)
        : undefined
  const list = variable?.parent
  const scoped = list !== undefined && ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.BlockScoped) !== 0
  let parent = declaration?.parent
  while (parent !== undefined) {
    if (functionNode(ts, parent)) return `${id}@${state.scopes.get(parent) ?? "unbound"}`
    if (scoped && (ts.isBlock(parent) || ts.isForStatement(parent) || ts.isForOfStatement(parent) || ts.isForInStatement(parent))) {
      const frame = state.scopes.get(parent)
      if (frame !== undefined) return `${id}@${frame}`
    }
    parent = parent.parent
  }
  return id
}

export const closure = (rt: FlowRuntime, state: FlowState, node: FunctionNode): Extract<Datum, { kind: "function" }> => ({
  kind: "function",
  node,
  identity: rt.activation(),
  scopes: state.scopes,
})

export const referencedObjects = (state: FlowState, value: Datum, found = new Set<number>()): ReadonlySet<number> => {
  if (value.kind !== "object" || found.has(value.id)) return found
  found.add(value.id)
  for (const child of state.heap.get(value.id)?.fields.values() ?? []) referencedObjects(state, child, found)
  return found
}

// JavaScript completion records and observations shared by the server framework models.
import type * as ts from "../../lang/ts"
import type { DataflowProgram } from "../../verify/ts-dataflow"

export type Scalar = undefined | null | boolean | string | number | bigint
export type FlowFunction = ts.FunctionDeclaration | ts.FunctionExpression | ts.ArrowFunction | ts.MethodDeclaration
export interface Input {
  readonly kind: "input"
  readonly id: string
  readonly label: string
  readonly boolean?: true
  readonly string?: true
  readonly nullish?: true
  readonly tenant?: true
  readonly tenantSources?: readonly Input[]
  readonly identityBoolean?: true
  readonly identity?: readonly ("null" | "undefined" | "false")[]
  readonly unknownIdentity?: string
  readonly nullableObjectResult?: true
}

export type StringPart = string | Input

export type Value =
  | { readonly kind: "literal"; readonly value: Scalar }
  | Input
  | { readonly kind: "optional-short" }
  | { readonly kind: "string-expr"; readonly parts: readonly StringPart[] }
  | { readonly kind: "host"; readonly id: string; readonly role: string }
  | { readonly kind: "object"; readonly id: string }
  | { readonly kind: "function"; readonly id: string; readonly node: FlowFunction }
  | { readonly kind: "member"; readonly receiver: Value; readonly name: string }
  | { readonly kind: "exception"; readonly id: string; readonly signal?: string; readonly cause?: Value }
  | { readonly kind: "promise"; readonly value: Value; readonly rejected: boolean; readonly resolvedEvents?: readonly FlowEvent[]; readonly settledNow?: true }

export type Test =
  | { readonly input: Input; readonly kind: "truthy"; readonly positive: boolean; readonly at: string }
  | { readonly input: Input; readonly kind: "nullish"; readonly positive: boolean; readonly at: string }
  | { readonly input: Input; readonly kind: "prefix"; readonly prefix: string; readonly positive: boolean; readonly at: string }
  | { readonly input: Input; readonly kind: "equal"; readonly literal: Scalar; readonly positive: boolean; readonly at: string }

export interface FlowEvent {
  readonly kind: string
  readonly line: number
  readonly site: string
  readonly label: string
  readonly token?: string
  readonly identityInput?: Input
  readonly testOrdinal?: number
  readonly testsAt?: number
}

export interface HeapObject {
  readonly kind: "record" | "array"
  readonly props: ReadonlyMap<string, Value>
  readonly length?: number
}

export interface FlowState {
  readonly bindings: ReadonlyMap<string, Value>
  readonly heap: ReadonlyMap<string, HeapObject>
  readonly tests: readonly Test[]
  readonly events: readonly FlowEvent[]
  readonly steps: number
  readonly completion:
    | { readonly kind: "normal" | "break" | "continue" }
    | { readonly kind: "return" | "throw"; readonly value: Value }
    | { readonly kind: "incomplete"; readonly reason: string }
}

export interface Evaluation {
  readonly state: FlowState
  readonly value: Value
}

export interface Call {
  readonly node: ts.CallExpression | ts.NewExpression
  readonly callee: Value
  readonly args: readonly Value[]
  readonly awaited: boolean
}

export interface ServerFlowSpec {
  readonly unknownIdentity?: boolean
  readonly binding?: (id: ts.Identifier) => Promise<Value | undefined>
  readonly member?: (receiver: Value, name: string, state: FlowState, node: ts.Node) => Promise<Value | undefined>
  readonly call?: (call: Call, state: FlowState, ctx: FlowContext) => Promise<readonly Evaluation[] | undefined>
}

export interface FlowContext {
  readonly prog: DataflowProgram
  readonly spec: ServerFlowSpec
  readonly depth: number
  readonly budget: { remaining: number }
}

export interface ServerFlow {
  readonly paths: readonly FlowState[]
  readonly reasons: readonly string[]
}

export const lit = (value: Scalar): Value => ({ kind: "literal", value })
export const UNDEFINED = lit(undefined)
export const unwrapOptional = (value: Value): Value => (value.kind === "optional-short" ? UNDEFINED : value)
export const NORMAL: FlowState["completion"] = { kind: "normal" }

export const siteOf = (n: ts.Node): string => `${n.getSourceFile().fileName}:${n.getStart()}`
export const lineOfNode = (n: ts.Node): number => n.getSourceFile().getLineAndCharacterOfPosition(n.getStart()).line + 1

export const event = (state: FlowState, kind: string, node: ts.Node, label = node.getText(), token?: string): FlowState => ({
  ...state,
  events: [...state.events, { kind, line: lineOfNode(node), site: siteOf(node), label, testsAt: state.tests.length, ...(token === undefined ? {} : { token }) }],
})

export const stop = (state: FlowState, node: ts.Node, reason: string): FlowState => ({
  ...state,
  completion: { kind: "incomplete", reason: `line ${lineOfNode(node)}: ${reason}` },
})

export const asEval = (state: FlowState, value: Value = UNDEFINED): Evaluation => ({ state, value })

export const setBinding = (state: FlowState, id: string, value: Value): FlowState => ({ ...state, bindings: new Map(state.bindings).set(id, value) })

export const isFunction = (ts: typeof import("../../lang/ts"), node: ts.Node): node is FlowFunction =>
  ts.isArrowFunction(node) || ts.isFunctionExpression(node) || ts.isFunctionDeclaration(node) || ts.isMethodDeclaration(node)

export const fileOfSite = (entry: string, site: string): string => {
  const name = site.slice(0, site.lastIndexOf(":"))
  const normalizedEntry = entry.replaceAll("\\", "/")
  if (name === normalizedEntry || name === `/${normalizedEntry}`) return entry
  return normalizedEntry.startsWith("/") ? name : name.replace(/^\//, "")
}

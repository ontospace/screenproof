import type { Fn, Value, FlowState, CallNode, Frame } from "./float-model"
import { UNDEF } from "./float-model"
import type { ExprHost } from "./float-expr"
import type { TsModule } from "../ast-utils"
import type { ClassScope } from "./float-class-scope"

export interface Binding {
  readonly receiver: Value
  readonly head: readonly Value[]
}

export interface Callable {
  readonly kind: "fn"
  readonly fn: Fn
  readonly binding?: Binding
  readonly scope?: ClassScope
  // Closures and bound functions are allocations, even when their syntax is shared.
  readonly allocation?: object
}

export const parameters = (ts: TsModule, fn: Fn) => {
  const first = fn.parameters[0]?.name
  return first !== undefined && ts.isIdentifier(first) && first.text === "this" ? fn.parameters.slice(1) : fn.parameters
}

// Direct ES module calls use undefined as this. A top-level arrow
// captures the same receiver. Bound argument lists and replacement
// functions require their own invocation, even at the same export.
export const directEntry = (ts: TsModule, live: Value | undefined, fn: Fn) =>
  live?.kind === "fn" && live.fn === fn && (!live.binding || (ts.isArrowFunction(fn) && !live.binding.head.length && live.binding.receiver === UNDEF))

export const applyFunction = async (host: ExprHost, f: Callable, node: CallNode, args: readonly Value[], s: FlowState, frame?: Frame, receiver?: Value) =>
  await host.invoke(
    f.fn,
    node,
    f.binding ? [...f.binding.head, ...args] : args,
    s,
    frame,
    f.binding?.receiver ?? (host.model.ts.isArrowFunction(f.fn) ? undefined : receiver),
    false,
    f.scope
  )

export const bindFunction = (f: Callable, receiver: Value, args: readonly Value[]): Callable => ({
  kind: "fn",
  fn: f.fn,
  allocation: {},
  ...(f.scope ? { scope: f.scope } : {}),
  binding: {
    receiver: f.binding?.receiver ?? receiver,
    head: [...(f.binding?.head ?? []), ...args],
  },
})

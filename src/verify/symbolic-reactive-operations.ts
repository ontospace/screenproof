import { unwrapExpr, type TsExpression } from "./ast-utils"
import type { ReactiveBindings } from "./symbolic-reactive-bindings"
import type { LifecycleOperation } from "./symbolic-reactive-program"

type Call = import("../lang/ts").CallExpression
interface Op {
  readonly operation: LifecycleOperation
  readonly name: string
  readonly args: readonly TsExpression[]
}

const VUE_HOOKS = new Set([
  "onMounted",
  "onBeforeMount",
  "onUpdated",
  "onBeforeUpdate",
  "onUnmounted",
  "onBeforeUnmount",
  "onActivated",
  "onDeactivated",
  "onErrorCaptured",
  "onRenderTracked",
  "onRenderTriggered",
  "onServerPrefetch",
])
const ACQUIRE = new Map([
  ["setTimeout", "timeout"],
  ["setInterval", "interval"],
  ["requestAnimationFrame", "animation-frame"],
])
const RELEASE = new Map([
  ["clearTimeout", "timeout"],
  ["clearInterval", "interval"],
  ["cancelAnimationFrame", "animation-frame"],
])

/** Bind language and framework primitives before lowering their arguments in evaluation order. */
export const reactiveOperationOf = async (ctx: ReactiveBindings, call: Call): Promise<Op | undefined> => {
  const { ts } = ctx
  const e = unwrapExpr(ts, call.expression)
  const api = await ctx.api(e)
  if (ctx.framework === "vue" && api === "nextTick" && call.arguments.length === 0) return { operation: "promise", name: api, args: [] }
  if (api === "batch" && (ctx.framework === "solid" || ctx.framework === "preact")) return { operation: "batch", name: api, args: call.arguments }
  if ((api === "onCleanup" && ctx.framework === "solid") || (api === "onWatcherCleanup" && ctx.framework === "vue"))
    return { operation: "register", name: api, args: call.arguments }
  if (api === "onDestroy" && ctx.framework === "svelte") return { operation: "hook", name: api, args: call.arguments }
  if (api && ctx.framework === "vue" && VUE_HOOKS.has(api)) return { operation: "hook", name: api, args: call.arguments }
  if (ts.isIdentifier(e) && (await ctx.builtin(e, e.text))) {
    const acquire = ACQUIRE.get(e.text)
    if (acquire !== undefined) return { operation: "acquire", name: acquire, args: call.arguments }
    const release = RELEASE.get(e.text)
    if (release !== undefined) return { operation: "release", name: release, args: call.arguments }
    if (e.text === "Symbol") return { operation: "token", name: e.text, args: call.arguments }
    if (e.text === "fetch") return { operation: "fetch", name: e.text, args: call.arguments }
  }
  if (ctx.framework === "vue" && api !== undefined && ["Either.left", "Either.right", "Either.isLeft", "Either.isRight"].includes(api))
    return { operation: "either", name: api, args: call.arguments }
  if (ctx.framework === "angular") {
    if (api === "inject" && call.arguments[0] !== undefined && (await ctx.api(call.arguments[0])) === "DestroyRef") return { operation: "rxjs", name: "DestroyRef", args: [] }
    if (api !== undefined && RX_FUNCTIONS.has(api)) return { operation: "rxjs", name: api, args: call.arguments }
    if (ts.isPropertyAccessExpression(e) && RX_METHODS.has(e.name.text)) {
      return { operation: "rxjs", name: e.name.text, args: [e.expression, ...call.arguments] }
    }
  }
  if (ts.isPropertyAccessExpression(e)) {
    if (e.name.text === "addEventListener" || e.name.text === "removeEventListener")
      return {
        operation: e.name.text === "addEventListener" ? "listen" : "unlisten",
        name: e.name.text,
        args: [e.expression, ...call.arguments],
      }
    if (e.name.text === "subscribe" || e.name.text === "unsubscribe") return { operation: "rxjs", name: e.name.text, args: [e.expression, ...call.arguments] }
    if (e.name.text === "close" || e.name.text === "disconnect") return { operation: "release", name: e.name.text, args: [e.expression, ...call.arguments] }
    if ((e.name.text === "resolve" || e.name.text === "all") && (await ctx.builtin(e.expression, "Promise")))
      return { operation: "promise", name: e.name.text, args: call.arguments }
    if (e.name.text === "abort") return { operation: "abort", name: e.name.text, args: [e.expression, ...call.arguments] }
    if (e.name.text === "text" || e.name.text === "json") return { operation: "response-text", name: e.name.text, args: [e.expression, ...call.arguments] }
  }
  return undefined
}

const RX_FUNCTIONS = new Set([
  "of",
  "EMPTY",
  "NEVER",
  "interval",
  "timer",
  "from",
  "defer",
  "mergeMap",
  "switchMap",
  "concatMap",
  "exhaustMap",
  "takeUntil",
  "takeUntilDestroyed",
  "map",
  "filter",
  "take",
  "first",
  "finalize",
  "delay",
  "delayWhen",
  "observeOn",
])
const RX_METHODS = new Set(["pipe", "subscribe", "unsubscribe", "next", "complete", "add", "onDestroy"])

export const reactiveParameterContract = async (
  ctx: ReactiveBindings,
  param: import("../lang/ts").ParameterDeclaration
): Promise<"observable" | "destroy-ref" | "event-target" | undefined> => {
  const type = param.type
  if (type === undefined || !ctx.ts.isTypeReferenceNode(type)) return undefined
  const name = type.typeName
  if (!ctx.ts.isIdentifier(name)) return undefined
  if (["EventTarget", "HTMLElement", "Document", "Window"].includes(name.text) && (await ctx.builtin(name, name.text))) return "event-target"
  const decl = await ctx.declaration(name)
  if (!decl || !ctx.ts.isImportSpecifier(decl)) return undefined
  const owner = decl.parent.parent.parent
  if (!ctx.ts.isImportDeclaration(owner) || !ctx.ts.isStringLiteral(owner.moduleSpecifier)) return undefined
  const source = owner.moduleSpecifier.text
  const original = decl.propertyName?.text ?? decl.name.text
  if (source === "rxjs" && (original === "Observable" || original === "Subject" || original === "BehaviorSubject")) return "observable"
  if (source === "@angular/core" && original === "DestroyRef") return "destroy-ref"
  return undefined
}

export const reactiveNewOperationOf = async (ctx: ReactiveBindings, expr: import("../lang/ts").NewExpression): Promise<Op | undefined> => {
  if ((await ctx.builtin(expr.expression, "AbortController")) && (expr.arguments?.length ?? 0) === 0) return { operation: "controller", name: "AbortController", args: [] }
  if ((await ctx.builtin(expr.expression, "EventSource")) || (await ctx.builtin(expr.expression, "WebSocket")))
    return { operation: "acquire", name: "connection", args: expr.arguments ?? [] }
  const api = await ctx.api(expr.expression)
  if (ctx.framework === "angular" && api !== undefined && ["Subject", "BehaviorSubject", "ReplaySubject", "Observable", "Subscription"].includes(api)) {
    return { operation: "rxjs", name: api, args: expr.arguments ?? [] }
  }
  return undefined
}

// lemmascript-exempt(io-adapter): Cycle-detection and computed-purity helpers for Vue 3 reactivity extraction.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { VueObligation } from "./extract"

type PropLike = import("typescript").ObjectLiteralElementLike

const TRACKED_CALLEES = new Set(["computed", "watch", "watchEffect", "watchPostEffect", "watchSyncEffect"])

const isTrackedCall = (ts: TsModule, call: TsNode, calleeSym: (e: TsExpression) => string | undefined): boolean => {
  if (!ts.isCallExpression(call)) return false
  const sym = calleeSym(call.expression)
  return sym !== undefined && TRACKED_CALLEES.has(sym)
}

const isObjArgOfTrackedCall = (ts: TsModule, obj: TsNode | undefined, calleeSym: (e: TsExpression) => string | undefined): boolean =>
  obj !== undefined && ts.isObjectLiteralExpression(obj) && isTrackedCall(ts, obj.parent, calleeSym)

const isGetPropAssign = (ts: TsModule, sf: TsSourceFile, fn: TsNode, calleeSym: (e: TsExpression) => string | undefined): boolean =>
  ts.isPropertyAssignment(fn.parent) && fn.parent.name?.getText(sf) === "get" && isObjArgOfTrackedCall(ts, fn.parent.parent, calleeSym)

const isGetMethod = (ts: TsModule, sf: TsSourceFile, fn: TsNode, calleeSym: (e: TsExpression) => string | undefined): boolean =>
  ts.isMethodDeclaration(fn) && fn.name?.getText(sf) === "get" && isObjArgOfTrackedCall(ts, fn.parent, calleeSym)

const isTrackedFn = (ts: TsModule, sf: TsSourceFile, node: TsNode, calleeSym: (e: TsExpression) => string | undefined): boolean =>
  isTrackedCall(ts, node.parent, calleeSym) || isGetPropAssign(ts, sf, node, calleeSym) || isGetMethod(ts, sf, node, calleeSym)

/** Return true when a declaration sits inside a Vue reactive tracking callback (`computed`, `watch`, `watchEffect`). */
export const isInsideReactiveCallback = (
  ts: TsModule,
  sf: TsSourceFile,
  node: TsNode,
  isFn: (ts: TsModule, n: TsNode) => boolean,
  calleeSym: (e: TsExpression) => string | undefined
): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (isFn(ts, cur) && isTrackedFn(ts, sf, cur, calleeSym)) return true
    cur = cur.parent
  }
  return false
}

export interface WatcherRec {
  readonly line: number
  readonly subject: string
  readonly reads: Set<string>
  readonly writes: Set<string>
  readonly guarded: Set<string>
}

const propAssignFnBody = (ts: TsModule, prop: PropLike, isFn: (ts: TsModule, n: TsNode) => n is import("typescript").FunctionLikeDeclaration): TsNode | undefined => {
  if (!ts.isPropertyAssignment(prop)) return undefined
  const inner = unwrapExpr(ts, prop.initializer)
  return isFn(ts, inner) ? inner.body : undefined
}

const getterFromProp = (
  ts: TsModule,
  sf: TsSourceFile,
  prop: PropLike,
  isFn: (ts: TsModule, n: TsNode) => n is import("typescript").FunctionLikeDeclaration
): TsNode | undefined => {
  if (prop.name?.getText(sf) !== "get") return undefined
  return ts.isMethodDeclaration(prop) ? prop.body : propAssignFnBody(ts, prop, isFn)
}

const findObjGetter = (
  ts: TsModule,
  sf: TsSourceFile,
  obj: import("typescript").ObjectLiteralExpression,
  isFn: (ts: TsModule, n: TsNode) => n is import("typescript").FunctionLikeDeclaration
): TsNode | undefined => {
  for (const p of obj.properties) {
    const body = getterFromProp(ts, sf, p, isFn)
    if (body !== undefined) return body
  }
  return undefined
}

/** Resolve the getter body passed to Vue `computed(fn)` or `computed({ get, set })`. */
export const findVueComputedGetter = (
  ts: TsModule,
  sf: TsSourceFile,
  arg: TsExpression,
  isFn: (ts: TsModule, n: TsNode) => n is import("typescript").FunctionLikeDeclaration
): TsNode | undefined => {
  const inner = unwrapExpr(ts, arg)
  if (isFn(ts, inner)) return inner.body
  return ts.isObjectLiteralExpression(inner) ? findObjGetter(ts, sf, inner, isFn) : undefined
}

const sharesEdge = (a: WatcherRec, b: WatcherRec): boolean => [...a.writes].some((w) => b.reads.has(w))
const neighborsOf = (ws: readonly WatcherRec[], i: number): number[] => ws.flatMap((w, j) => (sharesEdge(ws[i]!, w) ? [j] : []))

const inCycle = (ws: readonly WatcherRec[], start: number): boolean => {
  const seen = new Set<number>()
  const stack = neighborsOf(ws, start)
  while (stack.length > 0) {
    const cur = stack.pop()!
    if (cur === start) return true
    if (seen.has(cur)) continue
    seen.add(cur)
    stack.push(...neighborsOf(ws, cur))
  }
  return false
}

const pushCycleOb = (obs: VueObligation[], file: string, w: WatcherRec): void => {
  const unguarded = [...w.writes].filter((v) => !w.guarded.has(v))
  const safe = unguarded.length === 0
  const msg = safe
    ? `Cyclic watcher "${w.subject}" guards reactive write(s) with a converging condition.`
    : `Cyclic watcher "${w.subject}" mutates tracked state "${unguarded.join(", ")}" without a converging guard.`
  const ce = safe ? undefined : `Cycle step increments "${unguarded[0]}" unconditionally (StepMonotoneCycle(x, limit, false) != x).`
  obs.push({ ruleId: "vue/watch-cycle-divergence", file, line: w.line, subject: w.subject, safe, message: msg, ...(ce !== undefined ? { counterexample: ce } : {}) })
}

/** Check a Vue `computed()` call for impure reactive writes inside its getter. */
export const inspectVueComputedCall = (
  ts: TsModule,
  sf: TsSourceFile,
  call: import("typescript").CallExpression,
  isFn: (ts: TsModule, n: TsNode) => n is import("typescript").FunctionLikeDeclaration,
  collectWrites: (root: TsNode) => readonly { readonly target: string; readonly node: TsNode }[],
  pushOb: (ruleId: VueObligation["ruleId"], node: TsNode, subject: string, safe: boolean, message: string, counterexample?: string) => void
): void => {
  const getter = call.arguments[0] === undefined ? undefined : findVueComputedGetter(ts, sf, call.arguments[0], isFn)
  if (getter === undefined) return
  const writes = collectWrites(getter)
  if (writes.length === 0) return pushOb("vue/computed-impure-write", call, "computed", true, "computed() getter performs zero reactive writes.")
  pushOb(
    "vue/computed-impure-write",
    writes[0]!.node,
    writes[0]!.target,
    false,
    `computed() getter mutates reactive state "${writes[0]!.target}". Move side effects to watch/event handlers.`,
    `Computed getter triggers WriteReactive on "${writes[0]!.target}" (writes == ${writes.length}).`
  )
}

/** Detect cyclic watcher dependency SCCs and record convergence obligations. */
export const checkVueWatcherCycles = (watchers: readonly WatcherRec[], obs: VueObligation[], file: string): void => {
  const cyclic = watchers.filter((_, i) => inCycle(watchers, i))
  cyclic.forEach((w) => pushCycleOb(obs, file, w))
  const first = watchers[0]
  if (cyclic.length === 0 && first !== undefined)
    obs.push({ ruleId: "vue/watch-cycle-divergence", file, line: first.line, subject: first.subject, safe: true, message: "Watcher dependency graph is acyclic." })
}

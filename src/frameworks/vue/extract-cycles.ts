// Cycle-detection and computed-purity helpers for Vue 3 reactivity extraction.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { type AsyncBoundaryBranchSpec, type AsyncBoundaryOp, type AsyncRaceStep, type PurityBranchSpec, type PurityOp, type ReactiveEdge } from "../../verify/symbolic-reactive"
import type { BindingLifetime } from "./binding-lifetime"
import type { VueObligation } from "./extract"

export interface VueDestructureStep {
  readonly isStore: boolean
  readonly usesRefHelper: boolean
}

export type VueSymbolicMeta =
  | { readonly kind: "destructure"; readonly lifetime?: BindingLifetime; readonly steps: readonly VueDestructureStep[] }
  | { readonly kind: "cycle"; readonly nodes: readonly string[]; readonly edges: readonly ReactiveEdge[]; readonly guards: readonly string[] }
  | {
      readonly kind: "async-race"
      readonly awaitCount: number
      readonly hasCleanup: boolean
      readonly hasAbortCheck: boolean
      readonly hasEpochCheck: boolean
      readonly steps?: readonly AsyncRaceStep[]
    }
  | { readonly kind: "async-boundary"; readonly branches: readonly AsyncBoundaryBranchSpec[] }
  | { readonly kind: "purity"; readonly branches: readonly PurityBranchSpec[] }

type PropLike = import("../../lang/ts").ObjectLiteralElementLike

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

const propAssignFnBody = (ts: TsModule, prop: PropLike, isFn: (ts: TsModule, n: TsNode) => n is import("../../lang/ts").FunctionLikeDeclaration): TsNode | undefined => {
  if (!ts.isPropertyAssignment(prop)) return undefined
  const inner = unwrapExpr(ts, prop.initializer)
  return isFn(ts, inner) ? inner.body : undefined
}

const getterFromProp = (
  ts: TsModule,
  sf: TsSourceFile,
  prop: PropLike,
  isFn: (ts: TsModule, n: TsNode) => n is import("../../lang/ts").FunctionLikeDeclaration
): TsNode | undefined => {
  if (prop.name?.getText(sf) !== "get") return undefined
  return ts.isMethodDeclaration(prop) ? prop.body : propAssignFnBody(ts, prop, isFn)
}

const findObjGetter = (
  ts: TsModule,
  sf: TsSourceFile,
  obj: import("../../lang/ts").ObjectLiteralExpression,
  isFn: (ts: TsModule, n: TsNode) => n is import("../../lang/ts").FunctionLikeDeclaration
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
  isFn: (ts: TsModule, n: TsNode) => n is import("../../lang/ts").FunctionLikeDeclaration
): TsNode | undefined => {
  const inner = unwrapExpr(ts, arg)
  if (isFn(ts, inner)) return inner.body
  return ts.isObjectLiteralExpression(inner) ? findObjGetter(ts, sf, inner, isFn) : undefined
}

const branchSpec = (label: string, ws: readonly { readonly target: string; readonly node: TsNode }[]): PurityBranchSpec => {
  const ops: PurityOp[] = [{ kind: "read" }, ...ws.map((w): PurityOp => ({ kind: "write", target: w.target }))]
  return {
    label,
    reads: 1,
    writes: ws.length,
    ...(ws[0] !== undefined ? { writeTarget: ws[0].target } : {}),
    ops,
  }
}

const collectSwitchBranches = (
  ts: TsModule,
  sf: TsSourceFile,
  sw: import("../../lang/ts").SwitchStatement,
  collectWrites: (root: TsNode) => readonly { readonly target: string; readonly node: TsNode }[],
  out: PurityBranchSpec[]
): void => {
  for (const cl of sw.caseBlock.clauses) {
    const label = ts.isCaseClause(cl) ? `case ${cl.expression.getText(sf).trim()}` : "default"
    const ws = cl.statements.flatMap((st) => collectWrites(st))
    out.push(branchSpec(label, ws))
  }
}

const collectTryBranches = (
  ts: TsModule,
  tr: import("../../lang/ts").TryStatement,
  collectWrites: (root: TsNode) => readonly { readonly target: string; readonly node: TsNode }[],
  out: PurityBranchSpec[]
): void => {
  out.push(branchSpec("try", collectWrites(tr.tryBlock)))
  if (tr.catchClause !== undefined) out.push(branchSpec("catch", collectWrites(tr.catchClause.block)))
  if (tr.finallyBlock !== undefined) out.push(branchSpec("finally", collectWrites(tr.finallyBlock)))
}

const collectGetterBranches = (
  ts: TsModule,
  sf: TsSourceFile,
  getter: TsNode,
  collectWrites: (root: TsNode) => readonly { readonly target: string; readonly node: TsNode }[]
): PurityBranchSpec[] => {
  const out: PurityBranchSpec[] = []
  const visit = (n: TsNode): void => {
    if (ts.isIfStatement(n)) {
      const label = n.expression.getText(sf).trim() || "if"
      out.push(branchSpec(label, collectWrites(n.thenStatement)))
      out.push(
        n.elseStatement !== undefined
          ? branchSpec(`else (${label})`, collectWrites(n.elseStatement))
          : { label: `fallthrough (${label})`, reads: 1, writes: 0, ops: [{ kind: "read" }] }
      )
      return
    }
    if (ts.isSwitchStatement(n)) {
      collectSwitchBranches(ts, sf, n, collectWrites, out)
      return
    }
    if (ts.isTryStatement(n)) {
      collectTryBranches(ts, n, collectWrites, out)
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(getter)
  if (out.length === 0) out.push(branchSpec("getter", collectWrites(getter)))
  return out
}

const hasAwaitInside = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (ts.isAwaitExpression(n)) {
      found = true
      return
    }
    if (n !== node && (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n))) return
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

const hasReturnInside = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (ts.isReturnStatement(n)) {
      found = true
      return
    }
    if (n !== node && (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n))) return
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

/** Extract real pre/post-await statement branches across if, try/catch/finally, and early return. */
export const collectVueAsyncBranches = (
  ts: TsModule,
  sf: TsSourceFile,
  body: TsNode,
  label: string,
  countPrePostReads: (n: TsNode, afterAwait: boolean) => { readonly pre: number; readonly post: number; readonly postHook: boolean; readonly ops: readonly AsyncBoundaryOp[] }
): readonly AsyncBoundaryBranchSpec[] => {
  const out: AsyncBoundaryBranchSpec[] = []
  let seenAwait = false
  const pushNode = (lbl: string, node: TsNode, after: boolean): void => {
    const r = countPrePostReads(node, after)
    out.push({ label: lbl, preAwaitReads: r.pre, postAwaitReads: r.post, postAwaitCleanup: false, ...(r.postHook ? { postAwaitHook: true } : {}), ops: r.ops })
  }
  const stmts: readonly TsNode[] = ts.isBlock(body) ? body.statements : [body]
  for (const st of stmts) {
    if (ts.isIfStatement(st)) {
      const cond = st.expression.getText(sf).trim() || "if"
      const thAfter = seenAwait || hasAwaitInside(ts, st.thenStatement)
      pushNode(cond, st.thenStatement, seenAwait)
      if (st.elseStatement !== undefined) pushNode(`else (${cond})`, st.elseStatement, seenAwait)
      else if (hasReturnInside(ts, st.thenStatement) && !thAfter)
        out.push({ label: `fallthrough (${cond})`, preAwaitReads: 0, postAwaitReads: 0, postAwaitCleanup: false, ops: [] })
      if (thAfter || (st.elseStatement !== undefined && hasAwaitInside(ts, st.elseStatement))) seenAwait = true
    } else if (ts.isTryStatement(st)) {
      pushNode("try", st.tryBlock, seenAwait)
      if (st.catchClause !== undefined) pushNode("catch", st.catchClause.block, seenAwait || hasAwaitInside(ts, st.tryBlock))
      if (st.finallyBlock !== undefined) pushNode("finally", st.finallyBlock, seenAwait || hasAwaitInside(ts, st.tryBlock))
      if (hasAwaitInside(ts, st.tryBlock)) seenAwait = true
    } else {
      if (seenAwait) {
        const r = countPrePostReads(st, true)
        if (r.post > 0 || r.postHook) pushNode(`${label} (post-await)`, st, true)
      }
      if (hasAwaitInside(ts, st)) seenAwait = true
    }
  }
  if (out.length === 0) pushNode(label, body, false)
  return out
}

/** Check a Vue `computed()` call for impure reactive writes inside its getter. */
export const inspectVueComputedCall = (
  ts: TsModule,
  sf: TsSourceFile,
  call: import("../../lang/ts").CallExpression,
  isFn: (ts: TsModule, n: TsNode) => n is import("../../lang/ts").FunctionLikeDeclaration,
  collectWrites: (root: TsNode) => readonly { readonly target: string; readonly node: TsNode }[],
  pushOb: (ruleId: VueObligation["ruleId"], node: TsNode, subject: string, safe: boolean, message: string, counterexample?: string, symbolic?: VueSymbolicMeta) => void
): void => {
  const getter = call.arguments[0] === undefined ? undefined : findVueComputedGetter(ts, sf, call.arguments[0], isFn)
  if (getter === undefined) return
  const writes = collectWrites(getter)
  const branches = collectGetterBranches(ts, sf, getter, collectWrites)
  const symbolic: VueSymbolicMeta = { kind: "purity", branches }
  const firstWrite = writes[0]
  if (firstWrite === undefined) return pushOb("vue/computed-impure-write", call, "computed", true, "computed() getter performs zero reactive writes.", undefined, symbolic)
  pushOb(
    "vue/computed-impure-write",
    firstWrite.node,
    firstWrite.target,
    false,
    `computed() getter mutates reactive state "${firstWrite.target}". Move side effects to watch/event handlers.`,
    `Evaluating this computed getter writes "${firstWrite.target}" (${writes.length} mutation(s)), triggering reactive side effects during read.`,
    symbolic
  )
}

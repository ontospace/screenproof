// Cycle-detection and computed-purity helpers for Vue 3 reactivity extraction.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { AsyncBoundaryBranchSpec, PurityBranchSpec, ReactiveEdge } from "../../verify/symbolic-reactive"
import type { VueObligation } from "./extract"

export interface VueDestructureStep {
  readonly isStore: boolean
  readonly usesRefHelper: boolean
}

export type VueSymbolicMeta =
  | { readonly kind: "destructure"; readonly steps: readonly VueDestructureStep[] }
  | { readonly kind: "cycle"; readonly nodes: readonly string[]; readonly edges: readonly ReactiveEdge[]; readonly guards: readonly string[] }
  | { readonly kind: "async-race"; readonly awaitCount: number; readonly hasCleanup: boolean; readonly hasAbortCheck: boolean; readonly hasEpochCheck: boolean }
  | { readonly kind: "async-boundary"; readonly branches: readonly AsyncBoundaryBranchSpec[] }
  | { readonly kind: "purity"; readonly branches: readonly PurityBranchSpec[] }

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

const buildCycleGraph = (ws: readonly WatcherRec[]): { readonly nodes: string[]; readonly edges: ReactiveEdge[]; readonly guards: string[] } => {
  const nodes = [...new Set(ws.flatMap((w) => [...w.reads, ...w.writes]))]
  const edges: ReactiveEdge[] = []
  const guards: string[] = []
  for (const w of ws) {
    for (const r of w.reads) {
      for (const wr of w.writes) {
        const guarded = w.guarded.has(wr)
        edges.push({ from: r, to: wr, guarded })
        if (guarded) guards.push(wr)
      }
    }
  }
  return { nodes, edges, guards }
}

const pushCycleOb = (obs: VueObligation[], file: string, w: WatcherRec, allWs: readonly WatcherRec[]): void => {
  const unguarded = [...w.writes].filter((v) => !w.guarded.has(v))
  const safe = unguarded.length === 0
  const msg = safe
    ? `Cyclic watcher "${w.subject}" guards reactive write(s) with a converging condition.`
    : `Cyclic watcher "${w.subject}" mutates tracked state "${unguarded.join(", ")}" without a converging guard.`
  const ce = safe ? undefined : `Each update writes "${unguarded[0]}" unconditionally, re-triggering the watcher in a loop with no exit condition.`
  const graph = buildCycleGraph(allWs)
  obs.push({
    ruleId: "vue/watch-cycle-divergence",
    file,
    line: w.line,
    subject: w.subject,
    safe,
    message: msg,
    ...(ce !== undefined ? { counterexample: ce } : {}),
    symbolic: { kind: "cycle", ...graph },
  })
}

const branchSpec = (label: string, ws: readonly { readonly target: string; readonly node: TsNode }[]): PurityBranchSpec => ({
  label,
  reads: 1,
  writes: ws.length,
  ...(ws[0] !== undefined ? { writeTarget: ws[0].target } : {}),
})

const collectSwitchBranches = (
  ts: TsModule,
  sf: TsSourceFile,
  sw: import("typescript").SwitchStatement,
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
  tr: import("typescript").TryStatement,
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
      out.push(n.elseStatement !== undefined ? branchSpec(`else (${label})`, collectWrites(n.elseStatement)) : { label: `fallthrough (${label})`, reads: 1, writes: 0 })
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
  countPrePostReads: (n: TsNode, afterAwait: boolean) => { readonly pre: number; readonly post: number; readonly postHook: boolean }
): readonly AsyncBoundaryBranchSpec[] => {
  const out: AsyncBoundaryBranchSpec[] = []
  let seenAwait = false
  const pushNode = (lbl: string, node: TsNode, after: boolean): void => {
    const r = countPrePostReads(node, after)
    out.push({ label: lbl, preAwaitReads: r.pre, postAwaitReads: r.post, postAwaitCleanup: false, ...(r.postHook ? { postAwaitHook: true } : {}) })
  }
  const stmts: readonly TsNode[] = ts.isBlock(body) ? body.statements : [body]
  for (const st of stmts) {
    if (ts.isIfStatement(st)) {
      const cond = st.expression.getText(sf).trim() || "if"
      const thAfter = seenAwait || hasAwaitInside(ts, st.thenStatement)
      pushNode(cond, st.thenStatement, seenAwait)
      if (st.elseStatement !== undefined) pushNode(`else (${cond})`, st.elseStatement, seenAwait)
      else if (hasReturnInside(ts, st.thenStatement) && !thAfter) out.push({ label: `fallthrough (${cond})`, preAwaitReads: 0, postAwaitReads: 0, postAwaitCleanup: false })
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
  call: import("typescript").CallExpression,
  isFn: (ts: TsModule, n: TsNode) => n is import("typescript").FunctionLikeDeclaration,
  collectWrites: (root: TsNode) => readonly { readonly target: string; readonly node: TsNode }[],
  pushOb: (ruleId: VueObligation["ruleId"], node: TsNode, subject: string, safe: boolean, message: string, counterexample?: string, symbolic?: VueSymbolicMeta) => void
): void => {
  const getter = call.arguments[0] === undefined ? undefined : findVueComputedGetter(ts, sf, call.arguments[0], isFn)
  if (getter === undefined) return
  const writes = collectWrites(getter)
  const branches = collectGetterBranches(ts, sf, getter, collectWrites)
  const symbolic: VueSymbolicMeta = { kind: "purity", branches }
  if (writes.length === 0) return pushOb("vue/computed-impure-write", call, "computed", true, "computed() getter performs zero reactive writes.", undefined, symbolic)
  pushOb(
    "vue/computed-impure-write",
    writes[0]!.node,
    writes[0]!.target,
    false,
    `computed() getter mutates reactive state "${writes[0]!.target}". Move side effects to watch/event handlers.`,
    `Evaluating this computed getter writes "${writes[0]!.target}" (${writes.length} mutation(s)), triggering reactive side effects during read.`,
    symbolic
  )
}

/** Detect cyclic watcher dependency SCCs and record convergence obligations. */
export const checkVueWatcherCycles = (watchers: readonly WatcherRec[], obs: VueObligation[], file: string): void => {
  const cyclic = watchers.filter((_, i) => inCycle(watchers, i))
  cyclic.forEach((w) => pushCycleOb(obs, file, w, watchers))
  const first = watchers[0]
  if (cyclic.length === 0 && first !== undefined) {
    obs.push({
      ruleId: "vue/watch-cycle-divergence",
      file,
      line: first.line,
      subject: first.subject,
      safe: true,
      message: "Watcher dependency graph is acyclic.",
      symbolic: { kind: "cycle", ...buildCycleGraph(watchers) },
    })
  }
}

type AccessPred = (ts: TsModule, n: TsNode) => n is import("typescript").PropertyAccessExpression | import("typescript").ElementAccessExpression
type UnaryNode = import("typescript").PrefixUnaryExpression | import("typescript").PostfixUnaryExpression
type UnaryPred = (ts: TsModule, n: TsNode) => n is UnaryNode

/** Return true when an identifier is the root target of a plain `=` write or mutating method call, not a read. */
export const isVueWriteTargetIdent = (
  ts: TsModule,
  n: TsNode,
  isAccess: AccessPred,
  isUnary: UnaryPred,
  isStep: (ts: TsModule, n: UnaryNode) => boolean,
  mutMethods: ReadonlySet<string>
): boolean => {
  if (!ts.isIdentifier(n)) return false
  let cur: TsNode = n
  while (cur.parent !== undefined && isAccess(ts, cur.parent) && cur.parent.expression === cur) cur = cur.parent
  const p = cur.parent
  if (p === undefined) return false
  if (ts.isBinaryExpression(p) && p.left === cur && p.operatorToken.kind === ts.SyntaxKind.EqualsToken) return true
  if (isUnary(ts, p) && p.operand === cur && isStep(ts, p)) return false
  return ts.isCallExpression(p) && ts.isPropertyAccessExpression(p.expression) && p.expression.expression === cur && mutMethods.has(p.expression.name.text)
}

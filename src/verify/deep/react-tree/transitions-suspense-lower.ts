// lemmascript-exempt(io-adapter): Bayleaf lowering and shared AST traversal helpers for React 19 transitions and Suspense verification.
import { lineOf, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import { emitTransPath, failedMemberSet, type LoweredAsyncStep, type TransitionPathSpec } from "./bayleaf-lower"
import { pushMeta, type SharedKernelBatch } from "./kernel-batch"
import { fastCalleeName, type ReactTreeDeepFinding } from "./index"

export const SETTER_RE = /^(?:set[A-Z]\w*|dispatch)$/
const PASCAL_RE = /^[A-Z][A-Za-z0-9_]*$/

export type FnLike = import("typescript").FunctionLikeDeclarationBase
export type CallExpr = import("typescript").CallExpression

export interface ScanCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly transitionNames: ReadonlySet<string>
  readonly topFns: ReadonlyMap<string, TsNode>
  readonly hasErrorBoundary: boolean
  readonly hasRouteCue: boolean
  readonly findings: ReactTreeDeepFinding[]
}

export const mkFinding = (code: string, component: string, file: string, line: number, message: string, counterexample: string): ReactTreeDeepFinding => ({
  code,
  severity: "error",
  check: "concurrent",
  component,
  file,
  line,
  level: "static-ir-proved",
  message,
  counterexample,
})

export const isFnNode = (ts: TsModule, n: TsNode): n is FnLike => [ts.isArrowFunction, ts.isFunctionExpression, ts.isFunctionDeclaration, ts.isMethodDeclaration].some((p) => p(n))
export const isNamedHook = (callee: string, hook: string): boolean => [hook, `React.${hook}`].includes(callee)
export const isTransitionName = (callee: string, names: ReadonlySet<string>): boolean =>
  [callee === "startTransition", callee === "React.startTransition", names.has(callee)].some(Boolean)
export const isAsyncNode = (ts: TsModule, node: TsNode): boolean =>
  (ts.canHaveModifiers(node) ? (ts.getModifiers(node) ?? []) : []).some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
const isPascalId = (ts: TsModule, node: TsNode | undefined): node is import("typescript").Identifier => node !== undefined && ts.isIdentifier(node) && PASCAL_RE.test(node.text)
export const isCallWithArg = (ts: TsModule, call: CallExpr, pred: (c: string) => boolean): TsExpression | undefined =>
  pred(fastCalleeName(ts, call.expression)) ? call.arguments[0] : undefined
export const eachChild = (ts: TsModule, n: TsNode, fn: (c: TsNode) => void): void => ts.forEachChild(n, fn)

const hasPascalName = (ts: TsModule, n: { readonly name?: import("typescript").Node }): string | undefined => (isPascalId(ts, n.name) ? n.name.text : undefined)
const declCompName = (ts: TsModule, n: TsNode): string | undefined => (ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n) ? hasPascalName(ts, n) : undefined)
const extractCompName = (ts: TsModule, n: TsNode): string | undefined => (ts.isVariableDeclaration(n) ? hasPascalName(ts, n) : declCompName(ts, n))

export const componentNameOf = (ts: TsModule, node: TsNode): string => {
  let cur: TsNode | undefined = node
  while (cur !== undefined) {
    const found = extractCompName(ts, cur)
    if (found !== undefined) return found
    cur = cur.parent
  }
  return "<module>"
}

const bindingIdText = (ts: TsModule, el: import("typescript").ArrayBindingElement | undefined): string | undefined =>
  el !== undefined && ts.isBindingElement(el) && ts.isIdentifier(el.name) ? el.name.text : undefined
const secondBindingId = (ts: TsModule, pat: import("typescript").BindingName): string | undefined =>
  ts.isArrayBindingPattern(pat) ? bindingIdText(ts, pat.elements[1]) : undefined
const transitionSecondArg = (ts: TsModule, decl: import("typescript").VariableDeclaration): string | undefined => {
  const init = decl.initializer
  const ok = init !== undefined && ts.isCallExpression(init) && isNamedHook(fastCalleeName(ts, init.expression), "useTransition")
  return ok ? secondBindingId(ts, decl.name) : undefined
}
const recordUseTransition = (ts: TsModule, decl: import("typescript").VariableDeclaration, out: Set<string>): void => {
  const second = transitionSecondArg(ts, decl)
  if (second !== undefined) out.add(second)
}

export const collectTransitionBindings = (ts: TsModule, sf: TsSourceFile): Set<string> => {
  const names = new Set<string>(["startTransition"])
  const visit = (node: TsNode): void => {
    if (ts.isVariableDeclaration(node)) recordUseTransition(ts, node, names)
    eachChild(ts, node, visit)
  }
  visit(sf)
  return names
}

export const shouldSkipFn = (ts: TsModule, stopFn: boolean, node: TsNode, root: TsNode): boolean => stopFn && node !== root && isFnNode(ts, node)

export const someSubtree = (ts: TsModule, root: TsNode, stopFn: boolean, match: (n: TsNode) => boolean): boolean => {
  let found = false
  const step = (node: TsNode): void => {
    if (shouldSkipFn(ts, stopFn, node, root)) return
    if (match(node)) found = true
    else eachChild(ts, node, visit)
  }
  const visit = (node: TsNode): void => {
    if (!found) step(node)
  }
  visit(root)
  return found
}

export const hasAwaitInSubtree = (ts: TsModule, root: TsNode): boolean => someSubtree(ts, root, true, (n) => ts.isAwaitExpression(n))

const matchSetterCall = (ctx: ScanCtx, n: CallExpr): { readonly name: string; readonly line: number } | "stop" | undefined => {
  const callee = fastCalleeName(ctx.ts, n.expression)
  if (isTransitionName(callee, ctx.transitionNames)) return "stop"
  return SETTER_RE.test(callee) ? { name: callee, line: lineOf(ctx.sf, n) } : undefined
}

const hasDirectSetter = (ctx: ScanCtx, node: TsNode): { readonly name: string; readonly line: number } | undefined => {
  let hit: { name: string; line: number } | undefined
  const step = (n: TsNode): void => {
    const r = ctx.ts.isCallExpression(n) ? matchSetterCall(ctx, n) : undefined
    if (r === "stop") return
    if (r !== undefined) hit = r
    else eachChild(ctx.ts, n, walk)
  }
  const walk = (n: TsNode): void => {
    if (hit === undefined && !isFnNode(ctx.ts, n)) step(n)
  }
  walk(node)
  return hit
}

const hasRewrapCall = (ctx: ScanCtx, node: TsNode): boolean =>
  someSubtree(ctx.ts, node, true, (n) => ctx.ts.isCallExpression(n) && isTransitionName(fastCalleeName(ctx.ts, n.expression), ctx.transitionNames))

const stepOfStmt = (ctx: ScanCtx, stmt: TsNode): LoweredAsyncStep[] => {
  const steps: LoweredAsyncStep[] = []
  if (hasAwaitInSubtree(ctx.ts, stmt)) steps.push("AwaitBoundary")
  if (hasRewrapCall(ctx, stmt)) steps.push("RewrapTransitionWrite")
  else if (hasDirectSetter(ctx, stmt) !== undefined) steps.push("SyncWrite")
  return steps
}

type TransOb = { readonly paths: TransitionPathSpec[]; readonly meta: Map<string, { readonly name: string; readonly line: number; readonly branch: string }> }

const recordOneTransPath = (ctx: ScanCtx, node: TsNode, steps: readonly LoweredAsyncStep[], branch: string, obs: TransOb): void => {
  const id = `TransPath_${obs.paths.length}`
  obs.paths.push({ id, steps })
  const hit = hasDirectSetter(ctx, node)
  if (hit !== undefined) obs.meta.set(id, { name: hit.name, line: hit.line, branch })
}

const pushBranchPaths = (ctx: ScanCtx, st: import("typescript").IfStatement, prefix: readonly LoweredAsyncStep[], obs: TransOb, comp: string): void => {
  const label = st.expression.getText(ctx.sf).trim() || comp
  recordOneTransPath(ctx, st.thenStatement, [...prefix, ...stepOfStmt(ctx, st.thenStatement)], label, obs)
  if (st.elseStatement !== undefined) recordOneTransPath(ctx, st.elseStatement, [...prefix, ...stepOfStmt(ctx, st.elseStatement)], `else (${label})`, obs)
}

const pushTryPaths = (ctx: ScanCtx, st: import("typescript").TryStatement, prefix: readonly LoweredAsyncStep[], obs: TransOb): void => {
  obs.paths.push({ id: `TransPath_${obs.paths.length}`, steps: [...prefix, ...stepOfStmt(ctx, st.tryBlock)] })
  if (st.catchClause !== undefined) recordOneTransPath(ctx, st.catchClause.block, [...prefix, ...stepOfStmt(ctx, st.catchClause.block)], "catch", obs)
}

const runIfBlock = (ctx: ScanCtx, st: import("typescript").IfStatement, acc: { prefix: LoweredAsyncStep[]; branched: boolean }, obs: TransOb, comp: string): void => {
  acc.branched = true
  pushBranchPaths(ctx, st, acc.prefix, obs, comp)
}

const runTryBlock = (ctx: ScanCtx, st: import("typescript").TryStatement, acc: { prefix: LoweredAsyncStep[]; branched: boolean }, obs: TransOb): void => {
  acc.branched = true
  pushTryPaths(ctx, st, acc.prefix, obs)
}

const stepTransStmt = (ctx: ScanCtx, st: TsNode, acc: { prefix: LoweredAsyncStep[]; branched: boolean }, obs: TransOb, comp: string): void => {
  if (ctx.ts.isIfStatement(st)) return runIfBlock(ctx, st, acc, obs, comp)
  if (ctx.ts.isTryStatement(st)) return runTryBlock(ctx, st, acc, obs)
  acc.prefix = [...acc.prefix, ...stepOfStmt(ctx, st)]
}

const shouldRecordLinear = (acc: { readonly prefix: readonly LoweredAsyncStep[]; readonly branched: boolean }): boolean => !acc.branched && acc.prefix.length > 0

const collectAsyncTransitionPaths = (ctx: ScanCtx, fn: FnLike, comp: string, obs: TransOb): void => {
  if (fn.body === undefined || !ctx.ts.isBlock(fn.body)) return
  const acc = { prefix: [] as LoweredAsyncStep[], branched: false }
  fn.body.statements.forEach((st) => stepTransStmt(ctx, st, acc, obs, comp))
  if (shouldRecordLinear(acc)) recordOneTransPath(ctx, fn.body, acc.prefix, "async body", obs)
}

const maybeCollectTransArg = (ctx: ScanCtx, n: CallExpr, transitionNames: ReadonlySet<string>, obs: TransOb): void => {
  const arg = isCallWithArg(ctx.ts, n, (c) => isTransitionName(c, transitionNames))
  if (arg !== undefined && isFnNode(ctx.ts, arg) && isAsyncNode(ctx.ts, arg)) collectAsyncTransitionPaths(ctx, arg, componentNameOf(ctx.ts, n), obs)
}

const collectFileTransitionObs = (ts: TsModule, sf: TsSourceFile, file: string, transitionNames: ReadonlySet<string>, obs: TransOb): void => {
  const ctx: ScanCtx = { ts, sf, file, transitionNames, topFns: new Map(), hasErrorBoundary: false, hasRouteCue: false, findings: [] }
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) maybeCollectTransArg(ctx, n, transitionNames, obs)
    eachChild(ts, n, visit)
  }
  visit(sf)
}

const maybeEmitTransFinding = (
  file: string,
  id: string,
  m: { readonly name: string; readonly line: number; readonly branch: string },
  failed: ReadonlySet<string>,
  findings: ReactTreeDeepFinding[]
): void => {
  if (!failed.has(id) || findings.some((f) => f.file === file && f.line === m.line && f.code === "react-transition-post-await-scope-loss")) return
  findings.push({
    ...mkFinding(
      "react-transition-post-await-scope-loss",
      m.name,
      file,
      m.line,
      `State update "${m.name}" escapes transition scope after await on branch "${m.branch}".`,
      `After await on branch "${m.branch}", StepScope becomes false so "${m.name}" runs with Urgent priority. Wrap it in startTransition(() => { ... }).`
    ),
    level: "smt-proved",
  })
}

export interface TransBatchAcc {
  readonly meta: Map<string, { readonly file: string; readonly name: string; readonly line: number; readonly branch: string }[]>
  readonly matched: Set<string>
}

export const enqueueTransitionObs = (ts: TsModule, sf: TsSourceFile, file: string, batch: SharedKernelBatch, acc: TransBatchAcc): void => {
  const obs: TransOb = { paths: [], meta: new Map() }
  collectFileTransitionObs(ts, sf, file, collectTransitionBindings(ts, sf), obs)
  const kb = batch.forKernel("react/TransitionsSuspense")
  for (const p of obs.paths) {
    const id = kb.add(`transPath:${p.steps.join(",")}`, "TransPath", (lid) => emitTransPath({ ...p, id: lid }))
    const m = obs.meta.get(p.id)
    if (m !== undefined) pushMeta(acc.meta, id, { file, ...m })
  }
  acc.matched.add(file)
}

export const applyBatchedTransFindings = (failed: ReadonlySet<string>, acc: TransBatchAcc, findings: ReactTreeDeepFinding[]): void => {
  acc.meta.forEach((metas, id) => {
    for (const m of metas) maybeEmitTransFinding(m.file, id, m, failed, findings)
  })
}

export { failedMemberSet }

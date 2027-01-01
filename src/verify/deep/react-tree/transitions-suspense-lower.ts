// Bayleaf lowering and shared AST traversal helpers for React 19 transitions and Suspense verification.
import { lineOf, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import { emitTransitionCfg, failedMemberSet, type LoweredAsyncStep } from "./bayleaf-lower"
import { formatReactiveCounterexample, type TransitionBranchSpec } from "../../symbolic-reactive"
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

export const isFnNode = (ts: TsModule, n: TsNode): n is FnLike => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
export const isNamedHook = (callee: string, hook: string): boolean => callee === hook || callee === `React.${hook}`
export const isTransitionName = (callee: string, names: ReadonlySet<string>): boolean => callee === "startTransition" || callee === "React.startTransition" || names.has(callee)
export const isAsyncNode = (ts: TsModule, node: TsNode): boolean =>
  (ts.canHaveModifiers(node) ? (ts.getModifiers(node) ?? []) : []).some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
const isPascalId = (ts: TsModule, node: TsNode | undefined): node is import("typescript").Identifier => node !== undefined && ts.isIdentifier(node) && PASCAL_RE.test(node.text)
export const isCallWithArg = (ts: TsModule, call: CallExpr, pred: (c: string) => boolean): TsExpression | undefined =>
  pred(fastCalleeName(ts, call.expression)) ? call.arguments[0] : undefined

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
    ts.forEachChild(node, visit)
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
    else ts.forEachChild(node, visit)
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
    else ctx.ts.forEachChild(n, walk)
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

interface TransCfgGroup {
  readonly id: string
  readonly subject: string
  readonly branches: TransitionBranchSpec[]
  readonly hits: { readonly name: string; readonly line: number; readonly branch: string }[]
}
type TransOb = { readonly groups: TransCfgGroup[] }

const recordOneTransPath = (ctx: ScanCtx, node: TsNode, steps: readonly LoweredAsyncStep[], branch: string, group: TransCfgGroup): void => {
  group.branches.push({ label: branch, steps })
  const hit = hasDirectSetter(ctx, node)
  if (hit !== undefined) group.hits.push({ name: hit.name, line: hit.line, branch })
}

const truncateLabel = (raw: string, fallback: string): string => {
  const flat = raw.replace(/\s+/g, " ").trim()
  if (flat.length === 0) return fallback
  return flat.length > 60 ? `${flat.slice(0, 57)}...` : flat
}

const pushBranchPaths = (ctx: ScanCtx, st: import("typescript").IfStatement, prefix: readonly LoweredAsyncStep[], group: TransCfgGroup, comp: string): void => {
  const label = truncateLabel(st.expression.getText(ctx.sf), comp)
  recordOneTransPath(ctx, st.thenStatement, [...prefix, ...stepOfStmt(ctx, st.thenStatement)], label, group)
  if (st.elseStatement !== undefined) recordOneTransPath(ctx, st.elseStatement, [...prefix, ...stepOfStmt(ctx, st.elseStatement)], `else (${label})`, group)
}

const pushTryPaths = (ctx: ScanCtx, st: import("typescript").TryStatement, prefix: readonly LoweredAsyncStep[], group: TransCfgGroup): void => {
  group.branches.push({ label: "try", steps: [...prefix, ...stepOfStmt(ctx, st.tryBlock)] })
  if (st.catchClause !== undefined) recordOneTransPath(ctx, st.catchClause.block, [...prefix, ...stepOfStmt(ctx, st.catchClause.block)], "catch", group)
}

const runIfBlock = (ctx: ScanCtx, st: import("typescript").IfStatement, acc: { prefix: LoweredAsyncStep[]; branched: boolean }, group: TransCfgGroup, comp: string): void => {
  acc.branched = true
  pushBranchPaths(ctx, st, acc.prefix, group, comp)
}

const runTryBlock = (ctx: ScanCtx, st: import("typescript").TryStatement, acc: { prefix: LoweredAsyncStep[]; branched: boolean }, group: TransCfgGroup): void => {
  acc.branched = true
  pushTryPaths(ctx, st, acc.prefix, group)
}

const stepTransStmt = (ctx: ScanCtx, st: TsNode, acc: { prefix: LoweredAsyncStep[]; branched: boolean }, group: TransCfgGroup, comp: string): void => {
  if (ctx.ts.isIfStatement(st)) return runIfBlock(ctx, st, acc, group, comp)
  if (ctx.ts.isTryStatement(st)) return runTryBlock(ctx, st, acc, group)
  acc.prefix = [...acc.prefix, ...stepOfStmt(ctx, st)]
}

const shouldRecordLinear = (acc: { readonly prefix: readonly LoweredAsyncStep[]; readonly branched: boolean }): boolean => !acc.branched && acc.prefix.length > 0

const collectAsyncTransitionPaths = (ctx: ScanCtx, fn: FnLike, comp: string, obs: TransOb): void => {
  if (fn.body === undefined || !ctx.ts.isBlock(fn.body)) return
  const group: TransCfgGroup = { id: `VerifyTransition_${obs.groups.length}`, subject: comp, branches: [], hits: [] }
  const acc = { prefix: [] as LoweredAsyncStep[], branched: false }
  fn.body.statements.forEach((st) => stepTransStmt(ctx, st, acc, group, comp))
  if (shouldRecordLinear(acc)) recordOneTransPath(ctx, fn.body, acc.prefix, "async body", group)
  if (group.branches.length > 0) obs.groups.push(group)
}

const maybeCollectTransArg = (ctx: ScanCtx, n: CallExpr, transitionNames: ReadonlySet<string>, obs: TransOb): void => {
  const arg = isCallWithArg(ctx.ts, n, (c) => isTransitionName(c, transitionNames))
  if (arg !== undefined && isFnNode(ctx.ts, arg) && isAsyncNode(ctx.ts, arg)) collectAsyncTransitionPaths(ctx, arg, componentNameOf(ctx.ts, n), obs)
}

const collectFileTransitionObs = (ts: TsModule, sf: TsSourceFile, file: string, transitionNames: ReadonlySet<string>, obs: TransOb): void => {
  const ctx: ScanCtx = { ts, sf, file, transitionNames, topFns: new Map(), hasErrorBoundary: false, hasRouteCue: false, findings: [] }
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n)) maybeCollectTransArg(ctx, n, transitionNames, obs)
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const maybeEmitTransFinding = (
  file: string,
  id: string,
  m: { readonly name: string; readonly line: number; readonly branch: string; readonly labels: readonly string[] },
  failed: ReadonlySet<string>,
  rawCe: string | undefined,
  findings: ReactTreeDeepFinding[]
): void => {
  if (!failed.has(id) || findings.some((f) => f.file === file && f.line === m.line && f.code === "react-transition-post-await-scope-loss")) return
  const ce =
    formatReactiveCounterexample(rawCe, {
      kind: "transition",
      subject: m.name,
      branchLabels: m.labels,
      fallback: `After await on branch "${m.branch}", the transition scope is lost, so "${m.name}" runs as an urgent update. Wrap it in startTransition(() => { ... }).`,
    }) ?? `After await on branch "${m.branch}", the transition scope is lost, so "${m.name}" runs as an urgent update. Wrap it in startTransition(() => { ... }).`
  findings.push({
    ...mkFinding("react-transition-post-await-scope-loss", m.name, file, m.line, `State update "${m.name}" escapes transition scope after await on branch "${m.branch}".`, ce),
    level: "smt-proved",
  })
}

export interface TransBatchAcc {
  readonly meta: Map<string, { readonly file: string; readonly name: string; readonly line: number; readonly branch: string; readonly labels: readonly string[] }[]>
  readonly matched: Set<string>
  hasSymbolic: boolean
}

export const enqueueTransitionObs = (ts: TsModule, sf: TsSourceFile, file: string, batch: SharedKernelBatch, acc: TransBatchAcc): void => {
  const obs: TransOb = { groups: [] }
  collectFileTransitionObs(ts, sf, file, collectTransitionBindings(ts, sf), obs)
  const kb = batch.forKernel("react/TransitionsSuspense")
  for (const g of obs.groups) {
    const sig = `transCfg:${g.branches.map((b) => `${b.label}=${b.steps.join(",")}`).join("|")}`
    const id = kb.add(sig, "VerifyTransition", (lid) => emitTransitionCfg(lid, g.subject, g.branches))
    const labels = g.branches.map((b) => b.label)
    acc.hasSymbolic = true
    for (const hit of g.hits) pushMeta(acc.meta, id, { file, ...hit, labels })
  }
  acc.matched.add(file)
}

export const applyBatchedTransFindings = (failed: ReadonlySet<string>, acc: TransBatchAcc, findings: ReactTreeDeepFinding[], rawCe?: string): void => {
  acc.meta.forEach((metas, id) => {
    for (const m of metas) maybeEmitTransFinding(m.file, id, m, failed, rawCe, findings)
  })
}

export { failedMemberSet }

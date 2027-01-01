// Async tracking-loss extraction helpers for Svelte 5 $effect blocks.
import type { AsyncBoundaryOp } from "../../verify/symbolic-reactive"
import { collectSvelteAsyncBranches, isReadIdent } from "./extract-checks"

type TS = typeof import("../../lang/ts")
type N = import("../../lang/ts").Node
type Expr = import("../../lang/ts").Expression
type FnNode = import("../../lang/ts").ArrowFunction | import("../../lang/ts").FunctionExpression | import("../../lang/ts").FunctionDeclaration

interface AsyncScanResult {
  awaitLine: number | undefined
  preAwaitReads: number
  postAwaitReads: Array<{ readonly name: string; readonly line: number }>
  postAwaitCleanupLine: number | undefined
}

export interface AsyncObligationInput {
  readonly ruleId: "svelte/effect-async-tracking-loss"
  readonly file: string
  readonly line: number
  readonly status: "safe" | "violation"
  readonly subject: string
  readonly message: string
  readonly counterexample?: string
  readonly detail: {
    readonly kind: "async-boundary"
    readonly preAwaitReads: number
    readonly postAwaitReads: number
    readonly postAwaitCleanup: boolean
    readonly branches?: readonly import("../../verify/symbolic-reactive").AsyncBoundaryBranchSpec[]
  }
}

export interface SvelteAsyncContext {
  readonly file: string
  readonly ts: TS
  readonly getLine: (node: N) => number
  readonly isFn: (ts: TS, node: N) => node is FnNode
  readonly isAsyncFn: (ts: TS, fn: import("../../lang/ts").FunctionLikeDeclarationBase) => boolean
  readonly isUntrack: (ts: TS, node: N) => boolean
  readonly isReactive: (name: string) => boolean
  readonly pushOb: (ob: AsyncObligationInput) => void
}

const unwrapParens = (ts: TS, expr: Expr): Expr => (ts.isParenthesizedExpression(expr) ? unwrapParens(ts, expr.expression) : expr)

const recordAsyncRead = (ctx: SvelteAsyncContext, name: string, node: N, state: AsyncScanResult): void => {
  if (state.awaitLine === undefined) state.preAwaitReads += 1
  else state.postAwaitReads.push({ name, line: ctx.getLine(node) })
}

const maybeRecordAsyncIdent = (ctx: SvelteAsyncContext, node: N, state: AsyncScanResult): void => {
  if (isReadIdent(ctx.ts, node) && ctx.isReactive(node.text)) recordAsyncRead(ctx, node.text, node, state)
}

const scanAsyncExpr = (ctx: SvelteAsyncContext, node: N, state: AsyncScanResult): void => {
  if (ctx.isUntrack(ctx.ts, node) || ctx.isFn(ctx.ts, node)) return
  if (ctx.ts.isAwaitExpression(node)) {
    scanAsyncExpr(ctx, node.expression, state)
    state.awaitLine ??= ctx.getLine(node)
    return
  }
  maybeRecordAsyncIdent(ctx, node, state)
  ctx.ts.forEachChild(node, (child) => scanAsyncExpr(ctx, child, state))
}

const isPostAwaitReturn = (ts: TS, node: N, state: AsyncScanResult): boolean => ts.isReturnStatement(node) && node.expression !== undefined && state.awaitLine !== undefined

const scanAsyncBody = (ctx: SvelteAsyncContext, body: N): AsyncScanResult => {
  const state: AsyncScanResult = { awaitLine: undefined, preAwaitReads: 0, postAwaitReads: [], postAwaitCleanupLine: undefined }
  const visit = (node: N): void => {
    if (ctx.isFn(ctx.ts, node)) return
    if (isPostAwaitReturn(ctx.ts, node, state)) {
      state.postAwaitCleanupLine = ctx.getLine(node)
      return
    }
    if (ctx.ts.isBlock(node)) {
      node.statements.forEach(visit)
      return
    }
    scanAsyncExpr(ctx, node, state)
  }
  visit(body)
  return state
}

const asAsyncIife = (ctx: SvelteAsyncContext, node: N): FnNode | undefined => {
  if (!ctx.ts.isCallExpression(node)) return undefined
  const callee = unwrapParens(ctx.ts, node.expression)
  return ctx.isFn(ctx.ts, callee) && ctx.isAsyncFn(ctx.ts, callee) ? callee : undefined
}

const findAsyncIifes = (ctx: SvelteAsyncContext, body: N): FnNode[] => {
  const out: FnNode[] = []
  const visit = (node: N): void => {
    const iife = asAsyncIife(ctx, node)
    if (iife !== undefined) {
      out.push(iife)
      return
    }
    if (ctx.isFn(ctx.ts, node)) return
    ctx.ts.forEachChild(node, visit)
  }
  visit(body)
  return out
}

const asyncViolationMeta = (scan: AsyncScanResult, awaitLine: number): { readonly line: number; readonly kindMsg: string } => {
  const postRead = scan.postAwaitReads[0]
  return { line: postRead?.line ?? scan.postAwaitCleanupLine ?? awaitLine, kindMsg: postRead !== undefined ? `reads "${postRead.name}"` : "registers a cleanup return" }
}

const scanBranchReads = (ctx: SvelteAsyncContext, n: N, after: boolean) => {
  const st: AsyncScanResult = { awaitLine: after ? 1 : undefined, preAwaitReads: 0, postAwaitReads: [], postAwaitCleanupLine: undefined }
  const ops: AsyncBoundaryOp[] = after ? ["await"] : []
  const visit = (node: N): void => {
    if (ctx.isUntrack(ctx.ts, node) || ctx.isFn(ctx.ts, node)) return
    if (ctx.ts.isAwaitExpression(node)) {
      visit(node.expression)
      st.awaitLine ??= ctx.getLine(node)
      ops.push("await")
      return
    }
    if (isPostAwaitReturn(ctx.ts, node, st)) {
      st.postAwaitCleanupLine = ctx.getLine(node)
      ops.push("cleanup")
      return
    }
    if (isReadIdent(ctx.ts, node) && ctx.isReactive(node.text)) {
      recordAsyncRead(ctx, node.text, node, st)
      ops.push("read")
    }
    ctx.ts.forEachChild(node, visit)
  }
  visit(n)
  return { pre: st.preAwaitReads, post: st.postAwaitReads.length, postCleanup: st.postAwaitCleanupLine !== undefined, ops }
}

const reportAsyncScan = (ctx: SvelteAsyncContext, scan: AsyncScanResult, effectLine: number, body: N): void => {
  if (scan.awaitLine === undefined) return
  const branches = collectSvelteAsyncBranches(ctx.ts, body, `$effect@${effectLine}`, (n, after) => scanBranchReads(ctx, n, after))
  if (scan.postAwaitReads.length === 0 && scan.postAwaitCleanupLine === undefined)
    return ctx.pushOb({
      ruleId: "svelte/effect-async-tracking-loss",
      file: ctx.file,
      line: scan.awaitLine,
      status: "safe",
      subject: `$effect@${effectLine}`,
      message: "All rune reads in async $effect occur before await.",
      detail: { kind: "async-boundary", preAwaitReads: scan.preAwaitReads, postAwaitReads: 0, postAwaitCleanup: false, branches },
    })
  const postCleanup = scan.postAwaitCleanupLine !== undefined
  const meta = asyncViolationMeta(scan, scan.awaitLine)
  ctx.pushOb({
    ruleId: "svelte/effect-async-tracking-loss",
    file: ctx.file,
    line: meta.line,
    status: "violation",
    subject: scan.postAwaitReads[0]?.name ?? `$effect@${effectLine}`,
    message: `$effect ${meta.kindMsg} after await (line ${scan.awaitLine}), where Svelte 5 no longer tracks dependencies or teardown.`,
    counterexample: `await at line ${scan.awaitLine} exits synchronous tracking; ${meta.kindMsg} at line ${meta.line} is ignored by Svelte 5.`,
    detail: { kind: "async-boundary", preAwaitReads: scan.preAwaitReads, postAwaitReads: scan.postAwaitReads.length, postAwaitCleanup: postCleanup, branches },
  })
}

const scanAsyncTarget = (ctx: SvelteAsyncContext, target: import("../../lang/ts").FunctionLikeDeclarationBase, effectLine: number): void => {
  if (target.body !== undefined) reportAsyncScan(ctx, scanAsyncBody(ctx, target.body), effectLine, target.body)
}

/** Check an async `$effect` callback or nested async IIFE for post-await rune reads or cleanup returns. */
export const checkSvelteEffectAsync = (ctx: SvelteAsyncContext, fn: import("../../lang/ts").FunctionLikeDeclarationBase, effectLine: number): void => {
  if (fn.body === undefined) return
  const targets = ctx.isAsyncFn(ctx.ts, fn) ? [fn] : findAsyncIifes(ctx, fn.body)
  for (const target of targets) scanAsyncTarget(ctx, target, effectLine)
}

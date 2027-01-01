// Browser-safe TypeScript AST extractor for SolidJS reactive owner and tracking obligations.
import { lineOf, unwrapExpr, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import {
  RESOURCE_METHODS,
  SOLID_CUE_SUBSTRINGS,
  TIMER_FNS,
  callbackBodyOf,
  collectSignals,
  collectSolidAsyncBranches,
  collectSolidCleanupBranches,
  collectSolidImports,
  containsJsx,
  emit,
  fnNameOf,
  getterCallName,
  hasGuardAncestor,
  identText,
  isAsyncFn,
  isFnLike,
  isJsxNode,
  isSolidHook,
  setterCallName,
  type AsyncScanState,
  type CallExpr,
  type EffectAccess,
  type EffectEdgeInfo,
  type EffectWrite,
  type ExtractCtx,
  type FnLike,
  type ResourceHit,
  type SolidDetailKind,
  type SolidExtractionResult,
  type SolidObligation,
  type SolidObligationKind,
  type SolidResourceKind,
  type SolidRuleId,
} from "./extract-helpers"

export type { SolidDetailKind, SolidExtractionResult, SolidObligation, SolidObligationKind, SolidResourceKind, SolidRuleId }

/** Fast substring check for whether source text may import from SolidJS. */
export const hasSolidImportCue = (code: string): boolean => SOLID_CUE_SUBSTRINGS.some((s) => code.includes(s))

const checkDestructuredParam = (ctx: ExtractCtx, fn: FnLike, compName: string): boolean => {
  const first = fn.parameters[0]
  if (first === undefined || !ctx.ts.isObjectBindingPattern(first.name)) return false
  const line = lineOf(ctx.sf, first)
  const names = first.name.elements.map((el) => identText(ctx.ts, el.name) ?? el.getText()).join(", ")
  emit(
    ctx,
    "solid/props-destructure-reactivity-loss",
    false,
    line,
    compName,
    "destructured-param",
    `Component "${compName}" destructures props ({ ${names} }), breaking SolidJS Proxy tracking.`,
    {
      counterexample: `At ${ctx.file}:${line}, { ${names} } is read once in ${compName}'s parameter list; parent prop updates will not propagate.`,
      propsOps: [{ access: "DestructuredParam", site: "TopLevelBody" }],
    }
  )
  return true
}

const scanTopLevelRead = (ctx: ExtractCtx, node: TsNode, compName: string, hits: string[]): void => {
  if (isFnLike(ctx.ts, node) || isJsxNode(ctx.ts, node)) return
  const g = getterCallName(ctx, node)
  if (g !== undefined) {
    const line = lineOf(ctx.sf, node)
    hits.push(g)
    emit(
      ctx,
      "solid/props-destructure-reactivity-loss",
      false,
      line,
      g,
      "top-level-signal",
      `Component "${compName}" calls signal getter "${g}()" at top level outside JSX, effect, or memo.`,
      {
        counterexample: `At ${ctx.file}:${line}, ${g}() captures a one-time snapshot during ${compName} mount and stops updating reactively.`,
        propsOps: [{ access: "TopLevelSignalRead", site: "TopLevelBody" }],
      }
    )
  }
  ctx.ts.forEachChild(node, (child) => scanTopLevelRead(ctx, child, compName, hits))
}

const isPropsRead = (ts: TsModule, n: TsNode, propsName: string | undefined): boolean =>
  propsName !== undefined && ts.isPropertyAccessExpression(n) && identText(ts, n.expression) === propsName
const isTrackedNode = (ctx: ExtractCtx, n: TsNode, propsName: string | undefined): boolean => isPropsRead(ctx.ts, n, propsName) || getterCallName(ctx, n) !== undefined
const hasTrackedAccess = (ctx: ExtractCtx, body: TsNode, propsName: string | undefined): boolean => {
  let found = false
  const step = (n: TsNode, next: boolean): void => {
    if (next && isTrackedNode(ctx, n, propsName)) found = true
    else ctx.ts.forEachChild(n, (c) => visit(c, next))
  }
  const visit = (n: TsNode, active: boolean): void => {
    if (!found) step(n, active || ctx.ts.isJsxExpression(n) || isFnLike(ctx.ts, n))
  }
  visit(body, false)
  return found
}

const isComponentFn = (ts: TsModule, fn: FnLike, name: string | undefined): name is string =>
  name !== undefined && /^[A-Z]/.test(name) && fn.body !== undefined && containsJsx(ts, fn.body)
const emitTrackedIfClean = (ctx: ExtractCtx, fn: FnLike, name: string, clean: boolean): void => {
  if (!clean || !hasTrackedAccess(ctx, fn.body!, identText(ctx.ts, fn.parameters[0]?.name))) return
  emit(
    ctx,
    "solid/props-destructure-reactivity-loss",
    true,
    lineOf(ctx.sf, fn),
    name,
    "tracked-access",
    `Component "${name}" preserves SolidJS reactive tracking on props/signal reads.`,
    { propsOps: [{ access: "TrackedPropAccess", site: "ReactiveTracking" }] }
  )
}
const inspectComponent = (ctx: ExtractCtx, fn: FnLike): void => {
  const name = fnNameOf(ctx.ts, fn)
  if (!isComponentFn(ctx.ts, fn, name) || fn.body === undefined) return
  const badParam = checkDestructuredParam(ctx, fn, name)
  const hits: string[] = []
  ctx.ts.forEachChild(fn.body, (child) => scanTopLevelRead(ctx, child, name, hits))
  emitTrackedIfClean(ctx, fn, name, !badParam && hits.length === 0)
}

const recordIdentAccess = (ctx: ExtractCtx, name: string, call: CallExpr, root: TsNode, inUntrack: boolean, reads: string[], writes: EffectWrite[]): void => {
  if (!inUntrack && ctx.env.getters.has(name)) reads.push(name)
  const paired = ctx.env.setterToGetter.get(name)
  if (paired !== undefined) writes.push({ sig: paired, line: lineOf(ctx.sf, call), guarded: hasGuardAncestor(ctx.ts, call, root) })
}
const recordCallAccess = (ctx: ExtractCtx, call: CallExpr, root: TsNode, inUntrack: boolean, reads: string[], writes: EffectWrite[]): void => {
  const name = identText(ctx.ts, unwrapExpr(ctx.ts, call.expression))
  if (name !== undefined) recordIdentAccess(ctx, name, call, root, inUntrack, reads, writes)
}

const collectEffectAccess = (ctx: ExtractCtx, root: TsNode): EffectAccess => {
  const reads: string[] = []
  const writes: EffectWrite[] = []
  let hasCleanup = false
  const visitCall = (n: CallExpr, inUntrack: boolean): void => {
    if (isSolidHook(ctx, n.expression, "onCleanup")) {
      hasCleanup = true
      return
    }
    if (isSolidHook(ctx, n.expression, "untrack")) {
      ctx.ts.forEachChild(n, (c) => visit(c, true))
      return
    }
    recordCallAccess(ctx, n, root, inUntrack, reads, writes)
    ctx.ts.forEachChild(n, (c) => visit(c, inUntrack))
  }
  const visit = (n: TsNode, inUntrack: boolean): void => {
    if (ctx.ts.isCallExpression(n)) visitCall(n, inUntrack)
    else ctx.ts.forEachChild(n, (c) => visit(c, inUntrack))
  }
  visit(root, false)
  return { reads, writes, hasCleanup }
}

const classifyResource = (ts: TsModule, call: CallExpr): SolidResourceKind | undefined => {
  const callee = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(callee)) return TIMER_FNS.has(callee.text) ? "timer" : undefined
  return ts.isPropertyAccessExpression(callee) ? RESOURCE_METHODS[callee.name.text] : undefined
}
const collectResources = (ctx: ExtractCtx, root: TsNode): readonly ResourceHit[] => {
  const out: ResourceHit[] = []
  const onCall = (n: CallExpr): void => {
    if (isSolidHook(ctx, n.expression, "onCleanup")) return
    const kind = classifyResource(ctx.ts, n)
    if (kind !== undefined) out.push({ kind, symbol: unwrapExpr(ctx.ts, n.expression).getText(ctx.sf), line: lineOf(ctx.sf, n) })
    ctx.ts.forEachChild(n, visit)
  }
  const visit = (n: TsNode): void => {
    if (ctx.ts.isCallExpression(n)) onCall(n)
    else ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return out
}

const scanSolidAsyncBranch = (ctx: ExtractCtx, root: TsNode, initialAfter: boolean) => {
  let after = initialAfter
  let pre = 0
  let post = 0
  let postCleanup = false
  const visit = (n: TsNode): void => {
    if (ctx.ts.isAwaitExpression(n)) {
      visit(n.expression)
      after = true
      return
    }
    if (ctx.ts.isCallExpression(n)) {
      if (isSolidHook(ctx, n.expression, "onCleanup") && after) postCleanup = true
      if (getterCallName(ctx, n) !== undefined) {
        if (after) post += 1
        else pre += 1
      }
    }
    ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return { pre, post, postCleanup }
}
const flagAsyncCall = (ctx: ExtractCtx, call: CallExpr, state: AsyncScanState, asyncBranches: NonNullable<SolidObligation["asyncBranches"]>): void => {
  const line = lineOf(ctx.sf, call)
  if (isSolidHook(ctx, call.expression, "onCleanup")) {
    state.bad = true
    emit(ctx, "solid/async-owner-loss", false, line, "onCleanup", "async-cleanup", "Calling onCleanup() after await executes with a null SolidJS Owner and never runs teardown.", {
      counterexample: `At ${ctx.file}:${line}, onCleanup() runs after await where SolidJS getOwner() is null.`,
      asyncBranches,
    })
    return
  }
  const g = getterCallName(ctx, call)
  if (g === undefined) return
  state.bad = true
  emit(ctx, "solid/async-owner-loss", false, line, g, "async-read", `Reading signal "${g}()" after await loses reactive tracking because SolidJS Owner is null.`, {
    counterexample: `At ${ctx.file}:${line}, ${g}() executes in a microtask after await with no active tracking scope.`,
    asyncBranches,
  })
}
const checkAsyncNode = (ctx: ExtractCtx, n: TsNode, state: AsyncScanState, asyncBranches: NonNullable<SolidObligation["asyncBranches"]>): void => {
  if (ctx.ts.isAwaitExpression(n)) {
    checkAsyncNode(ctx, n.expression, state, asyncBranches)
    state.seenAwait = true
    return
  }
  if (state.seenAwait && ctx.ts.isCallExpression(n)) flagAsyncCall(ctx, n, state, asyncBranches)
  ctx.ts.forEachChild(n, (c) => checkAsyncNode(ctx, c, state, asyncBranches))
}
const inspectAsyncOwner = (ctx: ExtractCtx, fn: FnLike): void => {
  if (!isAsyncFn(ctx.ts, fn) || fn.body === undefined) return
  const asyncBranches = collectSolidAsyncBranches(ctx.ts, ctx.sf, fn.body, "async-scope", (n, after) => scanSolidAsyncBranch(ctx, n, after))
  const state: AsyncScanState = { seenAwait: false, bad: false }
  checkAsyncNode(ctx, fn.body, state, asyncBranches)
  if (!state.bad) {
    emit(
      ctx,
      "solid/async-owner-loss",
      true,
      lineOf(ctx.sf, fn),
      "async-scope",
      "pre-await-owner",
      "Async reactive callback accesses signals and onCleanup only before the first await.",
      { asyncBranches }
    )
  }
}

const effectSymbolOf = (access: EffectAccess): string => access.writes[0]?.sig ?? access.reads[0] ?? "effect"
const recordEffectCycles = (ctx: ExtractCtx, access: EffectAccess, line: number): void => {
  const readSet = new Set(access.reads)
  const selfHits = access.writes.filter((w) => readSet.has(w.sig) && !w.guarded)
  selfHits.forEach((w) =>
    emit(ctx, "solid/effect-signal-cycle", false, w.line, w.sig, "direct-cycle", `createEffect reads and writes signal "${w.sig}" without untrack() or a converging guard.`, {
      hasGuard: false,
      counterexample: `At ${ctx.file}:${w.line}, updating "${w.sig}" re-triggers the same effect unconditionally, causing an infinite reactive loop.`,
    })
  )
  access.writes.forEach((w) => readSet.forEach((r) => (r !== w.sig ? ctx.edges.push({ line: w.line, readSig: r, writeSig: w.sig, guarded: w.guarded }) : undefined)))
  if (selfHits.length > 0 || access.reads.length + access.writes.length === 0) return
  emit(ctx, "solid/effect-signal-cycle", true, line, effectSymbolOf(access), "acyclic-effect", "createEffect signal dependencies do not form an unguarded self-cycle.", {
    hasGuard: access.writes.some((w) => w.guarded),
  })
}

const pushCleanupOb = (ctx: ExtractCtx, res: ResourceHit, ok: boolean, cleanupBranches: NonNullable<SolidObligation["cleanupBranches"]>): void => {
  const detail = ok ? `createEffect pairs ${res.symbol} with onCleanup().` : `createEffect acquires ${res.kind} via "${res.symbol}" without registering onCleanup().`
  const extra = ok ? { cleanupBranches } : { counterexample: `At ${ctx.file}:${res.line}, re-running or disposing the effect leaks ${res.symbol}.`, cleanupBranches }
  emit(ctx, "solid/effect-missing-cleanup", ok, res.line, res.symbol, res.kind, detail, extra)
}
const hasSolidCleanupCall = (ctx: ExtractCtx, root: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (ctx.ts.isCallExpression(n) && isSolidHook(ctx, n.expression, "onCleanup")) {
      found = true
      return
    }
    ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}
const inspectEffect = (ctx: ExtractCtx, call: CallExpr): void => {
  const fn = callbackBodyOf(ctx.ts, call)
  if (fn === undefined || fn.body === undefined) return
  const access = collectEffectAccess(ctx, fn.body)
  recordEffectCycles(ctx, access, lineOf(ctx.sf, call))
  const cleanupBranches = collectSolidCleanupBranches(
    ctx.ts,
    ctx.sf,
    fn.body,
    (n) => collectResources(ctx, n).length > 0,
    (n) => hasSolidCleanupCall(ctx, n)
  )
  collectResources(ctx, fn.body).forEach((res) => pushCleanupOb(ctx, res, access.hasCleanup, cleanupBranches))
  inspectAsyncOwner(ctx, fn)
}

const findMemoWrites = (ctx: ExtractCtx, root: TsNode): readonly { readonly setter: string; readonly line: number }[] => {
  const hits: { setter: string; line: number }[] = []
  const onCall = (n: CallExpr): void => {
    if (isSolidHook(ctx, n.expression, "onCleanup")) return
    const setter = setterCallName(ctx, n)
    if (setter !== undefined) hits.push({ setter, line: lineOf(ctx.sf, n) })
    ctx.ts.forEachChild(n, visit)
  }
  const visit = (n: TsNode): void => {
    if (ctx.ts.isCallExpression(n)) onCall(n)
    else ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return hits
}
const collectMemoBranches = (ctx: ExtractCtx, root: TsNode): readonly { readonly label: string; readonly reads: number; readonly writes: number }[] => {
  const out: { label: string; reads: number; writes: number }[] = []
  const visit = (n: TsNode): void => {
    if (ctx.ts.isIfStatement(n)) {
      const label = n.expression.getText(ctx.sf).trim() || "if"
      out.push(
        { label, reads: 1, writes: findMemoWrites(ctx, n.thenStatement).length },
        { label: n.elseStatement ? `else (${label})` : `fallthrough (${label})`, reads: 1, writes: n.elseStatement ? findMemoWrites(ctx, n.elseStatement).length : 0 }
      )
      return
    }
    if (ctx.ts.isSwitchStatement(n)) {
      for (const cl of n.caseBlock.clauses) {
        const label = ctx.ts.isCaseClause(cl) ? `case ${cl.expression.getText(ctx.sf).trim()}` : "default"
        out.push({ label, reads: 1, writes: cl.statements.flatMap((st) => findMemoWrites(ctx, st)).length })
      }
      return
    }
    if (ctx.ts.isTryStatement(n)) {
      out.push({ label: "try", reads: 1, writes: findMemoWrites(ctx, n.tryBlock).length })
      if (n.catchClause !== undefined) out.push({ label: "catch", reads: 1, writes: findMemoWrites(ctx, n.catchClause.block).length })
      if (n.finallyBlock !== undefined) out.push({ label: "finally", reads: 1, writes: findMemoWrites(ctx, n.finallyBlock).length })
      return
    }
    ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return out.length > 0 ? out : [{ label: "createMemo", reads: 1, writes: findMemoWrites(ctx, root).length }]
}
const pushMemoOb = (
  ctx: ExtractCtx,
  ok: boolean,
  line: number,
  symbol: string,
  detailKind: SolidDetailKind,
  detail: string,
  branches: NonNullable<SolidObligation["branches"]>,
  counterexample?: string
): void => {
  ctx.counter += 1
  ctx.obligations.push({
    id: `memo_purity_${ctx.counter}`,
    ruleId: "solid/memo-impure-write",
    kind: "memo-purity",
    ok,
    file: ctx.file,
    line,
    symbol,
    detailKind,
    detail,
    branches,
    ...(counterexample !== undefined ? { counterexample } : {}),
  })
}
const inspectMemo = (ctx: ExtractCtx, call: CallExpr): void => {
  const fn = callbackBodyOf(ctx.ts, call)
  if (fn?.body === undefined) return
  const writes = findMemoWrites(ctx, fn.body)
  const branches = collectMemoBranches(ctx, fn.body)
  writes.forEach((w) =>
    pushMemoOb(
      ctx,
      false,
      w.line,
      w.setter,
      "impure-memo",
      `createMemo calls signal setter "${w.setter}()" during reactive derivation.`,
      branches,
      `At ${ctx.file}:${w.line}, mutating state via ${w.setter}() inside createMemo violates glitch-free memo purity.`
    )
  )
  if (writes.length === 0) pushMemoOb(ctx, true, lineOf(ctx.sf, call), "createMemo", "pure-memo", "createMemo performs no signal setter writes during evaluation.", branches)
  inspectAsyncOwner(ctx, fn)
}

const tryPushPairCycle = (ctx: ExtractCtx, e1: EffectEdgeInfo, seen: Set<string>): void => {
  const rev = ctx.edges.find((e2) => !e2.guarded && e2.readSig === e1.writeSig && e2.writeSig === e1.readSig)
  if (rev === undefined) return
  const key = [e1.readSig, e1.writeSig].sort().join("<>")
  if (seen.has(key)) return
  seen.add(key)
  emit(
    ctx,
    "solid/effect-signal-cycle",
    false,
    e1.line,
    e1.readSig,
    "two-node-cycle",
    `Two createEffect callbacks form an unguarded cycle between signals "${e1.readSig}" and "${e1.writeSig}".`,
    {
      hasGuard: false,
      partnerSymbol: e1.writeSig,
      counterexample: `At ${ctx.file}:${e1.line} and ${ctx.file}:${rev.line}, "${e1.readSig}" -> "${e1.writeSig}" -> "${e1.readSig}" loops without untrack() or a guard.`,
    }
  )
}
const detectTwoNodeCycles = (ctx: ExtractCtx): void => {
  const seen = new Set<string>()
  ctx.edges.filter((e) => !e.guarded).forEach((e) => tryPushPairCycle(ctx, e, seen))
}

const inspectCall = (ctx: ExtractCtx, call: CallExpr): void => {
  if (isSolidHook(ctx, call.expression, "createEffect")) inspectEffect(ctx, call)
  if (isSolidHook(ctx, call.expression, "createMemo")) inspectMemo(ctx, call)
}
const walkSource = (ctx: ExtractCtx, node: TsNode): void => {
  if (isFnLike(ctx.ts, node)) inspectComponent(ctx, node)
  if (ctx.ts.isCallExpression(node)) inspectCall(ctx, node)
  ctx.ts.forEachChild(node, (c) => walkSource(ctx, c))
}

/** Extract SolidJS reactive owner and tracking obligations from a single parsed source file. */
export const extractSolidFromSourceFile = (ts: TsModule, file: string, sf: TsSourceFile): SolidExtractionResult => {
  const { aliases, imports } = collectSolidImports(ts, sf)
  if (imports.length === 0) return { filesScanned: 0, obligations: [], imports: [] }
  const env = collectSignals(ts, sf, aliases)
  const ctx: ExtractCtx = { ts, sf, file, aliases, env, obligations: [], edges: [], counter: 0 }
  walkSource(ctx, sf)
  detectTwoNodeCycles(ctx)
  return { filesScanned: 1, obligations: ctx.obligations, imports }
}

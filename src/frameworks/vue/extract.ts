// TypeScript AST extractor for Vue 3 reactivity obligations across SFCs and composables.
import { getCachedAst, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { checkVueWatcherCycles, collectVueAsyncBranches, inspectVueComputedCall, isInsideReactiveCallback, isVueWriteTargetIdent, type VueSymbolicMeta } from "./extract-cycles"
import {
  CANCEL_RE,
  EFFECT_NAMES,
  HOOKS,
  MUT_METHODS,
  VUE_RULE_IDS,
  calleeSym,
  collectWrites,
  firstArg,
  firstAwaitEnd,
  isAccess,
  isAnyStateVar,
  isFn,
  isReactiveCall,
  isRefFactory,
  isRefHelper,
  isSourceExpr,
  isStepUnary,
  isStoreCall,
  isStoreExpr,
  isUnaryNode,
  mappedLine,
  paramAt,
  patNames,
  pushOb,
  reactiveRead,
  resolveSym,
  scanImports,
  unwrapFnArg,
  walkLocal,
  type CallNode,
  type FnNode,
  type ObjPat,
  type VarDecl,
  type VueCtx,
  type VueObligation,
  type VueRuleId,
  type WriteHit,
} from "./extract-helpers"
import { extractVueScriptBlocks, mapSfcLine, syntheticSfcPath } from "./sfc"

export { VUE_RULE_IDS, type VueObligation, type VueRuleId }

/** Return true when a parsed TypeScript/JavaScript source file imports `vue`, `@vue/*`, or `pinia`. */
export const hasVueImport = (ts: TsModule, sf: TsSourceFile): boolean => scanImports(ts, sf).hasVue

const emitSafeDestructure = (ctx: VueCtx, decl: VarDecl, init: TsExpression): void => {
  const arg = firstArg(ctx.ts, init)
  if (arg === undefined || !isSourceExpr(ctx, arg)) return
  const callee = (unwrapExpr(ctx.ts, init) as CallNode).expression.getText(ctx.sf)
  const names = patNames(decl.name as ObjPat, ctx.sf)
  const isStore = isStoreExpr(ctx, arg)
  pushOb(ctx, "vue/reactive-destructure-loss", decl, names, true, `Destructured "${names}" preserves reactivity via ${callee}.`, undefined, {
    kind: "destructure",
    steps: [{ isStore, usesRefHelper: true }],
  })
}

const emitUnsafeDestructure = (ctx: VueCtx, decl: VarDecl, init: TsExpression): void => {
  const names = patNames(decl.name as ObjPat, ctx.sf)
  const store = isStoreExpr(ctx, init)
  const kind = store ? "Pinia store" : "reactive() object"
  const helper = store ? "storeToRefs()" : "toRefs()"
  pushOb(
    ctx,
    "vue/reactive-destructure-loss",
    decl,
    names,
    false,
    `Destructuring "${names}" from ${kind} drops proxy tracking. Wrap with ${helper}.`,
    `After source updates from v0 to v1, destructured "${names}" still reads stale v0.`,
    { kind: "destructure", steps: [{ isStore: store, usesRefHelper: false }] }
  )
}

const checkDestructure = (ctx: VueCtx, decl: VarDecl, init: TsExpression): void => {
  if (isRefHelper(ctx, init)) return emitSafeDestructure(ctx, decl, init)
  if (isSourceExpr(ctx, init) && !isInsideReactiveCallback(ctx.ts, ctx.sf, decl, isFn, (e) => calleeSym(ctx, e))) emitUnsafeDestructure(ctx, decl, init)
}

const recordIdentBinding = (ctx: VueCtx, name: string, init: TsExpression): void => {
  if (isReactiveCall(ctx, init)) ctx.reactiveVars.add(name)
  else if (isStoreCall(ctx.ts, init)) ctx.storeVars.add(name)
  else if (isRefFactory(ctx, init)) ctx.refVars.add(name)
}

const recordVarBinding = (ctx: VueCtx, decl: VarDecl): void => {
  if (decl.initializer === undefined) return
  if (ctx.ts.isObjectBindingPattern(decl.name)) checkDestructure(ctx, decl, decl.initializer)
  else if (ctx.ts.isIdentifier(decl.name)) recordIdentBinding(ctx, decl.name.text, decl.initializer)
}

const isCleanupCall = (ctx: VueCtx, n: TsNode, cleanupParam: string | undefined): boolean => {
  if (!ctx.ts.isCallExpression(n) || !ctx.ts.isIdentifier(n.expression)) return false
  return n.expression.text === cleanupParam || resolveSym(ctx, n.expression.text) === "onWatcherCleanup"
}
const isAbortedAccess = (ts: TsModule, n: TsNode): boolean => ts.isPropertyAccessExpression(n) && n.name.text === "aborted"

const findPostAwaitRead = (ctx: VueCtx, body: TsNode, awaitEnd: number): { readonly name: string; readonly node: TsNode } | undefined => {
  let found: { readonly name: string; readonly node: TsNode } | undefined
  walkLocal(ctx.ts, body, (n) => {
    const name = found === undefined && n.getStart(ctx.sf) > awaitEnd ? reactiveRead(ctx, n) : undefined
    if (name !== undefined) found = { name, node: n }
  })
  return found
}

const countAwaits = (ts: TsModule, root: TsNode): number => {
  let n = 0
  walkLocal(ts, root, (x) => {
    if (ts.isAwaitExpression(x)) n += 1
  })
  return Math.max(1, n)
}
const hasCleanupReg = (ctx: VueCtx, body: TsNode, cleanupParam: string | undefined): boolean => {
  let ok = false
  walkLocal(ctx.ts, body, (n) => {
    if (isCleanupCall(ctx, n, cleanupParam)) ok = true
  })
  return ok
}
const hasAbortIdent = (ctx: VueCtx, body: TsNode): boolean => {
  let ok = false
  walkLocal(ctx.ts, body, (n) => {
    if (isAbortedAccess(ctx.ts, n) || (ctx.ts.isIdentifier(n) && CANCEL_RE.test(n.text))) ok = true
  })
  return ok
}
const EPOCH_RE = /(?:req(?:uest)?Id|epoch|seq(?:uence)?|token|version|generation|runId)$/i
const hasEpochGuard = (ctx: VueCtx, body: TsNode): boolean => {
  let ok = false
  walkLocal(ctx.ts, body, (n) => {
    if (!ctx.ts.isBinaryExpression(n)) return
    const k = n.operatorToken.kind
    if (
      k !== ctx.ts.SyntaxKind.EqualsEqualsEqualsToken &&
      k !== ctx.ts.SyntaxKind.ExclamationEqualsEqualsToken &&
      k !== ctx.ts.SyntaxKind.EqualsEqualsToken &&
      k !== ctx.ts.SyntaxKind.ExclamationEqualsToken
    )
      return
    const l = ctx.ts.isIdentifier(n.left) && EPOCH_RE.test(n.left.text)
    const r = ctx.ts.isIdentifier(n.right) && EPOCH_RE.test(n.right.text)
    if (l || r) ok = true
  })
  return ok
}
const countNodeReadsAndHooks = (ctx: VueCtx, node: TsNode, initialAfter: boolean) => {
  let pre = 0
  let post = 0
  let postHook = false
  let after = initialAfter
  walkLocal(ctx.ts, node, (n) => {
    if (ctx.ts.isAwaitExpression(n)) {
      after = true
      return
    }
    if (reactiveRead(ctx, n) !== undefined) {
      if (after) post += 1
      else pre += 1
    }
    if (after && ctx.ts.isCallExpression(n)) {
      const sym = calleeSym(ctx, n.expression)
      if (sym !== undefined && HOOKS.has(sym)) postHook = true
    }
  })
  return { pre, post, postHook }
}
const checkAsyncReads = (ctx: VueCtx, body: TsNode, awaitEnd: number): void => {
  const found = findPostAwaitRead(ctx, body, awaitEnd)
  if (found === undefined) return
  const branches = collectVueAsyncBranches(ctx.ts, ctx.sf, body, "watchEffect", (n, after) => countNodeReadsAndHooks(ctx, n, after))
  pushOb(
    ctx,
    "vue/watch-effect-async-tracking-loss",
    found.node,
    found.name,
    false,
    `Reading reactive state "${found.name}" after await in watchEffect loses dependency tracking. Read it before the first await.`,
    `Post-await read of "${found.name}" runs outside Vue's synchronous tracking scope, so updates will not re-run this watchEffect.`,
    { kind: "async-boundary", branches }
  )
}
const emitAsyncWrite = (ctx: VueCtx, w: WriteHit, guarded: boolean, label: string, sym: VueSymbolicMeta): void => {
  const msg = guarded
    ? `Async ${label} guards write to "${w.target}" with cleanup/cancellation.`
    : `Async ${label} writes "${w.target}" after await without onCleanup/AbortSignal cancellation guard.`
  const ce = guarded ? undefined : `Older trigger writes stale value to "${w.target}" after newer trigger started.`
  pushOb(ctx, "vue/watch-async-stale-race", w.node, w.target, guarded, msg, ce, sym)
}
const checkAsyncWrites = (ctx: VueCtx, body: TsNode, awaitEnd: number, cleanupParam: string | undefined, label: string): void => {
  const post = collectWrites(ctx, body).filter((w) => w.node.getStart(ctx.sf) > awaitEnd)
  if (post.length === 0) return
  const hasCleanup = hasCleanupReg(ctx, body, cleanupParam)
  const hasAbortCheck = hasAbortIdent(ctx, body)
  const hasEpochCheck = hasEpochGuard(ctx, body)
  emitAsyncWrite(ctx, post[0]!, hasCleanup || hasAbortCheck || hasEpochCheck, label, {
    kind: "async-race",
    awaitCount: countAwaits(ctx.ts, body),
    hasCleanup,
    hasAbortCheck,
    hasEpochCheck,
  })
}

const isHookSym = (sym: string | undefined): sym is string => sym !== undefined && HOOKS.has(sym)
const lateHookAt = (ctx: VueCtx, n: TsNode, awaitEnd: number): string | undefined => {
  if (n.getStart(ctx.sf) <= awaitEnd || !ctx.ts.isCallExpression(n)) return undefined
  const sym = calleeSym(ctx, n.expression)
  return isHookSym(sym) ? sym : undefined
}

const checkLateHooks = (ctx: VueCtx, root: TsNode, label: string): void => {
  const awaitEnd = firstAwaitEnd(ctx.ts, root)
  if (awaitEnd === undefined) return
  const branches = collectVueAsyncBranches(ctx.ts, ctx.sf, root, label, (n, after) => countNodeReadsAndHooks(ctx, n, after))
  walkLocal(ctx.ts, root, (n) => {
    const sym = lateHookAt(ctx, n, awaitEnd)
    if (sym !== undefined)
      pushOb(
        ctx,
        "vue/watch-effect-async-tracking-loss",
        n,
        sym,
        false,
        `Lifecycle hook "${sym}" called after await in ${label}. Register it synchronously before await.`,
        `Post-await call to "${sym}()" runs with no active Vue component instance, so the lifecycle hook is ignored.`,
        { kind: "async-boundary", branches }
      )
  })
}

const isConditional = (ts: TsModule, n: TsNode): boolean => ts.isIfStatement(n) || ts.isConditionalExpression(n)
const isGuarded = (ts: TsModule, n: TsNode, stop: TsNode): boolean => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined && cur !== stop) {
    if (isConditional(ts, cur)) return true
    cur = cur.parent
  }
  return false
}

const refNameAt = (ctx: VueCtx, n: TsNode): string | undefined => {
  if (isVueWriteTargetIdent(ctx.ts, n, isAccess, isUnaryNode, isStepUnary, MUT_METHODS)) return undefined
  const read = reactiveRead(ctx, n)
  return read ?? (ctx.ts.isIdentifier(n) && isAnyStateVar(ctx, n.text) ? n.text : undefined)
}
const collectRefs = (ctx: VueCtx, root: TsNode): Set<string> => {
  const out = new Set<string>()
  walkLocal(ctx.ts, root, (n) => {
    const name = refNameAt(ctx, n)
    if (name !== undefined) out.add(name)
  })
  return out
}
const collectWatchReads = (ctx: VueCtx, src: TsNode | undefined, body: TsNode, isEffect: boolean): Set<string> => {
  const reads = src !== undefined ? collectRefs(ctx, src) : new Set<string>()
  if (isEffect) collectRefs(ctx, body).forEach((r) => reads.add(r))
  return reads
}
const indexWrites = (ctx: VueCtx, body: TsNode, cb: FnNode) => {
  const writes = new Set<string>()
  const guarded = new Set<string>()
  for (const w of collectWrites(ctx, body)) {
    writes.add(w.target)
    if (isGuarded(ctx.ts, w.node, cb)) guarded.add(w.target)
  }
  return { writes, guarded }
}
const pickSubject = (writes: ReadonlySet<string>, reads: ReadonlySet<string>): string => [...writes][0] ?? [...reads][0] ?? "watcher"

const recordWatcher = (ctx: VueCtx, call: CallNode, src: TsNode | undefined, cb: FnNode, isEffect: boolean): void => {
  const body = cb.body ?? cb
  const reads = collectWatchReads(ctx, src, body, isEffect)
  const { writes, guarded } = indexWrites(ctx, body, cb)
  ctx.watchers.push({ line: mappedLine(ctx, call), subject: pickSubject(writes, reads), reads, writes, guarded })
}

const checkAsyncWatchParts = (ctx: VueCtx, cb: FnNode, body: TsNode, awaitEnd: number, isEffect: boolean): void => {
  const label = isEffect ? "watchEffect" : "watch"
  if (isEffect) checkAsyncReads(ctx, body, awaitEnd)
  checkAsyncWrites(ctx, body, awaitEnd, paramAt(ctx.ts, cb, isEffect ? 0 : 2), label)
  checkLateHooks(ctx, body, label)
}
const inspectAsyncWatcher = (ctx: VueCtx, cb: FnNode, body: TsNode, isEffect: boolean): void => {
  const awaitEnd = firstAwaitEnd(ctx.ts, body)
  if (awaitEnd !== undefined) checkAsyncWatchParts(ctx, cb, body, awaitEnd, isEffect)
}
const inspectWatchCall = (ctx: VueCtx, call: CallNode, isEffect: boolean): void => {
  const cb = unwrapFnArg(ctx.ts, call.arguments[isEffect ? 0 : 1])
  if (cb?.body === undefined) return
  recordWatcher(ctx, call, isEffect ? undefined : call.arguments[0], cb, isEffect)
  inspectAsyncWatcher(ctx, cb, cb.body, isEffect)
}

const inspectComputedCall = (ctx: VueCtx, call: CallNode): void =>
  inspectVueComputedCall(
    ctx.ts,
    ctx.sf,
    call,
    isFn,
    (root) => collectWrites(ctx, root),
    (r, n, s, ok, m, ce, sym) => pushOb(ctx, r, n, s, ok, m, ce, sym)
  )

const checkCycles = (ctx: VueCtx): void => checkVueWatcherCycles(ctx.watchers, ctx.obs, ctx.file)

const isSetupFn = (ctx: VueCtx, n: TsNode): n is FnNode =>
  (ctx.ts.isMethodDeclaration(n) || ctx.ts.isFunctionDeclaration(n)) && n.name?.getText(ctx.sf) === "setup" && n.body !== undefined
const isEffectSym = (sym: string | undefined): boolean => sym !== undefined && EFFECT_NAMES.has(sym)
const visitCall = (ctx: VueCtx, call: CallNode): void => {
  const sym = calleeSym(ctx, call.expression)
  if (sym === "computed") return inspectComputedCall(ctx, call)
  if (sym === "watch") return inspectWatchCall(ctx, call, false)
  if (isEffectSym(sym)) inspectWatchCall(ctx, call, true)
}

const runAnalysis = (ctx: VueCtx): readonly VueObligation[] => {
  const visitVars = (n: TsNode): void => {
    if (ctx.ts.isVariableDeclaration(n)) recordVarBinding(ctx, n)
    ctx.ts.forEachChild(n, visitVars)
  }
  const visitCalls = (n: TsNode): void => {
    if (ctx.ts.isCallExpression(n)) visitCall(ctx, n)
    if (isSetupFn(ctx, n)) checkLateHooks(ctx, n.body!, "setup()")
    ctx.ts.forEachChild(n, visitCalls)
  }
  visitVars(ctx.sf)
  visitCalls(ctx.sf)
  if (ctx.isSetup) checkLateHooks(ctx, ctx.sf, "<script setup>")
  checkCycles(ctx)
  return ctx.obs
}

const makeCtx = (ts: TsModule, sf: TsSourceFile, file: string, lineOffset: number, isSfc: boolean, isSetup: boolean, imp: ReturnType<typeof scanImports>): VueCtx => ({
  ts,
  sf,
  file,
  lineOffset,
  isSfc,
  isSetup,
  aliases: imp.aliases,
  shadowed: imp.shadowed,
  reactiveVars: new Set(),
  storeVars: new Set(),
  refVars: new Set(),
  watchers: [],
  obs: [],
})

/** Extract Vue 3 reactivity obligations from a `.ts`/`.tsx`/`.js`/`.jsx` file (no-op unless importing Vue/Pinia). */
export const extractVueObligationsFromCodeFile = (
  ts: TsModule,
  astCache: SharedAstCache | undefined,
  filePath: string,
  code: string,
  existingSf?: TsSourceFile
): readonly VueObligation[] => {
  const sf = existingSf ?? getCachedAst(ts, astCache, filePath, code)
  const imp = scanImports(ts, sf)
  return imp.hasVue ? runAnalysis(makeCtx(ts, sf, filePath, 0, false, false, imp)) : []
}

/** Extract Vue 3 reactivity obligations from all `<script>` / `<script setup>` blocks of a `.vue` SFC with exact line mapping. */
export const extractVueObligationsFromSfc = (ts: TsModule, astCache: SharedAstCache | undefined, vuePath: string, source: string): readonly VueObligation[] =>
  extractVueScriptBlocks(source).flatMap((block) => {
    const sf = getCachedAst(ts, astCache, syntheticSfcPath(vuePath, block), block.content)
    return runAnalysis(makeCtx(ts, sf, vuePath, mapSfcLine(block, 1) - 1, true, block.isSetup, scanImports(ts, sf)))
  })

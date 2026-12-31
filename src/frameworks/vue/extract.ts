// lemmascript-exempt(io-adapter): TypeScript AST extractor for Vue 3 reactivity obligations across SFCs and composables.
import { getCachedAst, lineOf, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { checkVueWatcherCycles, inspectVueComputedCall, isInsideReactiveCallback, type WatcherRec } from "./extract-cycles"
import { extractVueScriptBlocks, mapSfcLine, syntheticSfcPath } from "./sfc"

export type VueRuleId =
  | "vue/reactive-destructure-loss"
  | "vue/watch-effect-async-tracking-loss"
  | "vue/watch-async-stale-race"
  | "vue/watch-cycle-divergence"
  | "vue/computed-impure-write"

export const VUE_RULE_IDS: readonly VueRuleId[] = [
  "vue/reactive-destructure-loss",
  "vue/watch-effect-async-tracking-loss",
  "vue/watch-async-stale-race",
  "vue/watch-cycle-divergence",
  "vue/computed-impure-write",
]

export interface VueObligation {
  readonly ruleId: VueRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly safe: boolean
  readonly message: string
  readonly counterexample?: string
}

interface VueCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly lineOffset: number
  readonly isSfc: boolean
  readonly isSetup: boolean
  readonly aliases: Map<string, string>
  readonly shadowed: Set<string>
  readonly reactiveVars: Set<string>
  readonly storeVars: Set<string>
  readonly refVars: Set<string>
  readonly watchers: WatcherRec[]
  readonly obs: VueObligation[]
}

interface WriteHit {
  readonly target: string
  readonly node: TsNode
}

type FnNode = import("typescript").FunctionLikeDeclaration
type CallNode = import("typescript").CallExpression
type BinNode = import("typescript").BinaryExpression
type UnaryNode = import("typescript").PrefixUnaryExpression | import("typescript").PostfixUnaryExpression
type VarDecl = import("typescript").VariableDeclaration
type ObjPat = import("typescript").ObjectBindingPattern

const VUE_PKGS = new Set(["vue", "@vue/reactivity", "@vue/runtime-core", "pinia"])
const REF_FACTORIES = new Set(["ref", "shallowRef", "customRef", "computed", "toRef"])
const REF_HELPERS = new Set(["toRefs", "storeToRefs"])
const EFFECT_NAMES = new Set(["watchEffect", "watchPostEffect", "watchSyncEffect"])
const HOOKS = new Set([
  "onMounted",
  "onBeforeMount",
  "onUpdated",
  "onBeforeUpdate",
  "onUnmounted",
  "onBeforeUnmount",
  "onActivated",
  "onDeactivated",
  "onErrorCaptured",
  "onWatcherCleanup",
  "provide",
  "inject",
])
const MUT_METHODS = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "set", "delete", "clear"])
const AUTO_NAMES = new Set(["reactive", "watch", ...REF_FACTORIES, ...REF_HELPERS, ...EFFECT_NAMES, ...HOOKS])
const STORE_RE = /^use[A-Z]\w*Store$/
const CANCEL_RE = /^(?:is)?(?:cancel(?:l?ed)?|stale|aborted|active|disposed)$/i

const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
const isAssign = (ts: TsModule, kind: import("typescript").SyntaxKind): boolean => kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment
const isTrackedVar = (ctx: VueCtx, name: string): boolean => ctx.reactiveVars.has(name) || ctx.storeVars.has(name)
const isAnyStateVar = (ctx: VueCtx, name: string): boolean => ctx.refVars.has(name) || isTrackedVar(ctx, name)
const isAccess = (ts: TsModule, n: TsNode): n is import("typescript").PropertyAccessExpression | import("typescript").ElementAccessExpression =>
  ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)
const isUnaryNode = (ts: TsModule, n: TsNode): n is UnaryNode => ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)
const isStepUnary = (ts: TsModule, n: UnaryNode): boolean => n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken
const mappedLine = (ctx: VueCtx, n: TsNode): number => lineOf(ctx.sf, n) + ctx.lineOffset
const firstArg = (ts: TsModule, e: TsExpression): TsExpression | undefined => {
  const inner = unwrapExpr(ts, e)
  return ts.isCallExpression(inner) ? inner.arguments[0] : undefined
}
const paramAt = (ts: TsModule, fn: FnNode, i: number): string | undefined => {
  const name = fn.parameters[i]?.name
  return name !== undefined && ts.isIdentifier(name) ? name.text : undefined
}
const unwrapFnArg = (ts: TsModule, arg: TsExpression | undefined): FnNode | undefined => {
  const n = arg === undefined ? undefined : unwrapExpr(ts, arg)
  return n !== undefined && isFn(ts, n) ? n : undefined
}

const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
  const step = (n: TsNode): void => {
    if (n !== root && isFn(ts, n)) return
    visit(n)
    ts.forEachChild(n, step)
  }
  step(root)
}

const pushOb = (ctx: VueCtx, ruleId: VueRuleId, node: TsNode, subject: string, safe: boolean, message: string, counterexample?: string): void => {
  ctx.obs.push({ ruleId, file: ctx.file, line: mappedLine(ctx, node), subject, safe, message, ...(counterexample !== undefined ? { counterexample } : {}) })
}

const recordNamedEl = (el: import("typescript").ImportSpecifier, isVue: boolean, aliases: Map<string, string>, shadowed: Set<string>): void => {
  const local = el.name.text
  if (isVue) aliases.set(local, el.propertyName?.text ?? local)
  else shadowed.add(local)
}

const recordImportDecl = (ts: TsModule, d: import("typescript").ImportDeclaration, aliases: Map<string, string>, shadowed: Set<string>): boolean => {
  const isVue = ts.isStringLiteral(d.moduleSpecifier) && VUE_PKGS.has(d.moduleSpecifier.text)
  const named = d.importClause?.namedBindings
  if (named === undefined || !ts.isNamedImports(named)) return isVue
  named.elements.forEach((el) => recordNamedEl(el, isVue, aliases, shadowed))
  return isVue
}

const scanImports = (ts: TsModule, sf: TsSourceFile) => {
  const aliases = new Map<string, string>()
  const shadowed = new Set<string>()
  let hasVue = false
  for (const s of sf.statements) {
    if (ts.isImportDeclaration(s) && recordImportDecl(ts, s, aliases, shadowed)) hasVue = true
  }
  return { hasVue, aliases, shadowed }
}

/** Return true when a parsed TypeScript/JavaScript source file imports `vue`, `@vue/*`, or `pinia`. */
export const hasVueImport = (ts: TsModule, sf: TsSourceFile): boolean => scanImports(ts, sf).hasVue

const isAutoEligible = (ctx: VueCtx, name: string): boolean => ctx.isSfc && !ctx.shadowed.has(name)
const resolveSym = (ctx: VueCtx, name: string): string | undefined => {
  const aliased = ctx.aliases.get(name)
  if (aliased !== undefined) return aliased
  return isAutoEligible(ctx, name) && AUTO_NAMES.has(name) ? name : undefined
}
const calleeSym = (ctx: VueCtx, e: TsExpression): string | undefined => {
  const inner = unwrapExpr(ctx.ts, e)
  return ctx.ts.isIdentifier(inner) ? resolveSym(ctx, inner.text) : undefined
}
const isStoreCall = (ts: TsModule, e: TsExpression): boolean => {
  const inner = unwrapExpr(ts, e)
  return ts.isCallExpression(inner) && ts.isIdentifier(inner.expression) && STORE_RE.test(inner.expression.text)
}
const isCallNamed = (ctx: VueCtx, e: TsExpression, pred: (sym: string) => boolean): boolean => {
  const inner = unwrapExpr(ctx.ts, e)
  const sym = ctx.ts.isCallExpression(inner) ? calleeSym(ctx, inner.expression) : undefined
  return sym !== undefined && pred(sym)
}
const isReactiveCall = (ctx: VueCtx, e: TsExpression): boolean => isCallNamed(ctx, e, (s) => s === "reactive")
const isRefFactory = (ctx: VueCtx, e: TsExpression): boolean => isCallNamed(ctx, e, (s) => REF_FACTORIES.has(s))
const isRefHelper = (ctx: VueCtx, e: TsExpression): boolean => isCallNamed(ctx, e, (s) => REF_HELPERS.has(s))
const isIdentIn = (ctx: VueCtx, e: TsExpression, set: ReadonlySet<string>): boolean => {
  const inner = unwrapExpr(ctx.ts, e)
  return ctx.ts.isIdentifier(inner) && set.has(inner.text)
}
const isReactiveExpr = (ctx: VueCtx, e: TsExpression): boolean => isReactiveCall(ctx, e) || isIdentIn(ctx, e, ctx.reactiveVars)
const isStoreExpr = (ctx: VueCtx, e: TsExpression): boolean => isStoreCall(ctx.ts, e) || isIdentIn(ctx, e, ctx.storeVars)
const isSourceExpr = (ctx: VueCtx, e: TsExpression): boolean => isReactiveExpr(ctx, e) || isStoreExpr(ctx, e)
const patNames = (pat: ObjPat, sf: TsSourceFile): string => pat.elements.map((el) => el.name.getText(sf)).join(", ")

const emitSafeDestructure = (ctx: VueCtx, decl: VarDecl, init: TsExpression): void => {
  const arg = firstArg(ctx.ts, init)
  if (arg === undefined || !isSourceExpr(ctx, arg)) return
  const callee = (unwrapExpr(ctx.ts, init) as CallNode).expression.getText(ctx.sf)
  const names = patNames(decl.name as ObjPat, ctx.sf)
  pushOb(ctx, "vue/reactive-destructure-loss", decl, names, true, `Destructured "${names}" preserves reactivity via ${callee}.`)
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
    `After source updates from v0 to v1, destructured "${names}" still reads stale v0.`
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

const isValueAccess = (ts: TsModule, n: TsNode): boolean => ts.isPropertyAccessExpression(n) && n.name.text === "value"
const memberRoot = (ts: TsModule, expr: TsExpression): { readonly root: string; readonly hasValue: boolean } | undefined => {
  let cur = unwrapExpr(ts, expr)
  let hasValue = false
  while (isAccess(ts, cur)) {
    if (isValueAccess(ts, cur)) hasValue = true
    cur = unwrapExpr(ts, cur.expression)
  }
  return ts.isIdentifier(cur) ? { root: cur.text, hasValue } : undefined
}

const reactiveTarget = (ctx: VueCtx, expr: TsExpression): string | undefined => {
  const info = memberRoot(ctx.ts, expr)
  if (info === undefined) return undefined
  if (info.hasValue) return info.root
  return isTrackedVar(ctx, info.root) ? info.root : undefined
}

const binWrite = (ctx: VueCtx, n: BinNode): WriteHit | undefined => {
  if (!isAssign(ctx.ts, n.operatorToken.kind)) return undefined
  const target = reactiveTarget(ctx, n.left)
  return target === undefined ? undefined : { target, node: n }
}
const unaryWrite = (ctx: VueCtx, n: UnaryNode): WriteHit | undefined => {
  const target = isStepUnary(ctx.ts, n) ? reactiveTarget(ctx, n.operand) : undefined
  return target === undefined ? undefined : { target, node: n }
}
const callWrite = (ctx: VueCtx, n: CallNode): WriteHit | undefined => {
  const callee = unwrapExpr(ctx.ts, n.expression)
  const mut = ctx.ts.isPropertyAccessExpression(callee) && MUT_METHODS.has(callee.name.text)
  const target = mut ? reactiveTarget(ctx, callee.expression) : undefined
  return target === undefined ? undefined : { target, node: n }
}
const detectWrite = (ctx: VueCtx, n: TsNode): WriteHit | undefined => {
  if (ctx.ts.isBinaryExpression(n)) return binWrite(ctx, n)
  if (isUnaryNode(ctx.ts, n)) return unaryWrite(ctx, n)
  return ctx.ts.isCallExpression(n) ? callWrite(ctx, n) : undefined
}

const isAssignLhs = (ts: TsModule, n: TsNode): boolean => {
  const p = n.parent
  return ts.isBinaryExpression(p) && p.left === n && isAssign(ts, p.operatorToken.kind)
}
const readNameOf = (ctx: VueCtx, n: import("typescript").PropertyAccessExpression): string | undefined => {
  const info = memberRoot(ctx.ts, n)
  if (info === undefined) return undefined
  if (n.name.text === "value") return info.root
  return isTrackedVar(ctx, info.root) ? info.root : undefined
}
const reactiveRead = (ctx: VueCtx, n: TsNode): string | undefined => (!ctx.ts.isPropertyAccessExpression(n) || isAssignLhs(ctx.ts, n) ? undefined : readNameOf(ctx, n))
const collectWrites = (ctx: VueCtx, root: TsNode): WriteHit[] => {
  const out: WriteHit[] = []
  walkLocal(ctx.ts, root, (n) => {
    const w = detectWrite(ctx, n)
    if (w !== undefined) out.push(w)
  })
  return out
}

const isEarlier = (cur: number | undefined, next: number): boolean => cur === undefined || next < cur
const firstAwaitEnd = (ts: TsModule, root: TsNode): number | undefined => {
  let earliest: number | undefined
  walkLocal(ts, root, (n) => {
    if (ts.isAwaitExpression(n) && isEarlier(earliest, n.getEnd())) earliest = n.getEnd()
  })
  return earliest
}

const isCleanupCall = (ctx: VueCtx, n: TsNode, cleanupParam: string | undefined): boolean => {
  if (!ctx.ts.isCallExpression(n) || !ctx.ts.isIdentifier(n.expression)) return false
  return n.expression.text === cleanupParam || resolveSym(ctx, n.expression.text) === "onWatcherCleanup"
}
const isAbortedAccess = (ts: TsModule, n: TsNode): boolean => ts.isPropertyAccessExpression(n) && n.name.text === "aborted"
const isCancelSignalNode = (ctx: VueCtx, n: TsNode, cleanupParam: string | undefined): boolean => {
  if (isCleanupCall(ctx, n, cleanupParam)) return true
  if (isAbortedAccess(ctx.ts, n)) return true
  return ctx.ts.isIdentifier(n) && CANCEL_RE.test(n.text)
}
const hasCancelGuard = (ctx: VueCtx, body: TsNode, cleanupParam: string | undefined): boolean => {
  let guarded = false
  walkLocal(ctx.ts, body, (n) => {
    if (isCancelSignalNode(ctx, n, cleanupParam)) guarded = true
  })
  return guarded
}

const findPostAwaitRead = (ctx: VueCtx, body: TsNode, awaitEnd: number): { readonly name: string; readonly node: TsNode } | undefined => {
  let found: { readonly name: string; readonly node: TsNode } | undefined
  walkLocal(ctx.ts, body, (n) => {
    const name = found === undefined && n.getStart(ctx.sf) > awaitEnd ? reactiveRead(ctx, n) : undefined
    if (name !== undefined) found = { name, node: n }
  })
  return found
}

const checkAsyncReads = (ctx: VueCtx, body: TsNode, awaitEnd: number): void => {
  const found = findPostAwaitRead(ctx, body, awaitEnd)
  if (found === undefined) return
  pushOb(
    ctx,
    "vue/watch-effect-async-tracking-loss",
    found.node,
    found.name,
    false,
    `Reading reactive state "${found.name}" after await in watchEffect loses dependency tracking. Read it before the first await.`,
    `Post-await read of "${found.name}" executes in AfterAwait phase (untrackedReads == 1).`
  )
}

const emitAsyncWrite = (ctx: VueCtx, w: WriteHit, guarded: boolean, label: string): void => {
  const msg = guarded
    ? `Async ${label} guards write to "${w.target}" with cleanup/cancellation.`
    : `Async ${label} writes "${w.target}" after await without onCleanup/AbortSignal cancellation guard.`
  const ce = guarded ? undefined : `Older trigger writes stale value to "${w.target}" after newer trigger started.`
  pushOb(ctx, "vue/watch-async-stale-race", w.node, w.target, guarded, msg, ce)
}

const checkAsyncWrites = (ctx: VueCtx, body: TsNode, awaitEnd: number, cleanupParam: string | undefined, label: string): void => {
  const post = collectWrites(ctx, body).filter((w) => w.node.getStart(ctx.sf) > awaitEnd)
  if (post.length > 0) emitAsyncWrite(ctx, post[0]!, hasCancelGuard(ctx, body, cleanupParam), label)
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
        `Post-await call to "${sym}" executes in AfterAwait phase (lateHooks == 1).`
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
  const read = reactiveRead(ctx, n)
  if (read !== undefined) return read
  return ctx.ts.isIdentifier(n) && isAnyStateVar(ctx, n.text) ? n.text : undefined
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
    (r, n, s, ok, m, ce) => pushOb(ctx, r, n, s, ok, m, ce)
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

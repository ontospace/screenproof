// lemmascript-exempt(io-adapter): Browser-safe TypeScript AST extractor for SolidJS reactive owner and tracking obligations.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"

export type SolidRuleId =
  | "solid/props-destructure-reactivity-loss"
  | "solid/effect-signal-cycle"
  | "solid/memo-impure-write"
  | "solid/async-owner-loss"
  | "solid/effect-missing-cleanup"

export type SolidObligationKind = "props-tracking" | "effect-cycle" | "memo-purity" | "async-owner" | "effect-cleanup"
export type SolidResourceKind = "timer" | "listener" | "subscription"
export type SolidDetailKind =
  | "destructured-param"
  | "top-level-signal"
  | "tracked-access"
  | "direct-cycle"
  | "two-node-cycle"
  | "acyclic-effect"
  | "pure-memo"
  | "impure-memo"
  | "async-read"
  | "async-cleanup"
  | "pre-await-owner"
  | SolidResourceKind

export interface SolidObligation {
  readonly id: string
  readonly ruleId: SolidRuleId
  readonly kind: SolidObligationKind
  readonly ok: boolean
  readonly file: string
  readonly line: number
  readonly symbol: string
  readonly detail: string
  readonly counterexample?: string
  readonly detailKind: SolidDetailKind
  readonly hasGuard?: boolean
  readonly partnerSymbol?: string
}

export interface SolidExtractionResult {
  readonly filesScanned: number
  readonly obligations: readonly SolidObligation[]
  readonly imports: readonly string[]
}

type SolidHook = "createSignal" | "createEffect" | "createMemo" | "onCleanup" | "untrack"
type AliasBuckets = Readonly<Record<SolidHook, Set<string>>> & { readonly namespaces: Set<string> }
type SignalEnv = { readonly getters: ReadonlySet<string>; readonly setters: ReadonlySet<string>; readonly setterToGetter: ReadonlyMap<string, string> }
type EffectEdgeInfo = { readonly line: number; readonly readSig: string; readonly writeSig: string; readonly guarded: boolean }
type EffectWrite = { readonly sig: string; readonly line: number; readonly guarded: boolean }
type EffectAccess = { readonly reads: readonly string[]; readonly writes: readonly EffectWrite[]; readonly hasCleanup: boolean }
type ResourceHit = { readonly kind: SolidResourceKind; readonly symbol: string; readonly line: number }
type AsyncScanState = { seenAwait: boolean; bad: boolean }
type ExtractCtx = {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly aliases: AliasBuckets
  readonly env: SignalEnv
  readonly obligations: SolidObligation[]
  readonly edges: EffectEdgeInfo[]
  counter: number
}
type FnLike = import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression
type CallExpr = import("typescript").CallExpression
type VariableDeclaration = import("typescript").VariableDeclaration
type ImportClause = import("typescript").ImportClause

const SOLID_CUE_SUBSTRINGS: readonly string[] = ["solid-js", "@solidjs/"]
const EFFECT_NAMES = new Set(["createEffect", "createRenderEffect", "createComputed"])
const HOOK_CANON: Readonly<Record<SolidHook, ReadonlySet<string>>> = {
  createSignal: new Set(["createSignal"]),
  createEffect: EFFECT_NAMES,
  createMemo: new Set(["createMemo"]),
  onCleanup: new Set(["onCleanup"]),
  untrack: new Set(["untrack"]),
}
const TIMER_FNS = new Set(["setInterval", "setTimeout", "requestAnimationFrame"])
const RESOURCE_METHODS: Readonly<Record<string, SolidResourceKind>> = { addEventListener: "listener", subscribe: "subscription" }

const RULE_KIND: Readonly<Record<SolidRuleId, SolidObligationKind>> = {
  "solid/props-destructure-reactivity-loss": "props-tracking",
  "solid/effect-signal-cycle": "effect-cycle",
  "solid/memo-impure-write": "memo-purity",
  "solid/async-owner-loss": "async-owner",
  "solid/effect-missing-cleanup": "effect-cleanup",
}

/** Fast substring check for whether source text may import from SolidJS. */
export const hasSolidImportCue = (code: string): boolean => SOLID_CUE_SUBSTRINGS.some((s) => code.includes(s))

const isSolidSpec = (spec: string): boolean => spec === "solid-js" || spec.startsWith("solid-js/") || spec.startsWith("@solidjs/")
const isFnLike = (ts: TsModule, n: TsNode): n is FnLike => ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)
const isJsxNode = (ts: TsModule, n: TsNode): boolean => ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)
const isConditionalNode = (ts: TsModule, n: TsNode): boolean => ts.isIfStatement(n) || ts.isConditionalExpression(n) || ts.isBinaryExpression(n)
const isAsyncFn = (ts: TsModule, fn: FnLike): boolean => (ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async) !== 0
const identText = (ts: TsModule, node: TsNode | undefined): string | undefined => (node !== undefined && ts.isIdentifier(node) ? node.text : undefined)

const emit = (
  ctx: ExtractCtx,
  ruleId: SolidRuleId,
  ok: boolean,
  line: number,
  symbol: string,
  detailKind: SolidDetailKind,
  detail: string,
  extra?: Pick<SolidObligation, "counterexample" | "hasGuard" | "partnerSymbol">
): void => {
  ctx.counter += 1
  const kind = RULE_KIND[ruleId]
  ctx.obligations.push({ id: `${kind.replaceAll("-", "_")}_${ctx.counter}`, ruleId, kind, ok, file: ctx.file, line, symbol, detailKind, detail, ...extra })
}

const addSpecifier = (el: import("typescript").ImportSpecifier, buckets: AliasBuckets): void => {
  const imported = el.propertyName?.text ?? el.name.text
  if (imported in HOOK_CANON) buckets[imported as SolidHook].add(el.name.text)
  if (EFFECT_NAMES.has(imported)) buckets.createEffect.add(el.name.text)
}
const collectImportClause = (ts: TsModule, clause: ImportClause, buckets: AliasBuckets): void => {
  const bindings = clause.namedBindings
  if (bindings === undefined) return
  if (ts.isNamespaceImport(bindings)) buckets.namespaces.add(bindings.name.text)
  else bindings.elements.forEach((el) => addSpecifier(el, buckets))
}
const solidImportOf = (ts: TsModule, st: TsNode): import("typescript").ImportDeclaration | undefined =>
  ts.isImportDeclaration(st) && ts.isStringLiteral(st.moduleSpecifier) && isSolidSpec(st.moduleSpecifier.text) ? st : undefined

const collectSolidImports = (ts: TsModule, sf: TsSourceFile): { readonly aliases: AliasBuckets; readonly imports: readonly string[] } => {
  const aliases: AliasBuckets = {
    createSignal: new Set(),
    createEffect: new Set(),
    createMemo: new Set(),
    onCleanup: new Set(),
    untrack: new Set(),
    namespaces: new Set(),
  }
  const matched = sf.statements.flatMap((st) => solidImportOf(ts, st) ?? [])
  matched.forEach((st) => {
    if (st.importClause !== undefined) collectImportClause(ts, st.importClause, aliases)
  })
  return { aliases, imports: matched.map((st) => (st.moduleSpecifier as import("typescript").StringLiteral).text) }
}

const isNsCall = (ts: TsModule, u: TsExpression, ns: ReadonlySet<string>, canon: ReadonlySet<string>): boolean =>
  ts.isPropertyAccessExpression(u) && ts.isIdentifier(u.expression) && ns.has(u.expression.text) && canon.has(u.name.text)
const isSolidHook = (ctx: ExtractCtx, e: TsExpression, hook: SolidHook): boolean => {
  const u = unwrapExpr(ctx.ts, e)
  return ctx.ts.isIdentifier(u) ? ctx.aliases[hook].has(u.text) : isNsCall(ctx.ts, u, ctx.aliases.namespaces, HOOK_CANON[hook])
}

const identOfBinding = (ts: TsModule, el: import("typescript").ArrayBindingElement | undefined): string | undefined =>
  el !== undefined && ts.isBindingElement(el) && ts.isIdentifier(el.name) ? el.name.text : undefined
const isSignalDecl = (ctx: ExtractCtx, decl: VariableDeclaration): boolean => {
  if (decl.initializer === undefined) return false
  const init = unwrapExpr(ctx.ts, decl.initializer)
  return ctx.ts.isCallExpression(init) && isSolidHook(ctx, init.expression, "createSignal")
}
const addSignalPair = (g: string | undefined, s: string | undefined, gs: Set<string>, ss: Set<string>, s2g: Map<string, string>): void => {
  if (g === undefined) return
  gs.add(g)
  if (s === undefined) return
  ss.add(s)
  s2g.set(s, g)
}
const recordSignalDecl = (ctx: ExtractCtx, decl: VariableDeclaration, gs: Set<string>, ss: Set<string>, s2g: Map<string, string>): void => {
  if (!isSignalDecl(ctx, decl) || !ctx.ts.isArrayBindingPattern(decl.name)) return
  addSignalPair(identOfBinding(ctx.ts, decl.name.elements[0]), identOfBinding(ctx.ts, decl.name.elements[1]), gs, ss, s2g)
}
const collectSignals = (ts: TsModule, sf: TsSourceFile, aliases: AliasBuckets): SignalEnv => {
  const gs = new Set<string>()
  const ss = new Set<string>()
  const s2g = new Map<string, string>()
  const tmp: ExtractCtx = { ts, sf, file: "", aliases, env: { getters: gs, setters: ss, setterToGetter: s2g }, obligations: [], edges: [], counter: 0 }
  const visit = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n)) recordSignalDecl(tmp, n, gs, ss, s2g)
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return { getters: gs, setters: ss, setterToGetter: s2g }
}

const containsJsx = (ts: TsModule, root: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found || isJsxNode(ts, n)) found = true
    else ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}
const fnNameOf = (ts: TsModule, fn: FnLike): string | undefined => identText(ts, fn.name) ?? (ts.isVariableDeclaration(fn.parent) ? identText(ts, fn.parent.name) : undefined)
const getterCallName = (ctx: ExtractCtx, n: TsNode): string | undefined => {
  if (!ctx.ts.isCallExpression(n)) return undefined
  const callee = unwrapExpr(ctx.ts, n.expression)
  return ctx.ts.isIdentifier(callee) && ctx.env.getters.has(callee.text) ? callee.text : undefined
}
const setterCallName = (ctx: ExtractCtx, n: CallExpr): string | undefined => {
  const callee = unwrapExpr(ctx.ts, n.expression)
  return ctx.ts.isIdentifier(callee) && ctx.env.setters.has(callee.text) ? callee.text : undefined
}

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
    { counterexample: `At ${ctx.file}:${line}, { ${names} } is read once in ${compName}'s parameter list; parent prop updates will not propagate.` }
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
      { counterexample: `At ${ctx.file}:${line}, ${g}() captures a one-time snapshot during ${compName} mount and stops updating reactively.` }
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
    `Component "${name}" preserves SolidJS reactive tracking on props/signal reads.`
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

const hasGuardAncestor = (ts: TsModule, n: TsNode, stopAt: TsNode): boolean => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined && cur !== stopAt) {
    if (isConditionalNode(ts, cur)) return true
    cur = cur.parent
  }
  return false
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

const flagAsyncCall = (ctx: ExtractCtx, call: CallExpr, state: AsyncScanState): void => {
  const line = lineOf(ctx.sf, call)
  if (isSolidHook(ctx, call.expression, "onCleanup")) {
    state.bad = true
    emit(ctx, "solid/async-owner-loss", false, line, "onCleanup", "async-cleanup", "Calling onCleanup() after await executes with a null SolidJS Owner and never runs teardown.", {
      counterexample: `At ${ctx.file}:${line}, onCleanup() runs after await where SolidJS getOwner() is null.`,
    })
    return
  }
  const g = getterCallName(ctx, call)
  if (g === undefined) return
  state.bad = true
  emit(ctx, "solid/async-owner-loss", false, line, g, "async-read", `Reading signal "${g}()" after await loses reactive tracking because SolidJS Owner is null.`, {
    counterexample: `At ${ctx.file}:${line}, ${g}() executes in a microtask after await with no active tracking scope.`,
  })
}
const checkAsyncNode = (ctx: ExtractCtx, n: TsNode, state: AsyncScanState): void => {
  if (ctx.ts.isAwaitExpression(n)) {
    checkAsyncNode(ctx, n.expression, state)
    state.seenAwait = true
    return
  }
  if (state.seenAwait && ctx.ts.isCallExpression(n)) flagAsyncCall(ctx, n, state)
  ctx.ts.forEachChild(n, (c) => checkAsyncNode(ctx, c, state))
}
const inspectAsyncOwner = (ctx: ExtractCtx, fn: FnLike): void => {
  if (!isAsyncFn(ctx.ts, fn) || fn.body === undefined) return
  const state: AsyncScanState = { seenAwait: false, bad: false }
  checkAsyncNode(ctx, fn.body, state)
  if (!state.bad) {
    emit(
      ctx,
      "solid/async-owner-loss",
      true,
      lineOf(ctx.sf, fn),
      "async-scope",
      "pre-await-owner",
      "Async reactive callback accesses signals and onCleanup only before the first await."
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

const callbackBodyOf = (ts: TsModule, call: CallExpr): FnLike | undefined => {
  const arg = call.arguments[0]
  return arg !== undefined && isFnLike(ts, arg) && arg.body !== undefined ? arg : undefined
}
const pushCleanupOb = (ctx: ExtractCtx, res: ResourceHit, ok: boolean): void => {
  const detail = ok ? `createEffect pairs ${res.symbol} with onCleanup().` : `createEffect acquires ${res.kind} via "${res.symbol}" without registering onCleanup().`
  const extra = ok ? undefined : { counterexample: `At ${ctx.file}:${res.line}, re-running or disposing the effect leaks ${res.symbol}.` }
  emit(ctx, "solid/effect-missing-cleanup", ok, res.line, res.symbol, res.kind, detail, extra)
}
const inspectEffect = (ctx: ExtractCtx, call: CallExpr): void => {
  const fn = callbackBodyOf(ctx.ts, call)
  if (fn === undefined || fn.body === undefined) return
  const access = collectEffectAccess(ctx, fn.body)
  recordEffectCycles(ctx, access, lineOf(ctx.sf, call))
  collectResources(ctx, fn.body).forEach((res) => pushCleanupOb(ctx, res, access.hasCleanup))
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
const inspectMemo = (ctx: ExtractCtx, call: CallExpr): void => {
  const fn = callbackBodyOf(ctx.ts, call)
  if (fn === undefined || fn.body === undefined) return
  const writes = findMemoWrites(ctx, fn.body)
  writes.forEach((w) =>
    emit(ctx, "solid/memo-impure-write", false, w.line, w.setter, "impure-memo", `createMemo calls signal setter "${w.setter}()" during reactive derivation.`, {
      counterexample: `At ${ctx.file}:${w.line}, mutating state via ${w.setter}() inside createMemo violates glitch-free memo purity.`,
    })
  )
  if (writes.length === 0)
    emit(ctx, "solid/memo-impure-write", true, lineOf(ctx.sf, call), "createMemo", "pure-memo", "createMemo performs no signal setter writes during evaluation.")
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

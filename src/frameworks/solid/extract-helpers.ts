// Shared types, constants, import discovery, and AST helpers for SolidJS obligation extraction.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { AsyncBoundaryBranchSpec, AsyncBoundaryOp, CleanupBranchSpec, CleanupOp, PurityBranchSpec, PurityOp } from "../../verify/symbolic-reactive"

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

export type SolidPropsOp = {
  readonly access: "DestructuredParam" | "TopLevelSignalRead" | "TrackedPropAccess" | "TrackedSignalRead"
  readonly site: "TopLevelBody" | "ReactiveTracking"
}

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
  readonly branches?: readonly PurityBranchSpec[]
  readonly asyncBranches?: readonly AsyncBoundaryBranchSpec[]
  readonly cleanupBranches?: readonly CleanupBranchSpec[]
  readonly propsOps?: readonly SolidPropsOp[]
}

export interface SolidExtractionResult {
  readonly filesScanned: number
  readonly obligations: readonly SolidObligation[]
  readonly imports: readonly string[]
}

export type SolidHook = "createSignal" | "createEffect" | "createMemo" | "onCleanup" | "untrack"
export type AliasBuckets = Readonly<Record<SolidHook, Set<string>>> & { readonly namespaces: Set<string> }
export type SignalEnv = { readonly getters: ReadonlySet<string>; readonly setters: ReadonlySet<string>; readonly setterToGetter: ReadonlyMap<string, string> }
export type EffectEdgeInfo = { readonly line: number; readonly readSig: string; readonly writeSig: string; readonly guarded: boolean }
export type EffectWrite = { readonly sig: string; readonly line: number; readonly guarded: boolean }
export type EffectAccess = { readonly reads: readonly string[]; readonly writes: readonly EffectWrite[]; readonly hasCleanup: boolean }
export type ResourceHit = { readonly kind: SolidResourceKind; readonly symbol: string; readonly line: number }
export type AsyncScanState = { seenAwait: boolean; bad: boolean }
export type ExtractCtx = {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly aliases: AliasBuckets
  readonly env: SignalEnv
  readonly obligations: SolidObligation[]
  readonly edges: EffectEdgeInfo[]
  counter: number
}
export type FnLike = import("../../lang/ts").FunctionDeclaration | import("../../lang/ts").ArrowFunction | import("../../lang/ts").FunctionExpression
export type CallExpr = import("../../lang/ts").CallExpression
type VariableDeclaration = import("../../lang/ts").VariableDeclaration
type ImportClause = import("../../lang/ts").ImportClause

export const SOLID_CUE_SUBSTRINGS: readonly string[] = ["solid-js", "@solidjs/"]
const EFFECT_NAMES = new Set(["createEffect", "createRenderEffect", "createComputed"])
const HOOK_CANON: Readonly<Record<SolidHook, ReadonlySet<string>>> = {
  createSignal: new Set(["createSignal"]),
  createEffect: EFFECT_NAMES,
  createMemo: new Set(["createMemo"]),
  onCleanup: new Set(["onCleanup"]),
  untrack: new Set(["untrack"]),
}
export const TIMER_FNS = new Set(["setInterval", "setTimeout", "requestAnimationFrame"])
export const RESOURCE_METHODS: Readonly<Record<string, SolidResourceKind>> = { addEventListener: "listener", subscribe: "subscription" }

export const RULE_KIND: Readonly<Record<SolidRuleId, SolidObligationKind>> = {
  "solid/props-destructure-reactivity-loss": "props-tracking",
  "solid/effect-signal-cycle": "effect-cycle",
  "solid/memo-impure-write": "memo-purity",
  "solid/async-owner-loss": "async-owner",
  "solid/effect-missing-cleanup": "effect-cleanup",
}

const isSolidSpec = (spec: string): boolean => spec === "solid-js" || spec.startsWith("solid-js/") || spec.startsWith("@solidjs/")
export const isFnLike = (ts: TsModule, n: TsNode): n is FnLike => ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)
export const isJsxNode = (ts: TsModule, n: TsNode): boolean => ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)
const isConditionalNode = (ts: TsModule, n: TsNode): boolean => ts.isIfStatement(n) || ts.isConditionalExpression(n) || ts.isBinaryExpression(n)
export const isAsyncFn = (ts: TsModule, fn: FnLike): boolean => (ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async) !== 0
export const identText = (ts: TsModule, node: TsNode | undefined): string | undefined => (node !== undefined && ts.isIdentifier(node) ? node.text : undefined)

export const emit = (
  ctx: ExtractCtx,
  ruleId: SolidRuleId,
  ok: boolean,
  line: number,
  symbol: string,
  detailKind: SolidDetailKind,
  detail: string,
  extra?: Pick<SolidObligation, "counterexample" | "hasGuard" | "partnerSymbol" | "asyncBranches" | "cleanupBranches" | "propsOps">
): void => {
  ctx.counter += 1
  const kind = RULE_KIND[ruleId]
  ctx.obligations.push({ id: `${kind.replaceAll("-", "_")}_${ctx.counter}`, ruleId, kind, ok, file: ctx.file, line, symbol, detailKind, detail, ...extra })
}

const hasLocalMatching = (ts: TsModule, root: TsNode, pred: (n: TsNode) => boolean): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (pred(n)) {
      found = true
      return
    }
    if (n !== root && isFnLike(ts, n)) return
    ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}

/** Extract real acquire/dispose branches across if, try/catch/finally, and early return in Solid createEffect. */
export const collectSolidCleanupBranches = (
  ts: TsModule,
  sf: TsSourceFile,
  body: TsNode,
  hasResource: (n: TsNode) => boolean,
  hasCleanup: (n: TsNode) => boolean
): readonly CleanupBranchSpec[] => {
  const out: CleanupBranchSpec[] = []
  const stmts: readonly TsNode[] = ts.isBlock(body) ? body.statements : [body]
  let priorAcq = false
  const opsFor = (acquires: boolean, disposes: boolean): readonly CleanupOp[] => {
    const ops: CleanupOp[] = []
    if (acquires) ops.push("acquire")
    if (disposes) ops.push("dispose")
    return ops
  }
  const push = (label: string, n: TsNode): void => {
    const acquires = priorAcq || hasResource(n)
    const disposes = hasCleanup(n) || hasCleanup(body)
    out.push({ label, acquires, disposes, ops: opsFor(acquires, disposes) })
  }
  for (const st of stmts) {
    if (ts.isIfStatement(st)) {
      const lbl = st.expression.getText(sf).trim() || "if"
      push(lbl, st.thenStatement)
      if (st.elseStatement !== undefined) push(`else (${lbl})`, st.elseStatement)
      else if (hasLocalMatching(ts, st.thenStatement, (n) => ts.isReturnStatement(n))) {
        const acquires = priorAcq || hasResource(body)
        const disposes = hasCleanup(body)
        out.push({ label: `fallthrough (${lbl})`, acquires, disposes, ops: opsFor(acquires, disposes) })
      }
    } else if (ts.isTryStatement(st)) {
      push("try", st.tryBlock)
      if (st.catchClause !== undefined) push("catch", st.catchClause.block)
      if (st.finallyBlock !== undefined) push("finally", st.finallyBlock)
    } else if (hasResource(st)) {
      priorAcq = true
    }
  }
  if (out.length === 0) {
    const acquires = hasResource(body)
    const disposes = hasCleanup(body)
    out.push({ label: "createEffect", acquires, disposes, ops: opsFor(acquires, disposes) })
  }
  return out
}

/** Extract real pre/post-await branches across if, try/catch/finally, and early return in async Solid callbacks. */
export const collectSolidAsyncBranches = (
  ts: TsModule,
  sf: TsSourceFile,
  body: TsNode,
  label: string,
  scanBranch: (n: TsNode, afterAwait: boolean) => { readonly pre: number; readonly post: number; readonly postCleanup: boolean; readonly ops: readonly AsyncBoundaryOp[] }
): readonly AsyncBoundaryBranchSpec[] => {
  const out: AsyncBoundaryBranchSpec[] = []
  const stmts: readonly TsNode[] = ts.isBlock(body) ? body.statements : [body]
  let seenAwait = false
  const push = (lbl: string, n: TsNode, after: boolean): void => {
    const r = scanBranch(n, after)
    out.push({ label: lbl, preAwaitReads: r.pre, postAwaitReads: r.post, postAwaitCleanup: r.postCleanup, ops: r.ops })
  }
  for (const st of stmts) {
    if (ts.isIfStatement(st)) {
      const lbl = st.expression.getText(sf).trim() || "if"
      push(lbl, st.thenStatement, seenAwait)
      if (st.elseStatement !== undefined) push(`else (${lbl})`, st.elseStatement, seenAwait)
      else if (hasLocalMatching(ts, st.thenStatement, (n) => ts.isReturnStatement(n)) && !seenAwait) {
        out.push({ label: `fallthrough (${lbl})`, preAwaitReads: 0, postAwaitReads: 0, postAwaitCleanup: false, ops: [] })
      }
      if (hasLocalMatching(ts, st, (n) => ts.isAwaitExpression(n))) seenAwait = true
    } else if (ts.isTryStatement(st)) {
      push("try", st.tryBlock, seenAwait)
      if (st.catchClause !== undefined) push("catch", st.catchClause.block, seenAwait || hasLocalMatching(ts, st.tryBlock, (n) => ts.isAwaitExpression(n)))
      if (st.finallyBlock !== undefined) push("finally", st.finallyBlock, seenAwait || hasLocalMatching(ts, st.tryBlock, (n) => ts.isAwaitExpression(n)))
      if (hasLocalMatching(ts, st.tryBlock, (n) => ts.isAwaitExpression(n))) seenAwait = true
    } else {
      if (seenAwait) {
        const r = scanBranch(st, true)
        if (r.post > 0 || r.postCleanup) push(`${label} (post-await)`, st, true)
      }
      if (hasLocalMatching(ts, st, (n) => ts.isAwaitExpression(n))) seenAwait = true
    }
  }
  if (out.length === 0) push(label, body, false)
  return out
}

const addSpecifier = (el: import("../../lang/ts").ImportSpecifier, buckets: AliasBuckets): void => {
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
const solidImportOf = (ts: TsModule, st: TsNode): import("../../lang/ts").ImportDeclaration | undefined =>
  ts.isImportDeclaration(st) && ts.isStringLiteral(st.moduleSpecifier) && isSolidSpec(st.moduleSpecifier.text) ? st : undefined

export const collectSolidImports = (ts: TsModule, sf: TsSourceFile): { readonly aliases: AliasBuckets; readonly imports: readonly string[] } => {
  const aliases: AliasBuckets = { createSignal: new Set(), createEffect: new Set(), createMemo: new Set(), onCleanup: new Set(), untrack: new Set(), namespaces: new Set() }
  const matched = sf.statements.flatMap((st) => solidImportOf(ts, st) ?? [])
  matched.forEach((st) => {
    if (st.importClause !== undefined) collectImportClause(ts, st.importClause, aliases)
  })
  return { aliases, imports: matched.map((st) => (st.moduleSpecifier as import("../../lang/ts").StringLiteral).text) }
}

const isNsCall = (ts: TsModule, u: TsExpression, ns: ReadonlySet<string>, canon: ReadonlySet<string>): boolean =>
  ts.isPropertyAccessExpression(u) && ts.isIdentifier(u.expression) && ns.has(u.expression.text) && canon.has(u.name.text)
export const isSolidHook = (ctx: ExtractCtx, e: TsExpression, hook: SolidHook): boolean => {
  const u = unwrapExpr(ctx.ts, e)
  return ctx.ts.isIdentifier(u) ? ctx.aliases[hook].has(u.text) : isNsCall(ctx.ts, u, ctx.aliases.namespaces, HOOK_CANON[hook])
}

const identOfBinding = (ts: TsModule, el: import("../../lang/ts").ArrayBindingElement | undefined): string | undefined =>
  el !== undefined && ts.isBindingElement(el) && ts.isIdentifier(el.name!) ? el.name!.text : undefined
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
export const collectSignals = (ts: TsModule, sf: TsSourceFile, aliases: AliasBuckets): SignalEnv => {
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

export const containsJsx = (ts: TsModule, root: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found || isJsxNode(ts, n)) found = true
    else ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}
export const fnNameOf = (ts: TsModule, fn: FnLike): string | undefined =>
  identText(ts, fn.name) ?? (ts.isVariableDeclaration(fn.parent) ? identText(ts, fn.parent.name) : undefined)
export const getterCallName = (ctx: ExtractCtx, n: TsNode): string | undefined => {
  if (!ctx.ts.isCallExpression(n)) return undefined
  const callee = unwrapExpr(ctx.ts, n.expression)
  return ctx.ts.isIdentifier(callee) && ctx.env.getters.has(callee.text) ? callee.text : undefined
}
export const setterCallName = (ctx: ExtractCtx, n: CallExpr): string | undefined => {
  const callee = unwrapExpr(ctx.ts, n.expression)
  return ctx.ts.isIdentifier(callee) && ctx.env.setters.has(callee.text) ? callee.text : undefined
}
export const hasGuardAncestor = (ts: TsModule, n: TsNode, stopAt: TsNode): boolean => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined && cur !== stopAt) {
    if (isConditionalNode(ts, cur)) return true
    cur = cur.parent
  }
  return false
}
export const callbackBodyOf = (ts: TsModule, call: CallExpr): FnLike | undefined => {
  const arg = call.arguments[0]
  return arg !== undefined && isFnLike(ts, arg) && arg.body !== undefined ? arg : undefined
}

const findMemoWrites = (ctx: ExtractCtx, root: TsNode): readonly { readonly setter: string; readonly line: number }[] => {
  const hits: { setter: string; line: number }[] = []
  const visit = (n: TsNode): void => {
    if (ctx.ts.isCallExpression(n)) {
      if (isSolidHook(ctx, n.expression, "onCleanup")) return
      const setter = setterCallName(ctx, n)
      if (setter !== undefined) hits.push({ setter, line: lineOf(ctx.sf, n) })
    }
    ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return hits
}

const collectMemoBranches = (ctx: ExtractCtx, root: TsNode): readonly PurityBranchSpec[] => {
  const out: PurityBranchSpec[] = []
  const specFor = (label: string, ws: readonly { readonly setter: string; readonly line: number }[]): PurityBranchSpec => ({
    label,
    reads: 1,
    writes: ws.length,
    ops: [{ kind: "read" }, ...ws.map((w): PurityOp => ({ kind: "write", target: w.setter }))],
  })
  const visit = (n: TsNode): void => {
    if (ctx.ts.isIfStatement(n)) {
      const label = n.expression.getText(ctx.sf).trim() || "if"
      out.push(
        specFor(label, findMemoWrites(ctx, n.thenStatement)),
        specFor(n.elseStatement ? `else (${label})` : `fallthrough (${label})`, n.elseStatement ? findMemoWrites(ctx, n.elseStatement) : [])
      )
      return
    }
    if (ctx.ts.isSwitchStatement(n)) {
      for (const cl of n.caseBlock.clauses) {
        const label = ctx.ts.isCaseClause(cl) ? `case ${cl.expression.getText(ctx.sf).trim()}` : "default"
        out.push(
          specFor(
            label,
            cl.statements.flatMap((st) => findMemoWrites(ctx, st))
          )
        )
      }
      return
    }
    if (ctx.ts.isTryStatement(n)) {
      out.push(specFor("try", findMemoWrites(ctx, n.tryBlock)))
      if (n.catchClause !== undefined) out.push(specFor("catch", findMemoWrites(ctx, n.catchClause.block)))
      if (n.finallyBlock !== undefined) out.push(specFor("finally", findMemoWrites(ctx, n.finallyBlock)))
      return
    }
    ctx.ts.forEachChild(n, visit)
  }
  visit(root)
  return out.length > 0 ? out : [specFor("createMemo", findMemoWrites(ctx, root))]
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

export const inspectSolidMemo = (ctx: ExtractCtx, call: CallExpr, inspectAsyncOwner: (ctx: ExtractCtx, fn: FnLike) => void): void => {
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

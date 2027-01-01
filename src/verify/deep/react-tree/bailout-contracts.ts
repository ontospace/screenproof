// React 19 bailout, memo, context, and StrictMode render-purity contract verifier.
import { lineOf, loadTypeScript, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import { isIdempotentLatestRefSync, isRefLazyInitWrite } from "../../react/lower-helpers"
import type { EngineReceipt } from "../../../receipt"
import { upgradeResultWithReceipts } from "./bayleaf-lower"
import { createSharedKernelBatch, isKernelResActive, receiptOf, type SharedKernelBatch } from "./kernel-batch"
import {
  MEMO_CALLEES,
  REDUCER_CALLEES,
  SETTER_NAME_RE,
  applyBatchedReducerRefutations,
  collectParamNames,
  enqueueBailoutObs,
  failedMemberSet,
  findInPlaceMutation,
  findUnsafeNestedRead,
  firstParamName,
  isEqualityOp,
  returnsConstTrue,
  returnsSameIdent,
  runDedupMemoZ3,
  type BailoutBatchAcc,
} from "./bailout-contracts-lower"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"
import * as S from "./sync-store"

type HookInfo = { readonly setters: Map<string, string>; readonly stateVars: Set<string>; readonly refs: Set<string> }
type RenderCtx = {
  readonly sf: TsSourceFile
  readonly file: string
  readonly compName: string
  readonly body: TsNode
  readonly hooks: HookInfo
  readonly modMutables: ReadonlySet<string>
  readonly out: ReactTreeDeepFinding[]
}
type FnNode = S.FnNode
type CallExpr = S.CallExpr
const { collectLocalFns, collectModuleMutables, emptyCheckResult, getReactSourceFile, isAssignOp, isFnExpr, isFnLike, mutationTarget, resolveFnArg, rootIdentName } = S
type TsVarDecl = import("typescript").VariableDeclaration
type TsPattern = import("typescript").ArrayBindingPattern
type TsJsxAttr = import("typescript").JsxAttribute

const BAILOUT_CUE_RE = /\b(?:useReducer|memo|useState|useRef)\b|\.Provider\b|\bset[A-Z]\w*\s*\(/
const COMPONENT_NAME_RE = /^[A-Z][A-Za-z0-9_]*$/
const STATE_CALLEES = new Set(["useState", "React.useState"])
const REF_CALLEES = new Set(["useRef", "React.useRef"])

const addFinding = (
  out: ReactTreeDeepFinding[],
  code: string,
  severity: "error" | "warning",
  check: ReactTreeDeepFinding["check"],
  component: string,
  file: string,
  line: number,
  message: string,
  counterexample: string
): void => {
  out.push({ code, severity, check, component, file, line, level: "static-ir-proved", message, counterexample })
}

const bailoutMutNode = (ts: TsModule, fn: FnNode, param: string): TsNode | undefined => {
  if (fn.body === undefined) return undefined
  const mut = findInPlaceMutation(ts, fn.body, param)
  return mut !== undefined && returnsSameIdent(ts, fn.body, param) ? mut : undefined
}

const recordBailoutFinding = (sf: TsSourceFile, file: string, mut: TsNode, param: string, label: string, reported: Set<number>, out: ReactTreeDeepFinding[]): void => {
  const line = lineOf(sf, mut)
  if (reported.has(line)) return
  reported.add(line)
  const msg = `\`${label}\` mutates \`${param}\` in place and returns the same reference, so React skips the re-render.`
  addFinding(
    out,
    "react-reducer-inplace-mutation-bailout",
    "error",
    "identity-leak",
    label,
    file,
    line,
    msg,
    `Mutate \`${param}\` -> return \`${param}\` -> Object.is is true -> UI stays stale.`
  )
}

const checkReducerOrUpdater = (ts: TsModule, sf: TsSourceFile, file: string, fn: FnNode, label: string, reported: Set<number>, out: ReactTreeDeepFinding[]): void => {
  const param = firstParamName(ts, fn)
  const mut = param === undefined ? undefined : bailoutMutNode(ts, fn, param)
  if (mut !== undefined && param !== undefined) recordBailoutFinding(sf, file, mut, param, label, reported, out)
}

const bindingIdent = (ts: TsModule, el: import("typescript").ArrayBindingElement | undefined): string | undefined => {
  if (el === undefined || !ts.isBindingElement(el)) return undefined
  return ts.isIdentifier(el.name) ? el.name.text : undefined
}

const registerStatePair = (ts: TsModule, p: TsPattern, hooks: HookInfo): void => {
  const s = bindingIdent(ts, p.elements[0])
  const set = bindingIdent(ts, p.elements[1])
  if (s !== undefined) hooks.stateVars.add(s)
  if (set !== undefined) hooks.setters.set(set, s ?? "")
}

const registerArrayHook = (ts: TsModule, p: TsPattern, callee: string, hooks: HookInfo): void => {
  if (STATE_CALLEES.has(callee)) registerStatePair(ts, p, hooks)
  const d = REDUCER_CALLEES.has(callee) ? bindingIdent(ts, p.elements[1]) : undefined
  if (d !== undefined) hooks.setters.set(d, "")
}

const registerHookCall = (ts: TsModule, decl: TsVarDecl, callee: string, hooks: HookInfo): void => {
  if (REF_CALLEES.has(callee) && ts.isIdentifier(decl.name)) hooks.refs.add(decl.name.text)
  if (ts.isArrayBindingPattern(decl.name)) registerArrayHook(ts, decl.name, callee, hooks)
}

const maybeRegisterHook = (ts: TsModule, node: TsNode, hooks: HookInfo): void => {
  if (!ts.isVariableDeclaration(node) || node.initializer === undefined) return
  const init = unwrapExpr(ts, node.initializer)
  if (ts.isCallExpression(init)) registerHookCall(ts, node, fastCalleeName(ts, init.expression), hooks)
}

const collectComponentHooks = (ts: TsModule, body: TsNode): HookInfo => {
  const hooks: HookInfo = { setters: new Map(), stateVars: new Set(), refs: new Set() }
  const visit = (node: TsNode): void => {
    if (isFnLike(ts, node)) return
    maybeRegisterHook(ts, node, hooks)
    ts.forEachChild(node, visit)
  }
  ts.forEachChild(body, visit)
  return hooks
}

const mentionsAny = (ts: TsModule, root: TsNode, names: ReadonlySet<string>): boolean => {
  let hit = false
  const visit = (node: TsNode): void => {
    if (hit) return
    if (ts.isIdentifier(node) && names.has(node.text)) hit = true
    ts.forEachChild(node, visit)
  }
  visit(root)
  return hit
}

const isStateCompare = (ts: TsModule, n: TsNode, vars: ReadonlySet<string>): boolean => {
  if (ts.isBinaryExpression(n) && isEqualityOp(ts, n.operatorToken.kind) && mentionsAny(ts, n, vars)) return true
  if (ts.isPrefixUnaryExpression(n) && n.operator === ts.SyntaxKind.ExclamationToken && mentionsAny(ts, n.operand, vars)) return true
  if (ts.isCallExpression(n) && n.arguments.some((a) => mentionsAny(ts, a, vars))) return true
  return false
}

const exprComparesState = (ts: TsModule, expr: TsExpression, vars: ReadonlySet<string>): boolean => {
  const e = unwrapExpr(ts, expr)
  if (ts.isIdentifier(e) && vars.has(e.text)) return true
  if (ts.isBinaryExpression(e) && (e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || e.operatorToken.kind === ts.SyntaxKind.BarBarToken)) {
    return exprComparesState(ts, e.left, vars) || exprComparesState(ts, e.right, vars)
  }
  return isStateCompare(ts, e, vars)
}

const isRefCurrentAccess = (ts: TsModule, n: TsNode, refs: ReadonlySet<string>): boolean => {
  if (!ts.isPropertyAccessExpression(n) || n.name.text !== "current") return false
  return ts.isIdentifier(n.expression) && refs.has(n.expression.text)
}

const isNegatedRefGuard = (ts: TsModule, e: TsExpression, refs: ReadonlySet<string>): boolean =>
  ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken && isRefCurrentAccess(ts, e.operand, refs)

const isEqRefGuard = (ts: TsModule, e: TsExpression, refs: ReadonlySet<string>): boolean => {
  if (!ts.isBinaryExpression(e) || !isEqualityOp(ts, e.operatorToken.kind)) return false
  return isRefCurrentAccess(ts, e.left, refs) || isRefCurrentAccess(ts, e.right, refs)
}

const isAndLazyGuard = (ts: TsModule, e: TsExpression, refs: ReadonlySet<string>): boolean =>
  ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken && (isRefLazyInitGuard(ts, e.left, refs) || isRefLazyInitGuard(ts, e.right, refs))

const isRefLazyInitGuard = (ts: TsModule, cond: TsExpression, refs: ReadonlySet<string>): boolean => {
  const e = unwrapExpr(ts, cond)
  return isNegatedRefGuard(ts, e, refs) || isEqRefGuard(ts, e, refs) || isAndLazyGuard(ts, e, refs)
}

const isCurrentChain = (ts: TsModule, node: TsNode): boolean => {
  let cur: TsNode = node
  while (ts.isPropertyAccessExpression(cur)) {
    if (cur.name.text === "current") return true
    cur = cur.expression
  }
  return false
}

const matchRefChain = (ts: TsModule, expr: TsNode, refs: ReadonlySet<string>): string | undefined => {
  const name = rootIdentName(ts, expr)
  if (name === undefined || !refs.has(name)) return undefined
  return isCurrentChain(ts, expr) ? name : undefined
}

const isUnaryNode = (ts: TsModule, n: TsNode): n is import("typescript").PostfixUnaryExpression | import("typescript").PrefixUnaryExpression =>
  (ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)

const isLitNode = (ts: TsModule, e: TsExpression): boolean => ts.isStringLiteral(e) || ts.isNumericLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)

const isPrimKw = (ts: TsModule, e: TsExpression): boolean => e.kind === ts.SyntaxKind.TrueKeyword || e.kind === ts.SyntaxKind.FalseKeyword || e.kind === ts.SyntaxKind.NullKeyword

const isUndefOrBigInt = (ts: TsModule, e: TsExpression): boolean => ts.isBigIntLiteral(e) || (ts.isIdentifier(e) && e.text === "undefined")

const isBarePrimitiveLit = (ts: TsModule, raw: TsExpression): boolean => {
  const e = unwrapExpr(ts, raw)
  return isLitNode(ts, e) || isPrimKw(ts, e) || isUndefOrBigInt(ts, e)
}

const isAllowedRefSync = (ts: TsModule, n: TsNode, refName: string, body: TsNode): boolean =>
  ts.isBinaryExpression(n) && (isRefLazyInitWrite(ts, n, refName, body) || (isIdempotentLatestRefSync(ts, n, refName) && !isBarePrimitiveLit(ts, n.right)))

const refWriteTarget = (ts: TsModule, n: TsNode, refs: ReadonlySet<string>): string | undefined => {
  if (ts.isBinaryExpression(n)) return isAssignOp(ts, n.operatorToken.kind) ? matchRefChain(ts, n.left, refs) : undefined
  return isUnaryNode(ts, n) ? matchRefChain(ts, n.operand, refs) : undefined
}

const isPlainCallIdent = (ts: TsModule, n: TsNode): string | undefined => (ts.isCallExpression(n) && ts.isIdentifier(n.expression) ? n.expression.text : undefined)

const checkRenderStateCall = (ts: TsModule, ctx: RenderCtx, n: TsNode, g: boolean): void => {
  const name = g ? undefined : isPlainCallIdent(ts, n)
  if (name === undefined || !ctx.hooks.setters.has(name)) return
  const msg = `\`${ctx.compName}\` calls \`${name}()\` during render without a previous-state comparison guard.`
  addFinding(
    ctx.out,
    "react-render-phase-state-adjustment",
    "error",
    "ping-pong",
    ctx.compName,
    ctx.file,
    lineOf(ctx.sf, n),
    msg,
    "Component renders -> calls state setter -> re-renders forever."
  )
}

const emitRenderWrite = (ctx: RenderCtx, n: TsNode, what: string): void =>
  addFinding(
    ctx.out,
    "react-strict-mode-render-write",
    "error",
    "concurrent",
    ctx.compName,
    ctx.file,
    lineOf(ctx.sf, n),
    `\`${ctx.compName}\` writes to ${what} during render, breaking render purity under StrictMode and concurrent rendering.`,
    "StrictMode renders twice -> mutation runs twice -> visible state diverges."
  )

const checkRefWrite = (ts: TsModule, ctx: RenderCtx, n: TsNode, lazyRef: boolean): void => {
  const refHit = lazyRef ? undefined : refWriteTarget(ts, n, ctx.hooks.refs)
  if (refHit !== undefined && !isAllowedRefSync(ts, n, refHit, ctx.body)) emitRenderWrite(ctx, n, `\`${refHit}.current\``)
}

const checkRenderWrite = (ts: TsModule, ctx: RenderCtx, n: TsNode, lazyRef: boolean): void => {
  const modHit = mutationTarget(ts, n, ctx.modMutables)
  if (modHit !== undefined) return emitRenderWrite(ctx, n, `module variable \`${modHit}\``)
  checkRefWrite(ts, ctx, n, lazyRef)
}

const walkIfStmt = (ts: TsModule, ctx: RenderCtx, n: import("typescript").IfStatement, g: boolean, l: boolean, walk: (x: TsNode, g2: boolean, l2: boolean) => void): void => {
  walk(n.expression, g, l)
  walk(n.thenStatement, g || exprComparesState(ts, n.expression, ctx.hooks.stateVars), l || isRefLazyInitGuard(ts, n.expression, ctx.hooks.refs))
  if (n.elseStatement !== undefined) walk(n.elseStatement, g, l)
}

const checkComponentRenderBody = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  compName: string,
  body: TsNode,
  modMutables: ReadonlySet<string>,
  out: ReactTreeDeepFinding[]
): void => {
  const ctx: RenderCtx = { sf, file, compName, body, hooks: collectComponentHooks(ts, body), modMutables, out }
  const walk = (n: TsNode, g: boolean, l: boolean): void => {
    if (isFnLike(ts, n)) return
    if (ts.isIfStatement(n)) return walkIfStmt(ts, ctx, n, g, l, walk)
    checkRenderStateCall(ts, ctx, n, g)
    checkRenderWrite(ts, ctx, n, l)
    ts.forEachChild(n, (c) => walk(c, g, l))
  }
  ts.forEachChild(body, (c) => walk(c, false, false))
}

const unstableLiteralDesc = (ts: TsModule, e: TsExpression): string | undefined => {
  if (ts.isObjectLiteralExpression(e)) return "an inline object literal"
  return ts.isArrayLiteralExpression(e) ? "an inline array literal" : undefined
}

const unstableValueDesc = (ts: TsModule, expr: TsExpression): string | undefined => {
  const e = unwrapExpr(ts, expr)
  const lit = unstableLiteralDesc(ts, e)
  if (lit !== undefined) return lit
  if (isFnExpr(ts, e)) return "an inline function"
  return ts.isNewExpression(e) ? "a new class instance" : undefined
}

const extractAttrExpr = (ts: TsModule, attr: TsJsxAttr): TsExpression | undefined =>
  attr.initializer !== undefined && ts.isJsxExpression(attr.initializer) ? attr.initializer.expression : undefined

const checkProviderValueAttr = (ts: TsModule, sf: TsSourceFile, file: string, tag: string, attr: TsJsxAttr, out: ReactTreeDeepFinding[]): void => {
  const expr = extractAttrExpr(ts, attr)
  const desc = expr === undefined ? undefined : unstableValueDesc(ts, expr)
  if (desc === undefined) return
  const msg = `\`<${tag}>\` passes ${desc} as \`value\`, defeating \`Object.is\` bailout and re-rendering all consumers every render.`
  addFinding(
    out,
    "react-context-unstable-value",
    "warning",
    "identity-leak",
    tag,
    file,
    lineOf(sf, attr),
    msg,
    "Parent re-renders -> new value reference -> all consumers re-render."
  )
}

const checkContextProvider = (ts: TsModule, sf: TsSourceFile, file: string, node: import("typescript").JsxOpeningLikeElement, out: ReactTreeDeepFinding[]): void => {
  const tag = node.tagName.getText(sf)
  if (!tag.endsWith(".Provider")) return
  const check = (a: import("typescript").JsxAttributeLike): void => {
    if (ts.isJsxAttribute(a) && a.name.getText(sf) === "value") checkProviderValueAttr(ts, sf, file, tag, a, out)
  }
  node.attributes.properties.forEach(check)
}

const checkMemoComparator = (ts: TsModule, sf: TsSourceFile, file: string, call: CallExpr, fns: ReadonlyMap<string, FnNode>, out: ReactTreeDeepFinding[]): void => {
  const compFn = resolveFnArg(ts, call.arguments[1], fns)
  if (compFn?.body === undefined) return
  if (returnsConstTrue(ts, compFn.body)) {
    return addFinding(
      out,
      "react-memo-unsafe-comparator",
      "error",
      "identity-leak",
      "React.memo",
      file,
      lineOf(sf, call),
      "The `React.memo` comparator always returns `true`, permanently blocking all prop updates.",
      "New props -> comparator returns true -> never re-renders."
    )
  }
  const r = findUnsafeNestedRead(ts, compFn.body, collectParamNames(ts, compFn))
  if (r === undefined) return
  addFinding(
    out,
    "react-memo-unsafe-comparator",
    "error",
    "identity-leak",
    "React.memo",
    file,
    lineOf(sf, call),
    `The \`React.memo\` comparator reads nested property \`${r}\` without optional chaining or a null guard.`,
    `Pass null intermediate -> throws TypeError reading \`${r}\`.`
  )
}

const checkMaybeFnArg = (
  ctx: { ts: TsModule; sf: TsSourceFile; file: string; fns: ReadonlyMap<string, FnNode>; rep: Set<number>; out: ReactTreeDeepFinding[] },
  arg: TsExpression | undefined,
  label: string
): void => {
  const fn = resolveFnArg(ctx.ts, arg, ctx.fns)
  if (fn !== undefined) checkReducerOrUpdater(ctx.ts, ctx.sf, ctx.file, fn, label, ctx.rep, ctx.out)
}

const handleBailoutCall = (ts: TsModule, sf: TsSourceFile, file: string, node: CallExpr, fns: ReadonlyMap<string, FnNode>, rep: Set<number>, out: ReactTreeDeepFinding[]): void => {
  const callee = fastCalleeName(ts, node.expression)
  if (MEMO_CALLEES.has(callee)) checkMemoComparator(ts, sf, file, node, fns, out)
  const ctx = { ts, sf, file, fns, rep, out }
  if (REDUCER_CALLEES.has(callee)) checkMaybeFnArg(ctx, node.arguments[0], "useReducer")
  if (SETTER_NAME_RE.test(callee)) checkMaybeFnArg(ctx, node.arguments[0], callee)
}

const inspectBailoutFile = (ts: TsModule, file: string, sf: TsSourceFile, out: ReactTreeDeepFinding[]): void => {
  const localFns = collectLocalFns(ts, sf)
  const modMutables = collectModuleMutables(ts, sf, false)
  const reported = new Set<number>()
  localFns.forEach((fn, name) => {
    if (COMPONENT_NAME_RE.test(name) && fn.body !== undefined) checkComponentRenderBody(ts, sf, file, name, fn.body, modMutables, out)
  })
  const visit = (n: TsNode): void => {
    if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) checkContextProvider(ts, sf, file, n, out)
    if (ts.isCallExpression(n)) handleBailoutCall(ts, sf, file, n, localFns, reported, out)
    ts.forEachChild(n, visit)
  }
  visit(sf)
}

const finishBailoutResult = (findings: ReactTreeDeepFinding[], receipts: EngineReceipt[], hasSymbolicReducer: boolean): ReactTreeCheckResult => {
  const level = hasSymbolicReducer ? ("smt-proved" as const) : ("static-ir-proved" as const)
  const ok = !findings.some((f) => f.severity === "error")
  const proved = ok
    ? [
        {
          subject: "bailout-contracts",
          property: "UpdateQueueAndMemoContracts",
          level,
          detail: hasSymbolicReducer
            ? "Symbolic reducer immutability (ApplyReducer) verified across all branches against ReactUpdateQueue."
            : "All checked bailout, memo, context, and purity contracts passed ReactUpdateQueue verification.",
        },
      ]
    : []
  return upgradeResultWithReceipts(findings, proved, receipts, hasSymbolicReducer)
}

const markMatchedBailoutSmt = (findings: readonly ReactTreeDeepFinding[], hasSymbolicReducer: boolean): ReactTreeDeepFinding[] =>
  hasSymbolicReducer ? findings.map((f) => (f.code === "react-reducer-inplace-mutation-bailout" ? { ...f, level: "smt-proved" as const } : f)) : [...findings]

const collectOneBailoutFile = (
  ts: TsModule,
  file: ReactTreeSourceFile,
  opts: ReactTreeDeepOptions,
  batch: SharedKernelBatch,
  findings: ReactTreeDeepFinding[],
  acc: BailoutBatchAcc
): void => {
  if (!BAILOUT_CUE_RE.test(file.code)) return
  const sf = getReactSourceFile(ts, file, opts.astCache)
  inspectBailoutFile(ts, file.path, sf, findings)
  enqueueBailoutObs(ts, sf, file.path, findings, batch, acc)
}

const maybeApplyBailoutRef = (res: ReturnType<SharedKernelBatch["resultOf"]>, acc: BailoutBatchAcc, findings: ReactTreeDeepFinding[]): void => {
  if (res?.status === "refuted") applyBatchedReducerRefutations(failedMemberSet(res), acc, findings)
}

const finalizeBailout = (
  acc: BailoutBatchAcc,
  _memoActive: boolean,
  findings: ReactTreeDeepFinding[],
  receipts: EngineReceipt[],
  batch: SharedKernelBatch
): ReactTreeCheckResult => {
  const res = batch.resultOf("react/UpdateQueue")
  receipts.push(...receiptOf(res))
  maybeApplyBailoutRef(res, acc, findings)
  const hasSymbolicReducer = acc.redMeta.size > 0 && isKernelResActive(res)
  return finishBailoutResult(hasSymbolicReducer ? markMatchedBailoutSmt(findings, true) : findings, receipts, hasSymbolicReducer)
}

/** Collect bailout, memo, context, and purity obligations across matched files into a shared `UpdateQueue` kernel batch. */
export const prepareBailoutContracts = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions, batch: SharedKernelBatch): Promise<() => ReactTreeCheckResult> => {
  if (!files.some((f) => BAILOUT_CUE_RE.test(f.code))) return emptyCheckResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyCheckResult
  const findings: ReactTreeDeepFinding[] = []
  const receipts: EngineReceipt[] = []
  const acc: BailoutBatchAcc = { redMeta: new Map(), memos: new Map(), matched: new Set() }
  for (const file of files) collectOneBailoutFile(ts, file, opts, batch, findings, acc)
  const memoActive = await runDedupMemoZ3(acc.memos, opts, receipts)
  return () => finalizeBailout(acc, memoActive, findings, receipts, batch)
}

/** Verify React 19 bailout, memo comparator, context stability, and render-purity contracts. */
export const verifyBailoutContracts = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareBailoutContracts(files, opts, batch)
  await batch.flush(opts)
  return finish()
}

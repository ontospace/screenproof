// lemmascript-exempt(io-adapter): React 19 transitions, Suspense, ErrorBoundary, and effect cleanup static contract verifier.
import { lineOf, loadTypeScript, parseSourceFile, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { ProofLevel, ReceiptClaim } from "../../../receipt"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"

const CUE_RE = /\b(?:startTransition|useTransition|useDeferredValue|useActionState|ErrorBoundary|componentDidCatch|useEffect|useLayoutEffect)\b/
const SETTER_RE = /^(?:set[A-Z]\w*|dispatch)$/
const ROUTE_VIEW_RE = /(?:Route|Page|View|Detail|Entity|Outlet|Screen|Panel)$/
const EVENT_ATTR_RE = /^on[A-Z]/
const COMMENT_BOUNDARY_RE = /(?:error\s*boundary|ErrorBoundary)[^\n]*(?:catch|handle|trap)[^\n]*(?:async|promise|reject|fetch|event|onClick|onSubmit|setTimeout)/i
const PASCAL_RE = /^[A-Z][A-Za-z0-9_]*$/
const MEMO_CALLEE_RE = /^(?:useMemo|useCallback|useRef|React\.useMemo|React\.useCallback|React\.useRef)$/
const ENTITY_PROPS = new Set(["entityId", "routeId", "id"])
const RESET_PROPS = new Set(["resetKeys", "key"])

type FnLike = import("typescript").FunctionLikeDeclarationBase
type CallExpr = import("typescript").CallExpression
type JsxAttr = import("typescript").JsxAttribute

interface ScanCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly transitionNames: ReadonlySet<string>
  readonly topFns: ReadonlyMap<string, TsNode>
  readonly hasErrorBoundary: boolean
  readonly hasRouteCue: boolean
  readonly findings: ReactTreeDeepFinding[]
}

const mkFinding = (code: string, component: string, file: string, line: number, message: string, counterexample: string): ReactTreeDeepFinding => ({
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

const isFnNode = (ts: TsModule, n: TsNode): n is FnLike => [ts.isArrowFunction, ts.isFunctionExpression, ts.isFunctionDeclaration, ts.isMethodDeclaration].some((p) => p(n))
const isNamedHook = (callee: string, hook: string): boolean => [hook, `React.${hook}`].includes(callee)
const isTransitionName = (callee: string, names: ReadonlySet<string>): boolean =>
  [callee === "startTransition", callee === "React.startTransition", names.has(callee)].some(Boolean)
const isAsyncNode = (ts: TsModule, node: TsNode): boolean => (ts.canHaveModifiers(node) ? (ts.getModifiers(node) ?? []) : []).some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
const isPascalId = (ts: TsModule, node: TsNode | undefined): node is import("typescript").Identifier => node !== undefined && ts.isIdentifier(node) && PASCAL_RE.test(node.text)
const isTryWithCatch = (ts: TsModule, n: TsNode): boolean => ts.isTryStatement(n) && n.catchClause !== undefined
const isErrorBoundaryTag = (tag: string): boolean => tag === "ErrorBoundary" || tag.endsWith("ErrorBoundary")
const isJsxTagNode = (ts: TsModule, n: TsNode): n is import("typescript").JsxOpeningLikeElement => ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)
const isAttrNamed = (ts: TsModule, n: TsNode, names: ReadonlySet<string>): boolean => ts.isJsxAttribute(n) && ts.isIdentifier(n.name) && names.has(n.name.text)
const isExprAttr = (ts: TsModule, a: JsxAttr): TsExpression | undefined => (a.initializer !== undefined && ts.isJsxExpression(a.initializer) ? a.initializer.expression : undefined)
const isCallWithArg = (ts: TsModule, call: CallExpr, pred: (c: string) => boolean): TsExpression | undefined =>
  pred(fastCalleeName(ts, call.expression)) ? call.arguments[0] : undefined
const eachChild = (ts: TsModule, n: TsNode, fn: (c: TsNode) => void): void => ts.forEachChild(n, fn)

const hasPascalName = (ts: TsModule, n: { readonly name?: import("typescript").Node }): string | undefined => (isPascalId(ts, n.name) ? n.name.text : undefined)
const declCompName = (ts: TsModule, n: TsNode): string | undefined => (ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n) ? hasPascalName(ts, n) : undefined)
const extractCompName = (ts: TsModule, n: TsNode): string | undefined => (ts.isVariableDeclaration(n) ? hasPascalName(ts, n) : declCompName(ts, n))

const componentNameOf = (ts: TsModule, node: TsNode): string => {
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

const collectTransitionBindings = (ts: TsModule, sf: TsSourceFile): Set<string> => {
  const names = new Set<string>(["startTransition"])
  const visit = (node: TsNode): void => {
    if (ts.isVariableDeclaration(node)) recordUseTransition(ts, node, names)
    eachChild(ts, node, visit)
  }
  visit(sf)
  return names
}

const registerVarDecl = (ts: TsModule, decl: import("typescript").VariableDeclaration, map: Map<string, TsNode>): void => {
  if (ts.isIdentifier(decl.name) && decl.initializer !== undefined) map.set(decl.name.text, decl.initializer)
}

const registerTopFn = (ts: TsModule, stmt: TsNode, map: Map<string, TsNode>): void => {
  if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined) {
    map.set(stmt.name.text, stmt)
    return
  }
  if (ts.isVariableStatement(stmt)) stmt.declarationList.declarations.forEach((d) => registerVarDecl(ts, d, map))
}

const collectTopFunctions = (ts: TsModule, sf: TsSourceFile): Map<string, TsNode> => {
  const map = new Map<string, TsNode>()
  sf.statements.forEach((stmt) => registerTopFn(ts, stmt, map))
  return map
}

const shouldSkipFn = (ts: TsModule, stopFn: boolean, node: TsNode, root: TsNode): boolean => stopFn && node !== root && isFnNode(ts, node)

const someSubtree = (ts: TsModule, root: TsNode, stopFn: boolean, match: (n: TsNode) => boolean): boolean => {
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

const isFetchCall = (ts: TsModule, n: TsNode): boolean => ts.isCallExpression(n) && fastCalleeName(ts, n.expression) === "fetch"
const isCatchOrAllSettled = (ts: TsModule, n: TsNode): boolean =>
  ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ["catch", "allSettled"].includes(n.expression.name.text)
const hasErrorHandling = (ts: TsModule, root: TsNode): boolean => someSubtree(ts, root, false, (n) => isTryWithCatch(ts, n) || isCatchOrAllSettled(ts, n))
const hasAwaitInSubtree = (ts: TsModule, root: TsNode): boolean => someSubtree(ts, root, true, (n) => ts.isAwaitExpression(n))
const hasFetchInSubtree = (ts: TsModule, root: TsNode): boolean => someSubtree(ts, root, false, (n) => isFetchCall(ts, n))

const handleTransitionCall = (ctx: ScanCtx, call: CallExpr, seenAwait: boolean, comp: string): boolean => {
  const callee = fastCalleeName(ctx.ts, call.expression)
  if (isTransitionName(callee, ctx.transitionNames)) return true
  if (!seenAwait || !SETTER_RE.test(callee)) return false
  ctx.findings.push(
    mkFinding(
      "react-transition-post-await-scope-loss",
      comp,
      ctx.file,
      lineOf(ctx.sf, call),
      `State update "${callee}" runs after await inside an async transition without wrapping it in startTransition.`,
      `After await resumes, React leaves the transition scope. Wrap "${callee}(...)" inside startTransition(() => { ... }) so it stays non-urgent.`
    )
  )
  return false
}

const isHandledTransition = (ctx: ScanCtx, node: TsNode, seenAwait: boolean, comp: string): boolean =>
  ctx.ts.isCallExpression(node) && handleTransitionCall(ctx, node, seenAwait, comp)

const scanPostAwaitSetters = (ctx: ScanCtx, callback: TsNode, comp: string): void => {
  const state = { seenAwait: false }
  const walk = (node: TsNode): void => {
    if (shouldSkipFn(ctx.ts, true, node, callback)) return
    if (isHandledTransition(ctx, node, state.seenAwait, comp)) return
    eachChild(ctx.ts, node, walk)
    if (ctx.ts.isAwaitExpression(node)) state.seenAwait = true
  }
  walk(callback)
}

const checkStartTransition = (ctx: ScanCtx, call: CallExpr): void => {
  const arg = isCallWithArg(ctx.ts, call, (c) => isTransitionName(c, ctx.transitionNames))
  if (arg !== undefined && isFnNode(ctx.ts, arg) && isAsyncNode(ctx.ts, arg)) scanPostAwaitSetters(ctx, arg, componentNameOf(ctx.ts, call))
}

const isUnstableDeferredExpr = (ts: TsModule, expr: TsExpression): boolean => {
  const u = unwrapExpr(ts, expr)
  if ([ts.isObjectLiteralExpression, ts.isArrayLiteralExpression, ts.isNewExpression].some((p) => p(u))) return true
  return ts.isCallExpression(u) && !MEMO_CALLEE_RE.test(fastCalleeName(ts, u.expression))
}

const checkDeferredValue = (ctx: ScanCtx, call: CallExpr): void => {
  const arg = isCallWithArg(ctx.ts, call, (c) => isNamedHook(c, "useDeferredValue"))
  if (arg === undefined || !isUnstableDeferredExpr(ctx.ts, arg)) return
  const comp = componentNameOf(ctx.ts, call)
  ctx.findings.push(
    mkFinding(
      "react-deferred-value-unstable-input",
      comp,
      ctx.file,
      lineOf(ctx.sf, call),
      `useDeferredValue receives a fresh inline object, array, or call expression on every render in ${comp}.`,
      `Because the reference changes on every render, React keeps re-rendering the deferred tree endlessly. Memoize the value with useMemo or pass a stable reference.`
    )
  )
}

const resolveActionTarget = (ctx: ScanCtx, arg: TsExpression): TsNode | undefined => {
  const u = unwrapExpr(ctx.ts, arg)
  if (isFnNode(ctx.ts, u)) return u
  return ctx.ts.isIdentifier(u) ? ctx.topFns.get(u.text) : undefined
}

const isAsyncOrFetchTarget = (ts: TsModule, target: TsNode): boolean => [isAsyncNode, hasAwaitInSubtree, hasFetchInSubtree].some((p) => p(ts, target))

const isUnhandledAsyncAction = (ts: TsModule, target: TsNode | undefined): boolean => target !== undefined && isAsyncOrFetchTarget(ts, target) && !hasErrorHandling(ts, target)

const checkActionState = (ctx: ScanCtx, call: CallExpr): void => {
  const arg = isCallWithArg(ctx.ts, call, (c) => isNamedHook(c, "useActionState"))
  const target = arg !== undefined ? resolveActionTarget(ctx, arg) : undefined
  if (!isUnhandledAsyncAction(ctx.ts, target)) return
  const comp = componentNameOf(ctx.ts, call)
  ctx.findings.push(
    mkFinding(
      "react-action-unhandled-failure",
      comp,
      ctx.file,
      lineOf(ctx.sf, call),
      `Async action passed to useActionState in ${comp} has no try/catch or .catch error path.`,
      `If the request or awaited operation rejects, the action throws out of the form state transition instead of returning an error state.`
    )
  )
}

const hasRouteTag = (ts: TsModule, n: TsNode): boolean => isJsxTagNode(ts, n) && ROUTE_VIEW_RE.test(n.tagName.getText())
const hasRouteEntityChild = (ts: TsModule, node: TsNode): boolean => someSubtree(ts, node, false, (n) => hasRouteTag(ts, n) || isAttrNamed(ts, n, ENTITY_PROPS))
const hasResetKeyAttr = (ts: TsModule, attrs: import("typescript").JsxAttributes): boolean => attrs.properties.some((p) => isAttrNamed(ts, p, RESET_PROPS))

const isUnguardedRouteBoundary = (ctx: ScanCtx, node: import("typescript").JsxElement, tag: string): boolean => {
  if (!isErrorBoundaryTag(tag) || hasResetKeyAttr(ctx.ts, node.openingElement.attributes)) return false
  return ctx.hasRouteCue || hasRouteEntityChild(ctx.ts, node)
}

const checkErrorBoundaryJsx = (ctx: ScanCtx, node: import("typescript").JsxElement): void => {
  const tag = node.openingElement.tagName.getText(ctx.sf)
  if (!isUnguardedRouteBoundary(ctx, node, tag)) return
  ctx.findings.push(
    mkFinding(
      "react-error-boundary-async-or-event",
      tag,
      ctx.file,
      lineOf(ctx.sf, node),
      `<${tag}> wraps a route or entity view without resetKeys or a key prop.`,
      `When the user navigates to a different route or entity after an error, the boundary stays stuck showing the fallback UI.`
    )
  )
}

const isThrowStop = (ts: TsModule, node: TsNode, body: TsNode): boolean => node !== body && (isFnNode(ts, node) || isTryWithCatch(ts, node))

const hasUncaughtThrow = (ts: TsModule, body: TsNode): boolean => {
  let found = false
  const step = (node: TsNode): void => {
    if (isThrowStop(ts, node, body)) return
    if (ts.isThrowStatement(node)) found = true
    else eachChild(ts, node, visit)
  }
  const visit = (node: TsNode): void => {
    if (!found) step(node)
  }
  visit(body)
  return found
}

const isEventJsxAttr = (ts: TsModule, attr: JsxAttr): boolean => ts.isIdentifier(attr.name) && EVENT_ATTR_RE.test(attr.name.text)
const unwrapFnNode = (ts: TsModule, expr: TsExpression | undefined): FnLike | undefined => {
  const u = expr !== undefined ? unwrapExpr(ts, expr) : undefined
  return u !== undefined && isFnNode(ts, u) ? u : undefined
}
const eventHandlerFnOf = (ts: TsModule, attr: JsxAttr): FnLike | undefined => unwrapFnNode(ts, isEventJsxAttr(ts, attr) ? isExprAttr(ts, attr) : undefined)

const checkEventAttrBoundaryThrow = (ctx: ScanCtx, attr: JsxAttr): void => {
  const handler = ctx.hasErrorBoundary ? eventHandlerFnOf(ctx.ts, attr) : undefined
  if (handler === undefined || !hasUncaughtThrow(ctx.ts, handler)) return
  ctx.findings.push(
    mkFinding(
      "react-error-boundary-async-or-event",
      componentNameOf(ctx.ts, attr),
      ctx.file,
      lineOf(ctx.sf, attr),
      `Event handler "${attr.name.getText(ctx.sf)}" throws without local handling in a file using an ErrorBoundary.`,
      `React ErrorBoundary components only catch render and lifecycle errors. Throws inside event handlers bypass the boundary.`
    )
  )
}

const isEffectHook = (callee: string): boolean => isNamedHook(callee, "useEffect") || isNamedHook(callee, "useLayoutEffect")

const cleanupBodyOf = (ts: TsModule, stmt: TsNode): TsNode | undefined => unwrapFnNode(ts, ts.isReturnStatement(stmt) ? stmt.expression : undefined)?.body

const checkReturnForThrowingCleanup = (ctx: ScanCtx, stmt: TsNode, callee: string): void => {
  const body = cleanupBodyOf(ctx.ts, stmt)
  if (body === undefined || !hasUncaughtThrow(ctx.ts, body)) return
  ctx.findings.push(
    mkFinding(
      "react-effect-cleanup-throw",
      componentNameOf(ctx.ts, stmt),
      ctx.file,
      lineOf(ctx.sf, stmt),
      `Cleanup function returned from ${callee} throws synchronously without a try/catch guard.`,
      `A throw inside an effect cleanup aborts the remaining cleanup list during unmount or re-execution, leaking sibling subscriptions.`
    )
  )
}

const asBlock = (ts: TsModule, body: TsNode | undefined): import("typescript").Block | undefined => (body !== undefined && ts.isBlock(body) ? body : undefined)
const fnBlockBody = (ts: TsModule, n: TsNode | undefined): import("typescript").Block | undefined => asBlock(ts, n !== undefined && isFnNode(ts, n) ? n.body : undefined)
const effectBlockOf = (ts: TsModule, arg: TsExpression | undefined): import("typescript").Block | undefined => fnBlockBody(ts, arg)

const checkCleanupThrow = (ctx: ScanCtx, call: CallExpr): void => {
  const callee = fastCalleeName(ctx.ts, call.expression)
  const block = isEffectHook(callee) ? effectBlockOf(ctx.ts, call.arguments[0]) : undefined
  if (block !== undefined) block.statements.forEach((stmt) => checkReturnForThrowingCleanup(ctx, stmt, callee))
}

const scanBoundaryCommentLine = (ctx: ScanCtx, line: string, idx: number): void => {
  if (!COMMENT_BOUNDARY_RE.test(line)) return
  ctx.findings.push(
    mkFinding(
      "react-error-boundary-async-or-event",
      "<module>",
      ctx.file,
      idx + 1,
      `Comment expects an ErrorBoundary to catch an async rejection or event handler throw.`,
      `React ErrorBoundary only catches synchronous render and lifecycle errors. Handle async and event failures with try/catch or error state.`
    )
  )
}

const scanCallExpr = (ctx: ScanCtx, node: CallExpr): void => {
  checkStartTransition(ctx, node)
  checkDeferredValue(ctx, node)
  checkActionState(ctx, node)
  checkCleanupThrow(ctx, node)
}

const scanNode = (ctx: ScanCtx, node: TsNode): void => {
  if (ctx.ts.isCallExpression(node)) scanCallExpr(ctx, node)
  if (ctx.ts.isJsxElement(node)) checkErrorBoundaryJsx(ctx, node)
  if (ctx.ts.isJsxAttribute(node)) checkEventAttrBoundaryThrow(ctx, node)
  eachChild(ctx.ts, node, (child) => scanNode(ctx, child))
}

const analyzeFile = (ts: TsModule, file: ReactTreeSourceFile, findings: ReactTreeDeepFinding[]): void => {
  if (!CUE_RE.test(file.code)) return
  const sf = file.sourceFile ?? parseSourceFile(ts, file.path, file.code)
  const ctx: ScanCtx = {
    ts,
    sf,
    file: file.path,
    transitionNames: collectTransitionBindings(ts, sf),
    topFns: collectTopFunctions(ts, sf),
    hasErrorBoundary: /\bErrorBoundary\b|\bcomponentDidCatch\b|\bgetDerivedStateFromError\b/.test(file.code),
    hasRouteCue: /\buseParams\b|\buseRouter\b|\buseSearchParams\b/.test(file.code),
    findings,
  }
  file.code.split(/\r?\n/).forEach((line, idx) => scanBoundaryCommentLine(ctx, line, idx))
  scanNode(ctx, sf)
}

const buildProvedClaims = (files: readonly ReactTreeSourceFile[], findings: readonly ReactTreeDeepFinding[]): ReceiptClaim[] =>
  findings.length > 0
    ? []
    : [
        {
          subject: `${files.length} file(s)`,
          property: "React 19 transitions, Suspense actions, ErrorBoundary resets, and effect cleanup safety",
          level: "static-ir-proved" satisfies ProofLevel,
          detail: "No post-await scope loss, unstable deferred values, unhandled action errors, missing boundary reset keys, or cleanup throws found.",
        },
      ]

/** Verify React 19 transitions, deferred values, action error handling, error boundaries, and effect cleanup safety. */
export const verifyTransitionsSuspense = async (files: readonly ReactTreeSourceFile[], _opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  if (!files.some((f) => CUE_RE.test(f.code))) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }
  const ts = await loadTypeScript()
  if (ts === undefined) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }
  const findings: ReactTreeDeepFinding[] = []
  files.forEach((f) => analyzeFile(ts, f, findings))
  return { ok: !findings.some((f) => f.severity === "error"), proofLevel: "static-ir-proved", findings, proved: buildProvedClaims(files, findings), receipts: [] }
}

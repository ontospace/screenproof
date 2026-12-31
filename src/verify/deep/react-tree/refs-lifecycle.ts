// lemmascript-exempt(io-adapter): React 19 ref callback, effect cleanup stale-ref, and useImperativeHandle contract verifier.
import { lineOf, loadTypeScript, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { EngineReceipt } from "../../../receipt"
import { emitRefLifecycle, isKernelActive, upgradeResultWithReceipts } from "./bayleaf-lower"
import { createSharedKernelBatch, type SharedKernelBatch } from "./kernel-batch"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"
import { emptyCheckResult, getReactSourceFile, isAssignOp, isFnLike, type CallExpr } from "./sync-store"

type PropAccess = import("typescript").PropertyAccessExpression
type StaleHit = { readonly node: TsNode; readonly name: string }

const REFS_CUE_RE = /\bref\s*=|\buseImperativeHandle\b|\buseEffect\b|\buseLayoutEffect\b/
const EFFECT_CALLEES = new Set(["useEffect", "React.useEffect", "useLayoutEffect", "React.useLayoutEffect"])
const IMPERATIVE_CALLEES = new Set(["useImperativeHandle", "React.useImperativeHandle"])
const NON_VOID_PUSH_METHODS = new Set(["push", "unshift", "set", "add"])

const isRefAttr = (ts: TsModule, sf: TsSourceFile, node: TsNode): node is import("typescript").JsxAttribute => ts.isJsxAttribute(node) && node.name.getText(sf) === "ref"

const isCurrentAssignLeft = (ts: TsModule, node: TsNode): string | undefined => {
  if (!ts.isBinaryExpression(node) || !isAssignOp(ts, node.operatorToken.kind)) return undefined
  const prop = isCurrentRefAccess(ts, node.left)
  return prop !== undefined ? (prop.expression as import("typescript").Identifier).text : undefined
}

const collectAssignedRefsInCb = (ts: TsModule, cb: TsNode, out: Set<string>): void => {
  const visit = (n: TsNode): void => {
    const name = isCurrentAssignLeft(ts, n)
    if (name !== undefined) out.add(name)
    ts.forEachChild(n, visit)
  }
  visit(cb)
}

const recordJsxRefExpr = (ts: TsModule, raw: TsExpression, out: Set<string>): void => {
  const expr = unwrapExpr(ts, raw)
  if (ts.isIdentifier(expr)) out.add(expr.text)
  else if (isFnLike(ts, expr)) collectAssignedRefsInCb(ts, expr, out)
}

const collectJsxAttachedRefs = (ts: TsModule, sf: TsSourceFile): Set<string> => {
  const refs = new Set<string>()
  const visit = (node: TsNode): void => {
    const raw = isRefAttr(ts, sf, node) ? extractJsxExpr(ts, node) : undefined
    if (raw !== undefined) recordJsxRefExpr(ts, raw, refs)
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return refs
}

const isMutatingRefCall = (ts: TsModule, e: TsExpression): boolean => {
  if (!ts.isCallExpression(e) || !ts.isPropertyAccessExpression(e.expression)) return false
  return NON_VOID_PUSH_METHODS.has(e.expression.name.text)
}

const isBadCallbackRefBody = (ts: TsModule, body: TsExpression): boolean => {
  const e = unwrapExpr(ts, body)
  return (ts.isBinaryExpression(e) && isAssignOp(ts, e.operatorToken.kind)) || isMutatingRefCall(ts, e)
}

const extractJsxExpr = (ts: TsModule, attr: import("typescript").JsxAttribute): TsExpression | undefined => {
  if (attr.initializer === undefined || !ts.isJsxExpression(attr.initializer)) return undefined
  return attr.initializer.expression
}

const isBadArrowRef = (ts: TsModule, raw: TsExpression): boolean => {
  const expr = unwrapExpr(ts, raw)
  if (!ts.isArrowFunction(expr) || ts.isBlock(expr.body)) return false
  return isBadCallbackRefBody(ts, expr.body)
}

const checkCallbackRefAttr = (ts: TsModule, sf: TsSourceFile, file: string, attr: import("typescript").JsxAttribute, out: ReactTreeDeepFinding[]): void => {
  if (attr.name.getText(sf) !== "ref") return
  const raw = extractJsxExpr(ts, attr)
  if (raw === undefined || !isBadArrowRef(ts, raw)) return
  out.push({
    code: "react-callback-ref-implicit-return",
    severity: "error",
    check: "commit-order",
    component: "callback-ref",
    file,
    line: lineOf(sf, attr),
    level: "static-ir-proved",
    message: "Arrow callback `ref` implicitly returns the assigned or mutated value instead of `void` or a cleanup function.",
    counterexample: "React 19 invokes callback ref -> receives a DOM node or number instead of undefined or a cleanup function -> warns or fails on unmount.",
  })
}

const isBinaryWriteTarget = (ts: TsModule, node: PropAccess): boolean => {
  const parent = node.parent
  return parent !== undefined && ts.isBinaryExpression(parent) && isAssignOp(ts, parent.operatorToken.kind) && parent.left === node
}

const isIncDecOp = (ts: TsModule, op: import("typescript").SyntaxKind): boolean => op === ts.SyntaxKind.PlusPlusToken || op === ts.SyntaxKind.MinusMinusToken

const isUnaryIncDec = (ts: TsModule, p: TsNode): p is import("typescript").PrefixUnaryExpression | import("typescript").PostfixUnaryExpression =>
  (ts.isPrefixUnaryExpression(p) || ts.isPostfixUnaryExpression(p)) && isIncDecOp(ts, p.operator)

const isUnaryWriteTarget = (ts: TsModule, node: PropAccess): boolean => node.parent !== undefined && isUnaryIncDec(ts, node.parent) && node.parent.operand === node

const isWriteTarget = (ts: TsModule, node: PropAccess): boolean => isBinaryWriteTarget(ts, node) || isUnaryWriteTarget(ts, node)

const isCurrentRefAccess = (ts: TsModule, node: TsNode): PropAccess | undefined => {
  if (!ts.isPropertyAccessExpression(node) || node.name.text !== "current") return undefined
  return ts.isIdentifier(node.expression) ? node : undefined
}

const staleRefOf = (ts: TsModule, node: TsNode, jsxRefs: ReadonlySet<string>): StaleHit | undefined => {
  const prop = isCurrentRefAccess(ts, node)
  if (prop === undefined) return undefined
  const refName = (prop.expression as import("typescript").Identifier).text
  return jsxRefs.has(refName) && !isWriteTarget(ts, prop) ? { node, name: `${refName}.current` } : undefined
}

const findStaleRefRead = (ts: TsModule, cleanupBody: TsNode, refVars: ReadonlySet<string>): StaleHit | undefined => {
  let hit: StaleHit | undefined
  const visit = (node: TsNode): void => {
    if (hit !== undefined) return
    hit = staleRefOf(ts, node, refVars)
    ts.forEachChild(node, visit)
  }
  visit(cleanupBody)
  return hit
}

const checkCleanupReturn = (
  ts: TsModule,
  sf: TsSourceFile,
  file: string,
  effectName: string,
  expr: TsExpression,
  refVars: ReadonlySet<string>,
  out: ReactTreeDeepFinding[]
): void => {
  const ret = unwrapExpr(ts, expr)
  if (!isFnLike(ts, ret) || ret.body === undefined) return
  const stale = findStaleRefRead(ts, ret.body, refVars)
  if (stale === undefined) return
  out.push({
    code: "react-cleanup-stale-ref-read",
    severity: "warning",
    check: "commit-order",
    component: effectName,
    file,
    line: lineOf(sf, stale.node),
    level: "static-ir-proved",
    message: `Cleanup inside \`${effectName}\` reads \`${stale.name}\` directly instead of capturing its value during setup.`,
    counterexample: `Component unmounts -> React sets \`${stale.name}\` to null -> cleanup reads null instead of the node attached during setup.`,
  })
}

const blockOfFn = (ts: TsModule, cb: TsNode): import("typescript").Block | undefined => (isFnLike(ts, cb) && cb.body !== undefined && ts.isBlock(cb.body) ? cb.body : undefined)

const extractBlockBody = (ts: TsModule, arg: TsExpression | undefined): import("typescript").Block | undefined =>
  arg === undefined ? undefined : blockOfFn(ts, unwrapExpr(ts, arg))

const checkEffectCleanup = (ts: TsModule, sf: TsSourceFile, file: string, effectCall: CallExpr, refVars: ReadonlySet<string>, out: ReactTreeDeepFinding[]): void => {
  const body = extractBlockBody(ts, effectCall.arguments[0])
  if (body === undefined) return
  const effectName = fastCalleeName(ts, effectCall.expression)
  const visit = (node: TsNode): void => {
    if (isFnLike(ts, node)) return
    if (ts.isReturnStatement(node) && node.expression !== undefined) checkCleanupReturn(ts, sf, file, effectName, node.expression, refVars, out)
    ts.forEachChild(node, visit)
  }
  ts.forEachChild(body, visit)
}

const checkImperativeHandle = (ts: TsModule, sf: TsSourceFile, file: string, call: CallExpr, out: ReactTreeDeepFinding[]): void => {
  const deps = call.arguments[2]
  if (deps !== undefined && !(ts.isIdentifier(deps) && deps.text === "undefined")) return
  out.push({
    code: "react-imperative-handle-missing-deps",
    severity: "warning",
    check: "commit-order",
    component: "useImperativeHandle",
    file,
    line: lineOf(sf, call),
    level: "static-ir-proved",
    message: "`useImperativeHandle` omits its dependency array, so the ref handle is recreated on every commit.",
    counterexample: "Any unrelated state update commits -> React detaches and recreates the imperative handle -> parent ref churns every render.",
  })
}

const handleRefsCall = (ts: TsModule, sf: TsSourceFile, file: string, node: CallExpr, refVars: ReadonlySet<string>, out: ReactTreeDeepFinding[]): void => {
  const callee = fastCalleeName(ts, node.expression)
  if (EFFECT_CALLEES.has(callee)) checkEffectCleanup(ts, sf, file, node, refVars, out)
  if (IMPERATIVE_CALLEES.has(callee)) checkImperativeHandle(ts, sf, file, node, out)
}

const inspectRefsFile = (ts: TsModule, file: string, sf: TsSourceFile, out: ReactTreeDeepFinding[]): void => {
  const jsxRefs = collectJsxAttachedRefs(ts, sf)
  const visit = (node: TsNode): void => {
    if (ts.isJsxAttribute(node)) checkCallbackRefAttr(ts, sf, file, node, out)
    if (ts.isCallExpression(node)) handleRefsCall(ts, sf, file, node, jsxRefs, out)
    ts.forEachChild(node, visit)
  }
  visit(sf)
}

const hasRefUnbalanced = (fileFindings: readonly ReactTreeDeepFinding[]): boolean =>
  fileFindings.some((f) => f.code === "react-callback-ref-implicit-return" || f.code === "react-cleanup-stale-ref-read")

const finishRefsResult = (findings: ReactTreeDeepFinding[], receipts: EngineReceipt[], hasFormal: boolean): ReactTreeCheckResult => {
  const level = hasFormal ? ("smt-proved" as const) : ("static-ir-proved" as const)
  const ok = !findings.some((f) => f.severity === "error")
  const proved = ok
    ? [{ subject: "refs-lifecycle", property: "RefsAndCleanupContracts", level, detail: "All checked ref and cleanup lifecycle contracts passed ReactRenderCommit verification." }]
    : []
  return upgradeResultWithReceipts(findings, proved, receipts, hasFormal)
}

const markMatchedSmt = (findings: readonly ReactTreeDeepFinding[], matched: ReadonlySet<string>): ReactTreeDeepFinding[] =>
  findings.map((f) => (matched.has(f.file) ? { ...f, level: "smt-proved" as const } : f))

const collectRefFile = (
  ts: TsModule,
  file: ReactTreeSourceFile,
  opts: ReactTreeDeepOptions,
  batch: SharedKernelBatch,
  findings: ReactTreeDeepFinding[],
  matched: Set<string>
): void => {
  if (!REFS_CUE_RE.test(file.code)) return
  const before = findings.length
  inspectRefsFile(ts, file.path, getReactSourceFile(ts, file, opts.astCache), findings)
  const balanced = !hasRefUnbalanced(findings.slice(before))
  batch.forKernel("react/RenderCommit").add(`refLife:${balanced ? 1 : 0}`, "RefLife", (id) => emitRefLifecycle({ id, balanced }))
  matched.add(file.path)
}

/** Collect ref-lifecycle obligations across matched files into a shared `RenderCommit` kernel batch. */
export const prepareRefsLifecycle = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions, batch: SharedKernelBatch): Promise<() => ReactTreeCheckResult> => {
  if (!files.some((f) => REFS_CUE_RE.test(f.code))) return emptyCheckResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyCheckResult
  const findings: ReactTreeDeepFinding[] = []
  const matched = new Set<string>()
  for (const file of files) collectRefFile(ts, file, opts, batch, findings, matched)
  return () => {
    const res = batch.resultOf("react/RenderCommit")
    const hasFormal = res !== undefined && isKernelActive(res)
    const receipts: EngineReceipt[] = res?.receipt !== undefined ? [res.receipt] : []
    return finishRefsResult(hasFormal ? markMatchedSmt(findings, matched) : findings, receipts, hasFormal)
  }
}

/** Verify React 19 callback ref return values, stale ref reads in cleanup, and `useImperativeHandle` deps. */
export const verifyRefsLifecycle = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareRefsLifecycle(files, opts, batch)
  await batch.flush(opts)
  return finish()
}

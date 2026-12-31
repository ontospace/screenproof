// lemmascript-exempt(io-adapter): React 19 ref callback, effect cleanup stale-ref, and useImperativeHandle contract verifier.
import { lineOf, loadTypeScript, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { EngineReceipt } from "../../../receipt"
import {
  buildRenderCommitModule,
  isKernelActive,
  markFileSmt,
  maybePushReceipt,
  runKernelObligations,
  uniqueModuleName,
  upgradeResultWithReceipts,
  type RefLifecycleSpec,
} from "./bayleaf-lower"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"
import { emptyCheckResult, getReactSourceFile, isAssignOp, isFnLike, type CallExpr } from "./sync-store"

type PropAccess = import("typescript").PropertyAccessExpression
type StaleHit = { readonly node: TsNode; readonly name: string }

const REFS_CUE_RE = /\bref\s*=|\buseImperativeHandle\b|\buseEffect\b|\buseLayoutEffect\b/
const EFFECT_CALLEES = new Set(["useEffect", "React.useEffect", "useLayoutEffect", "React.useLayoutEffect"])
const IMPERATIVE_CALLEES = new Set(["useImperativeHandle", "React.useImperativeHandle"])
const REF_CALLEES = new Set(["useRef", "React.useRef"])
const REF_NAME_RE = /^(?:ref|[A-Za-z0-9_]*Ref)$/
const NON_VOID_PUSH_METHODS = new Set(["push", "unshift", "set", "add"])

const isUseRefCall = (ts: TsModule, init: TsExpression): boolean => ts.isCallExpression(init) && REF_CALLEES.has(fastCalleeName(ts, init.expression))

const isUseRefDecl = (ts: TsModule, node: TsNode): string | undefined => {
  if (!ts.isVariableDeclaration(node) || node.initializer === undefined) return undefined
  return refDeclName(ts, node.name, node.initializer)
}

const refDeclName = (ts: TsModule, name: import("typescript").BindingName, init: TsExpression): string | undefined => {
  if (!ts.isIdentifier(name)) return undefined
  return isUseRefCall(ts, unwrapExpr(ts, init)) ? name.text : undefined
}

const collectUseRefVars = (ts: TsModule, sf: TsSourceFile): Set<string> => {
  const refs = new Set<string>()
  const visit = (node: TsNode): void => {
    const name = isUseRefDecl(ts, node)
    if (name !== undefined) refs.add(name)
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

const isWriteTarget = (ts: TsModule, node: PropAccess): boolean => {
  const parent = node.parent
  if (parent === undefined || !ts.isBinaryExpression(parent)) return false
  return isAssignOp(ts, parent.operatorToken.kind) && parent.left === node
}

const isCurrentRefAccess = (ts: TsModule, node: TsNode): PropAccess | undefined => {
  if (!ts.isPropertyAccessExpression(node) || node.name.text !== "current") return undefined
  return ts.isIdentifier(node.expression) ? node : undefined
}

const isTrackedRefName = (refName: string, refVars: ReadonlySet<string>): boolean => refVars.has(refName) || REF_NAME_RE.test(refName)

const staleRefOf = (ts: TsModule, node: TsNode, refVars: ReadonlySet<string>): StaleHit | undefined => {
  const prop = isCurrentRefAccess(ts, node)
  if (prop === undefined) return undefined
  const refName = (prop.expression as import("typescript").Identifier).text
  return isTrackedRefName(refName, refVars) && !isWriteTarget(ts, prop) ? { node, name: `${refName}.current` } : undefined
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
  const refVars = collectUseRefVars(ts, sf)
  const visit = (node: TsNode): void => {
    if (ts.isJsxAttribute(node)) checkCallbackRefAttr(ts, sf, file, node, out)
    if (ts.isCallExpression(node)) handleRefsCall(ts, sf, file, node, refVars, out)
    ts.forEachChild(node, visit)
  }
  visit(sf)
}

const hasRefUnbalanced = (fileFindings: readonly ReactTreeDeepFinding[]): boolean =>
  fileFindings.some((f) => f.code === "react-callback-ref-implicit-return" || f.code === "react-cleanup-stale-ref-read")

const runRefsKernel = async (
  file: string,
  fileFindings: readonly ReactTreeDeepFinding[],
  opts: ReactTreeDeepOptions
): Promise<{ readonly receipt?: EngineReceipt; readonly proved: boolean }> => {
  const refs: RefLifecycleSpec[] = [{ id: "RefLife_0", balanced: !hasRefUnbalanced(fileFindings) }]
  const modName = uniqueModuleName("UserRefs", file)
  const src = buildRenderCommitModule(modName, { orders: [], refs })
  if (src === undefined) return { proved: false }
  const res = await runKernelObligations("react/RenderCommit", modName, src, file, opts)
  return { ...(res.receipt !== undefined ? { receipt: res.receipt } : {}), proved: isKernelActive(res) }
}

const runOneRefFile = async (
  ts: TsModule,
  file: ReactTreeSourceFile,
  opts: ReactTreeDeepOptions,
  findings: ReactTreeDeepFinding[],
  receipts: EngineReceipt[]
): Promise<boolean> => {
  const before = findings.length
  inspectRefsFile(ts, file.path, getReactSourceFile(ts, file), findings)
  if (!REFS_CUE_RE.test(file.code)) return false
  const kr = await runRefsKernel(file.path, findings.slice(before), opts)
  maybePushReceipt(receipts, kr.receipt)
  return kr.proved
}

const finishRefsResult = (findings: ReactTreeDeepFinding[], receipts: EngineReceipt[], hasFormal: boolean): ReactTreeCheckResult => {
  const level = hasFormal ? ("smt-proved" as const) : ("static-ir-proved" as const)
  const ok = !findings.some((f) => f.severity === "error")
  const proved = ok
    ? [{ subject: "refs-lifecycle", property: "RefsAndCleanupContracts", level, detail: "All checked ref and cleanup lifecycle contracts passed ReactRenderCommit verification." }]
    : []
  return upgradeResultWithReceipts(findings, proved, receipts, hasFormal)
}

const runRefFiles = async (ts: TsModule, files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions): Promise<ReactTreeCheckResult> => {
  let findings: ReactTreeDeepFinding[] = []
  const receipts: EngineReceipt[] = []
  let hasFormal = false
  for (const file of files) {
    const proved = await runOneRefFile(ts, file, opts, findings, receipts)
    hasFormal = hasFormal || proved
    findings = proved ? markFileSmt(findings, file.path) : findings
  }
  return finishRefsResult(findings, receipts, hasFormal)
}

/** Verify React 19 callback ref return values, stale ref reads in cleanup, and `useImperativeHandle` deps. */
export const verifyRefsLifecycle = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  if (!files.some((f) => REFS_CUE_RE.test(f.code))) return emptyCheckResult()
  const ts = await loadTypeScript()
  return ts === undefined ? emptyCheckResult() : runRefFiles(ts, files, opts)
}

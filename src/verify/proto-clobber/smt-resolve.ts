// Batched Z3 QF_S guard resolution and DOM/read finding emitters for prototype-pollution verification.
import type { EngineReceipt } from "../../receipt"
import { lineOf } from "../ast-utils"
import type { SmtRunResult } from "../smt"
import { GLTF_DOCUMENT_METHODS, isDomGlobalName, isEnvMapTarget, isSafeDomGlobalRead } from "./dom-globals"
import { DANGEROUS_KEYS, EMPTY_STRING_SET, SENSITIVE_SINKS, blocksAllDangerousKeys, extractBypassKeyFromModel, solveGuardWithZ3, type TsModule } from "./guards"
import { getCallCalleeTail, isAssignmentOp, isLiteralDangerousKey, isNodeInSensitiveSink, unwrapExpr, type WalkEnv } from "./local-scope"
import type { ProtoClobberFinding, ProtoClobberOptions } from "./portable"

export interface PendingProtoSmt {
  readonly objText: string
  readonly keyText: string
  readonly opText: string
  readonly location: string
  readonly excluded: Set<string>
  readonly clauses: string[]
}

const seenFindingKeys = new WeakMap<ProtoClobberFinding[], Set<string>>()

const pushDedup = (findings: ProtoClobberFinding[], sf: import("../../lang/ts").SourceFile, pos: number, f: ProtoClobberFinding): void => {
  let seen = seenFindingKeys.get(findings)
  if (seen === undefined) {
    seen = new Set<string>()
    seenFindingKeys.set(findings, seen)
  }
  const lc = sf.getLineAndCharacterOfPosition(pos)
  const key = f.code === "dom-clobber-global-read" ? `${f.location}:${f.code}` : `${f.location}:${lc.character + 1}:${f.code}`
  if (seen.has(key)) return
  seen.add(key)
  findings.push(f)
}

const recordWriteOrQueue = (
  sf: import("../../lang/ts").SourceFile,
  pos: number,
  objText: string,
  keyText: string,
  opText: string,
  location: string,
  excluded: ReadonlySet<string>,
  clauses: readonly string[] | undefined,
  smtEnabled: boolean,
  pendingSmt: PendingProtoSmt[],
  findings: ProtoClobberFinding[]
): void => {
  if (clauses !== undefined && clauses.length > 0) {
    if (!smtEnabled) {
      pushDedup(findings, sf, pos, { code: "proto-escape-inconclusive", severity: "inconclusive", location, message: "An unresolved string guard requires an SMT decision." })
      return
    }
    pendingSmt.push({ objText, keyText, opText, location, excluded: new Set(excluded), clauses: [...clauses] })
    return
  }
  const missing = DANGEROUS_KEYS.filter((k) => !excluded.has(k))
  pushDedup(findings, sf, pos, {
    code: "unguarded-proto-write",
    severity: "error",
    location,
    keyExpr: keyText,
    missingKeys: missing,
    message: `Dynamic write "${objText}[${keyText}] ${opText} ..." lacks dominating guard excluding ${missing.join(", ")}.`,
  })
}

const isLocalPlainWriteOk = (ts: TsModule, target: import("../../lang/ts").Expression, keyExpr: import("../../lang/ts").Expression, env: WalkEnv): boolean =>
  [ts.isIdentifier(target), env.localPlain.has(ts.isIdentifier(target) ? target.text : ""), !isLiteralDangerousKey(ts, keyExpr)].every(Boolean)

const isWriteTargetGuarded = (
  ts: TsModule,
  left: import("../../lang/ts").ElementAccessExpression,
  env: WalkEnv,
  isKeySafeExpr: (keyExpr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  isSafeMemberExpr: (expr: import("../../lang/ts").Expression, env: WalkEnv) => boolean
): boolean => {
  const keyExpr = left.argumentExpression
  if (keyExpr === undefined) return true
  const target = unwrapExpr(ts, left.expression)
  return [isEnvMapTarget(ts, target), isKeySafeExpr(keyExpr, env), isSafeMemberExpr(target, env), isLocalPlainWriteOk(ts, target, keyExpr, env)].some(Boolean)
}

const isProtoWriteCandidate = (
  ts: TsModule,
  node: import("../../lang/ts").Node
): node is import("../../lang/ts").BinaryExpression & { readonly left: import("../../lang/ts").ElementAccessExpression } =>
  [
    ts.isBinaryExpression(node),
    ts.isBinaryExpression(node) && isAssignmentOp(ts, node.operatorToken.kind),
    ts.isBinaryExpression(node) && ts.isElementAccessExpression(node.left),
  ].every(Boolean)

const getExcludedForKey = (env: WalkEnv, keyText: string): ReadonlySet<string> => {
  const exact = env.excludedByKey.get(keyText)
  const bareKey = keyText.replace(/!$/, "")
  const bare = bareKey !== keyText ? env.excludedByKey.get(bareKey) : undefined
  if (exact === undefined) return bare ?? EMPTY_STRING_SET
  if (bare === undefined) return exact
  return new Set([...exact, ...bare])
}

/** Check dynamic element-access writes for dominating prototype-pollution guards or queue for Z3 `QF_S`. */
export const checkProtoWriteNode = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  filePath: string,
  node: import("../../lang/ts").Node,
  env: WalkEnv,
  smtClauses: ReadonlyMap<string, readonly string[]>,
  smtEnabled: boolean,
  isKeySafeExpr: (keyExpr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  isSafeMemberExpr: (expr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  pendingSmt: PendingProtoSmt[],
  findings: ProtoClobberFinding[]
): boolean => {
  if (!isProtoWriteCandidate(ts, node)) return false
  if (isWriteTargetGuarded(ts, node.left, env, isKeySafeExpr, isSafeMemberExpr)) return true
  const keyExpr = node.left.argumentExpression!
  const [objText, keyText] = [node.left.expression.getText(sf), keyExpr.getText(sf)]
  const excluded = getExcludedForKey(env, keyText)
  if (blocksAllDangerousKeys(excluded)) return true
  recordWriteOrQueue(
    sf,
    node.getStart(sf),
    objText,
    keyText,
    node.operatorToken.getText(sf),
    `${filePath}:${lineOf(sf, node.getStart(sf))}`,
    excluded,
    smtClauses.get(keyText),
    smtEnabled,
    pendingSmt,
    findings
  )
  return true
}

const EVAL_CALLEES = new Set(["eval", "Function"])

const isEvalCall = (
  ts: TsModule,
  node: import("../../lang/ts").Node
): node is import("../../lang/ts").CallExpression & { readonly expression: import("../../lang/ts").Identifier } =>
  ts.isCallExpression(node) && ts.isIdentifier(node.expression) && EVAL_CALLEES.has(node.expression.text)

const checkEvalNode = (ts: TsModule, sf: import("../../lang/ts").SourceFile, filePath: string, node: import("../../lang/ts").Node, findings: ProtoClobberFinding[]): void => {
  if (!isEvalCall(ts, node)) return
  findings.push({
    code: "proto-escape-inconclusive",
    severity: "inconclusive",
    location: `${filePath}:${lineOf(sf, node.getStart(sf))}`,
    message: `Opaque dynamic execution (${node.expression.text}) prevents closed-world prototype mutation proof.`,
  })
}

const isClobberTarget = (recv: string, prop: string, env: WalkEnv): boolean => {
  if (env.inPlaywrightEval || prop === "ReactNativeWebView" || prop.startsWith("__")) return false
  if (recv === "document" && env.gltfDocImported && GLTF_DOCUMENT_METHODS.has(prop)) return false
  return isDomGlobalName(recv) && !env.shadowedGlobals.has(recv) && !isSafeDomGlobalRead(recv, prop)
}

const isDirectAssignmentLhs = (ts: TsModule, node: import("../../lang/ts").Node): boolean =>
  node.parent !== undefined && ts.isBinaryExpression(node.parent) && isAssignmentOp(ts, node.parent.operatorToken.kind) && node.parent.left === node

const checkDomClobberNode = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  filePath: string,
  node: import("../../lang/ts").Node,
  env: WalkEnv,
  findings: ProtoClobberFinding[]
): void => {
  if (!ts.isPropertyAccessExpression(node) || !ts.isIdentifier(node.expression)) return
  if (isDirectAssignmentLhs(ts, node)) return
  const [recv, prop] = [node.expression.text, node.name.text]
  if (!isClobberTarget(recv, prop, env)) return
  const flowsToSink = isNodeInSensitiveSink(ts, node, SENSITIVE_SINKS)
  if (!flowsToSink && !new Set(["window", "document"]).has(recv)) return
  pushDedup(findings, sf, node.getStart(sf), {
    code: "dom-clobber-global-read",
    severity: flowsToSink ? "error" : "warn",
    location: `${filePath}:${lineOf(sf, node.getStart(sf))}`,
    keyExpr: `${recv}.${prop}`,
    message: `Unshadowed DOM global read "${recv}.${prop}" can be clobbered by named HTML elements (id/name="${prop}").`,
  })
}

const isIfCondNode = (ts: TsModule, p: import("../../lang/ts").Node | undefined, node: import("../../lang/ts").Node): boolean =>
  p !== undefined && ts.isIfStatement(p) && p.expression === node

const isSinkArgNode = (ts: TsModule, p: import("../../lang/ts").Node | undefined, node: import("../../lang/ts").Node): boolean =>
  p !== undefined &&
  ts.isCallExpression(p) &&
  [SENSITIVE_SINKS.has(getCallCalleeTail(ts, p.expression)), p.arguments.includes(node as import("../../lang/ts").Expression)].every(Boolean)

const isSensitiveReadContext = (ts: TsModule, node: import("../../lang/ts").ElementAccessExpression): { readonly hit: boolean; readonly inSink: boolean } => {
  const inSink = isSinkArgNode(ts, node.parent, node)
  return { hit: isIfCondNode(ts, node.parent, node) || inSink, inSink }
}

const isReadSkipped = (
  ts: TsModule,
  node: import("../../lang/ts").ElementAccessExpression,
  env: WalkEnv,
  isKeySafeExpr: (keyExpr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  isSafeMemberExpr: (expr: import("../../lang/ts").Expression, env: WalkEnv) => boolean
): boolean => [isEnvMapTarget(ts, node.expression), isKeySafeExpr(node.argumentExpression!, env), isSafeMemberExpr(node.expression, env)].some(Boolean)

const isReadProtected = (objText: string, keyText: string, env: WalkEnv, inSink: boolean): boolean => {
  const excluded = env.excludedByKey.get(keyText) ?? EMPTY_STRING_SET
  return [blocksAllDangerousKeys(excluded), env.hasOwnPairs.has(`${objText}::${keyText}`), !inSink && !/auth|role|perm|config|admin/i.test(`${objText}.${keyText}`)].some(Boolean)
}

const checkSensitiveReadNode = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  filePath: string,
  node: import("../../lang/ts").Node,
  env: WalkEnv,
  isKeySafeExpr: (keyExpr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  isSafeMemberExpr: (expr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  findings: ProtoClobberFinding[]
): void => {
  if (!ts.isElementAccessExpression(node) || node.argumentExpression === undefined) return
  const ctx = isSensitiveReadContext(ts, node)
  if (!ctx.hit || isReadSkipped(ts, node, env, isKeySafeExpr, isSafeMemberExpr)) return
  const [objText, keyText] = [node.expression.getText(sf), node.argumentExpression.getText(sf)]
  if (isReadProtected(objText, keyText, env, ctx.inSink)) return
  pushDedup(findings, sf, node.getStart(sf), {
    code: "unguarded-dynamic-read",
    severity: "error",
    location: `${filePath}:${lineOf(sf, node.getStart(sf))}`,
    keyExpr: `${objText}[${keyText}]`,
    message: `Sensitive property read "${objText}[${keyText}]" lacks dominating Object.hasOwn(${objText}, ${keyText}) check.`,
  })
}

/** Check `eval`/`Function` escapes, DOM global clobbering, and unguarded sensitive dynamic reads for one AST node. */
export const checkProtoReadAndEscapeNode = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  filePath: string,
  node: import("../../lang/ts").Node,
  env: WalkEnv,
  isKeySafeExpr: (keyExpr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  isSafeMemberExpr: (expr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  findings: ProtoClobberFinding[]
): void => {
  checkEvalNode(ts, sf, filePath, node, findings)
  checkDomClobberNode(ts, sf, filePath, node, env, findings)
  checkSensitiveReadNode(ts, sf, filePath, node, env, isKeySafeExpr, isSafeMemberExpr, findings)
}

const pushSmtBypassFinding = (res: SmtRunResult, p: PendingProtoSmt, findings: ProtoClobberFinding[]): void => {
  const bypass = extractBypassKeyFromModel(res.model)
  const missing = bypass !== undefined ? [bypass] : DANGEROUS_KEYS.filter((k) => !p.excluded.has(k))
  const byText = bypass !== undefined ? `"${bypass}"` : missing.join(", ")
  findings.push({
    code: "unguarded-proto-write",
    severity: "error",
    location: p.location,
    receipt: res.receipt,
    keyExpr: p.keyText,
    missingKeys: missing,
    message: `Dynamic write "${p.objText}[${p.keyText}] ${p.opText} ..." can be bypassed by ${byText} despite non-literal guard.`,
  })
}

const recordSmtOutcome = (res: SmtRunResult, p: PendingProtoSmt, receipts: EngineReceipt[], findings: ProtoClobberFinding[]): boolean => {
  if (res.receipt !== undefined) receipts.push(res.receipt)
  if (res.status === "sat") pushSmtBypassFinding(res, p, findings)
  else if (res.status !== "unsat")
    findings.push({ location: p.location, code: "proto-escape-inconclusive", severity: "inconclusive", message: res.reason ?? "No solver decision for this string guard." })
  return res.status === "sat" || res.status === "unsat"
}

/** Resolve all queued non-literal key guards via Z3 `QF_S` and append receipts/findings. */
export const resolvePendingProtoSmt = async (
  pendingSmt: readonly PendingProtoSmt[],
  smtMemo: Map<string, SmtRunResult>,
  options: ProtoClobberOptions,
  receipts: EngineReceipt[],
  findings: ProtoClobberFinding[]
): Promise<boolean> => {
  const outcomes = pendingSmt.length > 0 ? await Promise.all(pendingSmt.map((p) => solveGuardWithZ3(p.excluded, p.clauses, smtMemo, options))) : []
  return outcomes.reduce((acc, res, i) => recordSmtOutcome(res, pendingSmt[i]!, receipts, findings) || acc, false)
}

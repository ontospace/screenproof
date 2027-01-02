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

const PRIMITIVE_CTORS = new Set(["String", "Number", "Boolean", "Symbol", "BigInt"])
const SAFE_CONST_LITERAL_DISALLOW = new Set(["__proto__", "constructor", "prototype"])

const buildPrimitiveBinaryOps = (ts: TsModule): ReadonlySet<import("../../lang/ts").SyntaxKind> => {
  const k = ts.SyntaxKind
  return new Set([
    k.LessThanToken,
    k.LessThanEqualsToken,
    k.GreaterThanToken,
    k.GreaterThanEqualsToken,
    k.EqualsEqualsToken,
    k.ExclamationEqualsToken,
    k.EqualsEqualsEqualsToken,
    k.ExclamationEqualsEqualsToken,
    k.MinusToken,
    k.AsteriskToken,
    k.SlashToken,
    k.PercentToken,
    k.AsteriskAsteriskToken,
    k.LessThanLessThanToken,
    k.GreaterThanGreaterThanToken,
    k.GreaterThanGreaterThanGreaterThanToken,
    k.AmpersandToken,
    k.BarToken,
    k.CaretToken,
  ])
}

const bindingContainsName = (ts: TsModule, binding: import("../../lang/ts").BindingName, name: string): boolean => {
  if (ts.isIdentifier(binding)) return binding.text === name
  return binding.elements.some((el) => ts.isBindingElement(el) && bindingContainsName(ts, el.name, name))
}

const findVarDeclInStatements = (ts: TsModule, stmts: readonly import("../../lang/ts").Statement[], name: string): import("../../lang/ts").VariableDeclaration | undefined => {
  for (const stmt of stmts) {
    if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.name.text === name) return decl
      }
    }
  }
  return undefined
}

const hasDeclInStatements = (ts: TsModule, stmts: readonly import("../../lang/ts").Statement[], name: string): boolean => {
  for (const stmt of stmts) {
    if (ts.isImportDeclaration(stmt) && stmt.importClause) {
      if (stmt.importClause.name?.text === name) return true
      const nb = stmt.importClause.namedBindings
      if (nb && ts.isNamespaceImport(nb) && nb.name.text === name) return true
      if (nb && ts.isNamedImports(nb) && nb.elements.some((el) => el.name.text === name)) return true
    } else if (ts.isVariableStatement(stmt)) {
      if (stmt.declarationList.declarations.some((d) => bindingContainsName(ts, d.name, name))) return true
    } else if ((ts.isFunctionDeclaration(stmt) || ts.isClassDeclaration(stmt)) && stmt.name?.text === name) {
      return true
    }
  }
  return false
}

const isBindingShadowed = (ts: TsModule, siteNode: import("../../lang/ts").Node, name: string): boolean => {
  for (let cur: import("../../lang/ts").Node | undefined = siteNode; cur !== undefined; cur = cur.parent) {
    if (ts.isBlock(cur) && hasDeclInStatements(ts, cur.statements, name)) return true
    if (ts.isSourceFile(cur) && hasDeclInStatements(ts, cur.statements, name)) return true
    if (ts.isFunctionLike(cur)) {
      if (cur.parameters.some((p) => ts.isParameter(p) && bindingContainsName(ts, p.name, name))) return true
      if ((ts.isFunctionDeclaration(cur) || ts.isFunctionExpression(cur)) && cur.name?.text === name) return true
    }
    if (ts.isCatchClause(cur) && cur.variableDeclaration && bindingContainsName(ts, cur.variableDeclaration.name, name)) return true
    if ((ts.isForStatement(cur) || ts.isForOfStatement(cur) || ts.isForInStatement(cur)) && cur.initializer && ts.isVariableDeclarationList(cur.initializer)) {
      if (cur.initializer.declarations.some((d) => bindingContainsName(ts, d.name, name))) return true
    }
  }
  return false
}

const findLexicalVarDecl = (
  ts: TsModule,
  siteNode: import("../../lang/ts").Node,
  name: string
): { decl?: import("../../lang/ts").VariableDeclaration; scope: import("../../lang/ts").Node } => {
  let rootScope: import("../../lang/ts").Node = siteNode
  for (let cur: import("../../lang/ts").Node | undefined = siteNode; cur !== undefined; cur = cur.parent) {
    rootScope = cur
    if (ts.isBlock(cur)) {
      const found = findVarDeclInStatements(ts, cur.statements, name)
      if (found) return { decl: found, scope: cur }
    } else if (ts.isSourceFile(cur)) {
      const found = findVarDeclInStatements(ts, cur.statements, name)
      if (found) return { decl: found, scope: cur }
    } else if (ts.isFunctionLike(cur)) {
      if (cur.parameters.some((p) => ts.isParameter(p) && bindingContainsName(ts, p.name, name))) return { scope: cur }
    } else if (ts.isCatchClause(cur) && cur.variableDeclaration && bindingContainsName(ts, cur.variableDeclaration.name, name)) {
      return { scope: cur }
    }
  }
  return { scope: rootScope }
}

const isReassignedInScope = (ts: TsModule, scope: import("../../lang/ts").Node, name: string): boolean => {
  let hit = false
  const visit = (n: import("../../lang/ts").Node): void => {
    if (hit) return
    if (ts.isBinaryExpression(n) && isAssignmentOp(ts, n.operatorToken.kind) && ts.isIdentifier(n.left) && n.left.text === name) {
      hit = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(scope)
  return hit
}

const isNonProtoInitExpr = (ts: TsModule, raw: import("../../lang/ts").Expression, siteNode: import("../../lang/ts").Node, env: WalkEnv, seen: Set<string>): boolean => {
  const expr = unwrapExpr(ts, raw)
  if (ts.isObjectLiteralExpression(expr)) return true
  if (ts.isConditionalExpression(expr)) {
    return isNonProtoInitExpr(ts, expr.whenTrue, siteNode, env, seen) && isNonProtoInitExpr(ts, expr.whenFalse, siteNode, env, seen)
  }
  if (ts.isBinaryExpression(expr) && (expr.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || expr.operatorToken.kind === ts.SyntaxKind.BarBarToken)) {
    return isNonProtoInitExpr(ts, expr.left, siteNode, env, seen) && isNonProtoInitExpr(ts, expr.right, siteNode, env, seen)
  }
  if (ts.isElementAccessExpression(expr) && expr.argumentExpression !== undefined) {
    const key = unwrapExpr(ts, expr.argumentExpression)
    if (ts.isStringLiteral(key) || ts.isNoSubstitutionTemplateLiteral(key)) return !SAFE_CONST_LITERAL_DISALLOW.has(key.text)
    if (ts.isIdentifier(key) && env.constSafeKeys.has(key.text)) return true
    return false
  }
  if (ts.isIdentifier(expr)) {
    if (expr.text === "prototype" || seen.has(expr.text)) return false
    seen.add(expr.text)
    const { decl, scope } = findLexicalVarDecl(ts, siteNode, expr.text)
    if (!decl || !decl.initializer || isReassignedInScope(ts, scope, expr.text)) return false
    return isNonProtoInitExpr(ts, decl.initializer, decl, env, seen)
  }
  return false
}

const isDefinitelyNonProtoLocalTarget = (ts: TsModule, target: import("../../lang/ts").Expression, siteNode: import("../../lang/ts").Node, env: WalkEnv): boolean => {
  if (!ts.isIdentifier(target)) return false
  const { decl, scope } = findLexicalVarDecl(ts, siteNode, target.text)
  if (!decl || !decl.initializer || isReassignedInScope(ts, scope, target.text)) return false
  return isNonProtoInitExpr(ts, decl.initializer, decl, env, new Set([target.text]))
}

const isDefinitelyPrimitiveExpr = (ts: TsModule, raw: import("../../lang/ts").Expression, siteNode: import("../../lang/ts").Node, env: WalkEnv): boolean => {
  const expr = unwrapExpr(ts, raw)
  if (
    ts.isNumericLiteral(expr) ||
    ts.isStringLiteral(expr) ||
    ts.isNoSubstitutionTemplateLiteral(expr) ||
    ts.isTemplateExpression(expr) ||
    ts.isBigIntLiteral(expr) ||
    expr.kind === ts.SyntaxKind.TrueKeyword ||
    expr.kind === ts.SyntaxKind.FalseKeyword ||
    expr.kind === ts.SyntaxKind.UndefinedKeyword ||
    ts.isVoidExpression(expr) ||
    ts.isTypeOfExpression(expr)
  ) {
    return true
  }
  if (ts.isIdentifier(expr) && (expr.text === "undefined" || env.numericIds.has(expr.text))) return true
  if (ts.isPrefixUnaryExpression(expr)) {
    return (
      expr.operator === ts.SyntaxKind.ExclamationToken ||
      expr.operator === ts.SyntaxKind.PlusToken ||
      expr.operator === ts.SyntaxKind.MinusToken ||
      expr.operator === ts.SyntaxKind.TildeToken
    )
  }
  if (ts.isBinaryExpression(expr)) {
    const k = expr.operatorToken.kind
    if (buildPrimitiveBinaryOps(ts).has(k)) return true
    if (k === ts.SyntaxKind.AmpersandAmpersandToken || k === ts.SyntaxKind.BarBarToken) {
      return isDefinitelyPrimitiveExpr(ts, expr.left, siteNode, env) && isDefinitelyPrimitiveExpr(ts, expr.right, siteNode, env)
    }
  }
  if (ts.isCallExpression(expr) && ts.isIdentifier(expr.expression) && PRIMITIVE_CTORS.has(expr.expression.text)) {
    return !isBindingShadowed(ts, siteNode, expr.expression.text)
  }
  return false
}

const isLocalPlainWriteOk = (ts: TsModule, target: import("../../lang/ts").Expression, keyExpr: import("../../lang/ts").Expression, env: WalkEnv): boolean =>
  [ts.isIdentifier(target), env.localPlain.has(ts.isIdentifier(target) ? target.text : ""), !isLiteralDangerousKey(ts, keyExpr)].every(Boolean)

const isWriteTargetGuarded = (
  ts: TsModule,
  node: import("../../lang/ts").BinaryExpression & { readonly left: import("../../lang/ts").ElementAccessExpression },
  env: WalkEnv,
  isKeySafeExpr: (keyExpr: import("../../lang/ts").Expression, env: WalkEnv) => boolean,
  isSafeMemberExpr: (expr: import("../../lang/ts").Expression, env: WalkEnv) => boolean
): boolean => {
  const { left } = node
  const keyExpr = left.argumentExpression
  if (keyExpr === undefined) return true
  const target = unwrapExpr(ts, left.expression)
  const singleLevelPrimitive =
    node.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
    !isLiteralDangerousKey(ts, keyExpr) &&
    isDefinitelyNonProtoLocalTarget(ts, target, node, env) &&
    isDefinitelyPrimitiveExpr(ts, node.right, node, env)
  const isUnaryNumericIndex = (e: import("../../lang/ts").Expression): boolean => {
    const inner = unwrapExpr(ts, e)
    return (
      (ts.isPostfixUnaryExpression(inner) || ts.isPrefixUnaryExpression(inner)) &&
      (inner.operator === ts.SyntaxKind.PlusPlusToken || inner.operator === ts.SyntaxKind.MinusMinusToken)
    )
  }
  return [
    isEnvMapTarget(ts, target),
    isKeySafeExpr(keyExpr, env),
    isUnaryNumericIndex(keyExpr),
    isSafeMemberExpr(target, env),
    isLocalPlainWriteOk(ts, target, keyExpr, env),
    singleLevelPrimitive,
  ].some(Boolean)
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

const getExcludedForKey = (ts: TsModule, env: WalkEnv, keyExpr: import("../../lang/ts").Expression, keyText: string): ReadonlySet<string> => {
  const exact = env.excludedByKey.get(keyText)
  const bareKey = keyText.replace(/!$/, "")
  const bare = bareKey !== keyText ? env.excludedByKey.get(bareKey) : undefined
  const unwrapped = unwrapExpr(ts, keyExpr)
  const unwrappedSet = ts.isIdentifier(unwrapped) ? env.excludedByKey.get(unwrapped.text) : undefined
  const merged = new Set<string>([...(exact ?? []), ...(bare ?? []), ...(unwrappedSet ?? [])])
  return merged.size > 0 ? merged : EMPTY_STRING_SET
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
  if (isWriteTargetGuarded(ts, node, env, isKeySafeExpr, isSafeMemberExpr)) return true
  const keyExpr = node.left.argumentExpression!
  const [objText, keyText] = [node.left.expression.getText(sf), keyExpr.getText(sf)]
  const excluded = getExcludedForKey(ts, env, keyExpr, keyText)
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

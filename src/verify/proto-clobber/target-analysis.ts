// Sound class-field safe-container invalidation and nested/aliased proto-write impact classification.
import type { TsModule } from "./guards"
import { isAssignmentOp, unwrapExpr, type WalkEnv } from "./local-scope"
import { isSafeArrayOrMapType, isSafeContainerInit } from "./safe-types"

type TsExpr = import("../../lang/ts").Expression
type TsNode = import("../../lang/ts").Node
type TsClassLike = import("../../lang/ts").ClassLikeDeclaration

export type ProtoWriteImpact = "global-proto-pollution" | "local-proto-clobber"

export interface ProtoWriteClassification {
  readonly impact: ProtoWriteImpact
  readonly baseKeyExpr?: string
}

const getClassFieldName = (ts: TsModule, name: import("../../lang/ts").PropertyName): string | undefined =>
  ts.isIdentifier(name) || ts.isPrivateIdentifier(name) ? name.text : undefined

const hasModifier = (ts: TsModule, node: TsNode, kind: import("../../lang/ts").SyntaxKind): boolean =>
  ts.canHaveModifiers(node) && (ts.getModifiers(node)?.some((m) => m.kind === kind) ?? false)

const isLitStr = (ts: TsModule, expr: TsExpr): string | undefined => {
  const inner = unwrapExpr(ts, expr)
  return ts.isStringLiteral(inner) || ts.isNoSubstitutionTemplateLiteral(inner) ? inner.text : undefined
}

const isThisRef = (ts: TsModule, raw: TsExpr, thisAliases: ReadonlySet<string>, className: string | undefined): boolean => {
  const e = unwrapExpr(ts, raw)
  if (e.kind === ts.SyntaxKind.ThisKeyword) return true
  return ts.isIdentifier(e) && (thisAliases.has(e.text) || (className !== undefined && e.text === className))
}

const isObjectOrReflectCall = (ts: TsModule, call: import("../../lang/ts").CallExpression, recv: string, methods: ReadonlySet<string>): boolean =>
  ts.isPropertyAccessExpression(call.expression) &&
  ts.isIdentifier(call.expression.expression) &&
  call.expression.expression.text === recv &&
  methods.has(call.expression.name.text)

const OBJ_BULK_MUTATORS = new Set(["assign", "defineProperties"])

const collectThisAliases = (ts: TsModule, classDecl: TsClassLike): Set<string> => {
  const aliases = new Set<string>()
  const scan = (n: TsNode): void => {
    if (n !== classDecl && (ts.isClassDeclaration(n) || ts.isClassExpression(n))) return
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      if (unwrapExpr(ts, n.initializer).kind === ts.SyntaxKind.ThisKeyword) aliases.add(n.name.text)
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(n.left)) {
      if (unwrapExpr(ts, n.right).kind === ts.SyntaxKind.ThisKeyword) aliases.add(n.left.text)
    }
    ts.forEachChild(n, scan)
  }
  for (const m of classDecl.members) scan(m)
  return aliases
}

const invalidateAllPublic = (candidates: ReadonlySet<string>, invalidated: Set<string>): void => {
  for (const name of candidates) if (!name.startsWith("#")) invalidated.add(name)
}

const invalidateTargetExpr = (
  ts: TsModule,
  target: TsNode,
  candidates: ReadonlySet<string>,
  invalidated: Set<string>,
  thisAliases: ReadonlySet<string>,
  className: string | undefined
): void => {
  const expr = ts.isExpression(target) ? unwrapExpr(ts, target) : undefined
  if (expr === undefined) return
  if (ts.isPropertyAccessExpression(expr) && isThisRef(ts, expr.expression, thisAliases, className)) {
    if (candidates.has(expr.name.text)) invalidated.add(expr.name.text)
    return
  }
  if (ts.isElementAccessExpression(expr) && isThisRef(ts, expr.expression, thisAliases, className) && expr.argumentExpression !== undefined) {
    const key = isLitStr(ts, expr.argumentExpression)
    if (key !== undefined) {
      if (candidates.has(key)) invalidated.add(key)
    } else {
      invalidateAllPublic(candidates, invalidated)
    }
    return
  }
  if (ts.isObjectLiteralExpression(expr)) {
    for (const p of expr.properties) {
      if (ts.isPropertyAssignment(p)) invalidateTargetExpr(ts, p.initializer, candidates, invalidated, thisAliases, className)
      else if (ts.isSpreadAssignment(p)) invalidateTargetExpr(ts, p.expression, candidates, invalidated, thisAliases, className)
    }
  } else if (ts.isArrayLiteralExpression(expr)) {
    for (const el of expr.elements) {
      if (ts.isSpreadElement(el)) invalidateTargetExpr(ts, el.expression, candidates, invalidated, thisAliases, className)
      else invalidateTargetExpr(ts, el, candidates, invalidated, thisAliases, className)
    }
  }
}

const handleDirectAssignment = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  node: import("../../lang/ts").BinaryExpression,
  candidates: ReadonlySet<string>,
  invalidated: Set<string>,
  thisAliases: ReadonlySet<string>,
  className: string | undefined
): void => {
  const isEq = node.operatorToken.kind === ts.SyntaxKind.EqualsToken
  const left = unwrapExpr(ts, node.left)
  if (ts.isPropertyAccessExpression(left) && isThisRef(ts, left.expression, thisAliases, className)) {
    if (candidates.has(left.name.text) && !(isEq && isSafeContainerInit(ts, sf, node.right))) invalidated.add(left.name.text)
    return
  }
  if (ts.isElementAccessExpression(left) && isThisRef(ts, left.expression, thisAliases, className) && left.argumentExpression !== undefined) {
    const key = isLitStr(ts, left.argumentExpression)
    if (key !== undefined) {
      if (candidates.has(key) && !(isEq && isSafeContainerInit(ts, sf, node.right))) invalidated.add(key)
    } else {
      invalidateAllPublic(candidates, invalidated)
    }
    return
  }
  invalidateTargetExpr(ts, left, candidates, invalidated, thisAliases, className)
}

const handleMutatingCall = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  call: import("../../lang/ts").CallExpression,
  candidates: ReadonlySet<string>,
  invalidated: Set<string>,
  thisAliases: ReadonlySet<string>,
  className: string | undefined
): void => {
  const arg0 = call.arguments[0]
  if (arg0 === undefined) return
  if (isObjectOrReflectCall(ts, call, "Object", OBJ_BULK_MUTATORS) && isThisRef(ts, arg0, thisAliases, className)) {
    invalidateAllPublic(candidates, invalidated)
    return
  }
  if (isObjectOrReflectCall(ts, call, "Object", new Set(["defineProperty"])) && isThisRef(ts, arg0, thisAliases, className)) {
    const key = call.arguments[1] !== undefined ? isLitStr(ts, call.arguments[1]) : undefined
    if (key !== undefined) {
      if (candidates.has(key)) invalidated.add(key)
    } else invalidateAllPublic(candidates, invalidated)
    return
  }
  if (isObjectOrReflectCall(ts, call, "Reflect", new Set(["set"])) && isThisRef(ts, arg0, thisAliases, className)) {
    const key = call.arguments[1] !== undefined ? isLitStr(ts, call.arguments[1]) : undefined
    const val = call.arguments[2]
    if (key !== undefined) {
      if (candidates.has(key) && !(val !== undefined && isSafeContainerInit(ts, sf, val))) invalidated.add(key)
    } else invalidateAllPublic(candidates, invalidated)
    return
  }
  if (isObjectOrReflectCall(ts, call, "Object", new Set(["setPrototypeOf"]))) {
    const target = unwrapExpr(ts, arg0)
    const proto = call.arguments[1] !== undefined ? unwrapExpr(ts, call.arguments[1]) : undefined
    if (
      ts.isPropertyAccessExpression(target) &&
      isThisRef(ts, target.expression, thisAliases, className) &&
      candidates.has(target.name.text) &&
      proto?.kind !== ts.SyntaxKind.NullKeyword
    ) {
      invalidated.add(target.name.text)
    }
  }
}

const collectInvalidatedClassFields = (ts: TsModule, sf: import("../../lang/ts").SourceFile, classDecl: TsClassLike, candidates: ReadonlySet<string>): Set<string> => {
  const invalidated = new Set<string>()
  if (candidates.size === 0) return invalidated
  const className = classDecl.name?.text
  const thisAliases = collectThisAliases(ts, classDecl)
  const scan = (n: TsNode): void => {
    if (n !== classDecl && (ts.isClassDeclaration(n) || ts.isClassExpression(n))) return
    if (ts.isBinaryExpression(n) && isAssignmentOp(ts, n.operatorToken.kind)) {
      handleDirectAssignment(ts, sf, n, candidates, invalidated, thisAliases, className)
    } else if (ts.isDeleteExpression(n)) {
      invalidateTargetExpr(ts, n.expression, candidates, invalidated, thisAliases, className)
    } else if ((ts.isForOfStatement(n) || ts.isForInStatement(n)) && !ts.isVariableDeclarationList(n.initializer)) {
      invalidateTargetExpr(ts, n.initializer, candidates, invalidated, thisAliases, className)
    } else if (ts.isCallExpression(n)) {
      handleMutatingCall(ts, sf, n, candidates, invalidated, thisAliases, className)
    }
    ts.forEachChild(n, scan)
  }
  for (const m of classDecl.members) scan(m)
  return invalidated
}

/**
 * Collect safe-container class fields (including `Object.create(null)`, `new Map()`, `new Set()`,
 * TypedArrays, arrays) while invalidating any field reassigned to a non-safe/unknown value inside
 * the class. For cross-file exports (`exportedOnly = true`), untyped mutable public fields are excluded.
 */
export const collectClassSafeProps = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  classDecl: TsClassLike,
  safeContainerTypes: ReadonlySet<string>,
  exportedOnly: boolean
): Set<string> => {
  const candidates = new Set<string>()
  const unsafeDeclared = new Set<string>()
  for (const m of classDecl.members) {
    if (!ts.isPropertyDeclaration(m)) continue
    const fname = getClassFieldName(ts, m.name)
    if (fname === undefined) continue
    if (isSafeArrayOrMapType(ts, m.type, safeContainerTypes)) {
      candidates.add(fname)
      continue
    }
    if (m.initializer === undefined || !isSafeContainerInit(ts, sf, m.initializer)) {
      unsafeDeclared.add(fname)
      continue
    }
    if (exportedOnly) {
      const restricted = ts.isPrivateIdentifier(m.name) || hasModifier(ts, m, ts.SyntaxKind.PrivateKeyword) || hasModifier(ts, m, ts.SyntaxKind.ReadonlyKeyword)
      if (!restricted) {
        unsafeDeclared.add(fname)
        continue
      }
    }
    candidates.add(fname)
  }
  for (const bad of unsafeDeclared) candidates.delete(bad)
  const invalidated = collectInvalidatedClassFields(ts, sf, classDecl, candidates)
  for (const bad of invalidated) candidates.delete(bad)
  return candidates
}

/** Walk up the AST to the nearest enclosing class declaration/expression, if any. */
export const findEnclosingClassNode = (ts: TsModule, node: TsNode): TsClassLike | undefined => {
  for (let cur: TsNode | undefined = node.parent; cur !== undefined; cur = cur.parent) {
    if (ts.isClassDeclaration(cur) || ts.isClassExpression(cur)) return cur
  }
  return undefined
}

export const bindingContainsName = (ts: TsModule, binding: import("../../lang/ts").BindingName, name: string): boolean => {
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

export const findLexicalVarDecl = (ts: TsModule, siteNode: TsNode, name: string): { decl?: import("../../lang/ts").VariableDeclaration; scope: TsNode } => {
  let rootScope: TsNode = siteNode
  for (let cur: TsNode | undefined = siteNode; cur !== undefined; cur = cur.parent) {
    rootScope = cur
    if (ts.isBlock(cur) || ts.isSourceFile(cur)) {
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

export const isReassignedInScope = (ts: TsModule, scope: TsNode, name: string): boolean => {
  let hit = false
  const visit = (n: TsNode): void => {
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

export interface ProtoClassifyDeps {
  readonly isKeySafeExpr: (keyExpr: TsExpr, env: WalkEnv) => boolean
  readonly isSafeMemberExpr: (expr: TsExpr, env: WalkEnv) => boolean
  readonly isEnvMap: (rawExpr: TsExpr) => boolean
  readonly getExcluded: (keyExpr: TsExpr) => ReadonlySet<string>
}

const isProtoChainSafe = (keyExpr: TsExpr, deps: ProtoClassifyDeps, env: WalkEnv): boolean => deps.isKeySafeExpr(keyExpr, env) || deps.getExcluded(keyExpr).has("__proto__")

const classifyNestedTarget = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  rawTarget: TsExpr,
  siteNode: TsNode,
  env: WalkEnv,
  deps: ProtoClassifyDeps,
  seen: Set<string>
): ProtoWriteClassification => {
  const target = unwrapExpr(ts, rawTarget)
  if (ts.isElementAccessExpression(target) && target.argumentExpression !== undefined) {
    const base = unwrapExpr(ts, target.expression)
    const k1 = target.argumentExpression
    if (deps.isEnvMap(base) || deps.isSafeMemberExpr(base, env)) return { impact: "local-proto-clobber" }
    if (!isProtoChainSafe(k1, deps, env)) return { impact: "global-proto-pollution", baseKeyExpr: k1.getText(sf) }
    if (ts.isElementAccessExpression(base) && base.argumentExpression !== undefined) {
      const base0 = unwrapExpr(ts, base.expression)
      const k0 = base.argumentExpression
      const excl0 = deps.getExcluded(k0)
      const excl1 = deps.getExcluded(k1)
      if (
        !deps.isEnvMap(base0) &&
        !deps.isSafeMemberExpr(base0, env) &&
        !deps.isKeySafeExpr(k0, env) &&
        !excl0.has("constructor") &&
        !deps.isKeySafeExpr(k1, env) &&
        !excl1.has("prototype")
      ) {
        return { impact: "global-proto-pollution", baseKeyExpr: `${k0.getText(sf)} -> ${k1.getText(sf)}` }
      }
    }
    return { impact: "local-proto-clobber" }
  }
  if (ts.isConditionalExpression(target)) {
    const t = classifyNestedTarget(ts, sf, target.whenTrue, siteNode, env, deps, seen)
    return t.impact === "global-proto-pollution" ? t : classifyNestedTarget(ts, sf, target.whenFalse, siteNode, env, deps, seen)
  }
  if (ts.isBinaryExpression(target) && (target.operatorToken.kind === ts.SyntaxKind.BarBarToken || target.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken)) {
    const l = classifyNestedTarget(ts, sf, target.left, siteNode, env, deps, seen)
    return l.impact === "global-proto-pollution" ? l : classifyNestedTarget(ts, sf, target.right, siteNode, env, deps, seen)
  }
  if (ts.isIdentifier(target) && !seen.has(target.text)) {
    seen.add(target.text)
    const { decl, scope } = findLexicalVarDecl(ts, siteNode, target.text)
    if (decl?.initializer !== undefined && !isReassignedInScope(ts, scope, target.text)) {
      return classifyNestedTarget(ts, sf, decl.initializer, decl, env, deps, seen)
    }
  }
  return { impact: "local-proto-clobber" }
}

/** Classify whether an unguarded dynamic write can directly mutate `Object.prototype` or only clobber a plain object. */
export const classifyProtoWrite = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  rawTarget: TsExpr,
  siteNode: TsNode,
  env: WalkEnv,
  deps: ProtoClassifyDeps
): ProtoWriteClassification => classifyNestedTarget(ts, sf, rawTarget, siteNode, env, deps, new Set())

/** Format a backward-compatible finding message distinguishing global `Object.prototype` pollution from local clobbering. */
export const formatProtoWriteSuffix = (cls: ProtoWriteClassification): string =>
  cls.impact === "global-proto-pollution"
    ? ` (can directly mutate Object.prototype via unguarded base key ${cls.baseKeyExpr ?? "<dynamic>"}; use Object.create(null) or Map).`
    : " (can hijack [[Prototype]] or shadow own constructor/prototype on a plain object; use Object.create(null) or Map)."

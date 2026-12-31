// Verifies @screenproof-cleanup, @screenproof-no-destructure, @screenproof-pure, and @screenproof-invariant JSDoc contracts across source and .d.ts files.
import { existsSync, readFileSync } from "node:fs"
import { dirname, isAbsolute, join, relative, resolve } from "node:path"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { getCachedAst, lineOf, loadTypeScript, resolveLocalTsImport, unwrapExpr, type SharedAstCache, type TsModule, type TsNode, type TsSourceFile } from "./ast-utils"
import type { VcCache } from "./cache"
import { verifyJsdocInvariant } from "./jsdoc-smt"

type FnLike = import("typescript").FunctionLikeDeclarationBase
type Expr = import("typescript").Expression
type CallExpr = import("typescript").CallExpression
type ContractMap = ReadonlyMap<string, JsdocContractInfo>
interface CollectedEntry {
  readonly info: JsdocContractInfo
  readonly fnNode?: FnLike
}
interface VerifyCtx {
  readonly ts: TsModule
  readonly opts: JsdocContractOptions
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
  readonly coveredRuleIds: Set<string>
  readonly contracts: JsdocContractInfo[]
}
export interface JsdocContractSourceFile {
  readonly path: string
  readonly code: string
  readonly sourceFile?: TsSourceFile
}
export interface JsdocContractOptions {
  readonly rootDir?: string
  readonly astCache?: SharedAstCache
  readonly skipSmt?: boolean
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}
export interface JsdocContractInfo {
  readonly name: string
  readonly sourcePath: string
  readonly cleanup: boolean
  readonly noDestructure: boolean
  readonly pure: boolean
  readonly invariants: readonly string[]
}
export interface JsdocContractReport {
  readonly findings: readonly ReceiptFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly coveredRuleIds: ReadonlySet<string>
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly contracts: readonly JsdocContractInfo[]
}

const TAG_LINE_PREFIX = "(?:^|\\r?\\n)\\s*(?:\\/\\*\\*|\\*)?\\s*"
const CUE_RE = /(?:^|\r?\n)\s*(?:\/\*\*|\*)?\s*@screenproof-(?:cleanup|no-destructure|pure|invariant)\b/
const CLEANUP_TAG_RE = new RegExp(`${TAG_LINE_PREFIX}@screenproof-cleanup\\b`)
const NO_DESTRUCTURE_TAG_RE = new RegExp(`${TAG_LINE_PREFIX}@screenproof-no-destructure\\b`)
const PURE_TAG_RE = new RegExp(`${TAG_LINE_PREFIX}@screenproof-pure\\b`)
const INVARIANT_TAG_RE = new RegExp(`${TAG_LINE_PREFIX}@screenproof-invariant\\s+([^\\r\\n*]+)`, "g")
const CLEANUP_REGISTRARS = new Set(["onUnmounted", "onCleanup", "onDestroy", "ngOnDestroy"])
const EFFECT_HOOKS = new Set(["useEffect", "useLayoutEffect"])
const MUTATED_GLOBAL_ROOTS = new Set(["window", "document", "globalThis"])
const NONDET_CALLS = new Set(["Date.now", "Math.random", "crypto.randomUUID"])
const ASSIGN_OPS = new Set(["=", "+=", "-=", "*=", "/=", "%=", "&&=", "||=", "??=", "&=", "|=", "^=", "<<=", ">>=", ">>>="])

/** Fast predicate checking whether source text mentions any `@screenproof-*` JSDoc tag. */
export const hasJsdocContractCue = (code: string): boolean => CUE_RE.test(code)

const isRecord = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v)
const isInsidePkg = (root: string, abs: string): boolean => {
  const rel = relative(root, abs)
  return rel.length > 0 && !rel.startsWith("..") && !isAbsolute(rel)
}
const extractJsdoc = (ts: TsModule, sf: TsSourceFile, node: TsNode): string =>
  (ts.getLeadingCommentRanges(sf.text, node.pos) ?? [])
    .filter((r) => sf.text.slice(r.pos, r.pos + 3) === "/**")
    .map((b) => sf.text.slice(b.pos, b.end))
    .join("\n")
const parseInvariants = (comment: string): readonly string[] => [...comment.matchAll(INVARIANT_TAG_RE)].map((m) => (m[1] ?? "").trim()).filter((s) => s.length > 0)
const parseTags = (comment: string): Omit<JsdocContractInfo, "name" | "sourcePath"> | undefined =>
  CUE_RE.test(comment)
    ? {
        cleanup: CLEANUP_TAG_RE.test(comment),
        noDestructure: NO_DESTRUCTURE_TAG_RE.test(comment),
        pure: PURE_TAG_RE.test(comment),
        invariants: parseInvariants(comment),
      }
    : undefined
const isExportedOrDeclared = (ts: TsModule, node: TsNode): boolean =>
  ts.canHaveModifiers(node) && (ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword || m.kind === ts.SyntaxKind.DeclareKeyword)
const optFn = (fnNode: FnLike | undefined): { readonly fnNode?: FnLike } => (fnNode !== undefined ? { fnNode } : {})
const isFnExpr = (ts: TsModule, node: TsNode): node is FnLike => ts.isArrowFunction(node) || ts.isFunctionExpression(node)
const extractFnInit = (ts: TsModule, d: import("typescript").VariableDeclaration): FnLike | undefined => {
  const init = d.initializer !== undefined ? unwrapExpr(ts, d.initializer) : undefined
  return init !== undefined && isFnExpr(ts, init) ? init : undefined
}
const varDeclEntry = (
  ts: TsModule,
  sf: TsSourceFile,
  tags: Omit<JsdocContractInfo, "name" | "sourcePath">,
  d: import("typescript").VariableDeclaration
): CollectedEntry | undefined => (ts.isIdentifier(d.name) ? { info: { name: d.name.text, sourcePath: sf.fileName, ...tags }, ...optFn(extractFnInit(ts, d)) } : undefined)
const readVarContract = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").VariableStatement): readonly CollectedEntry[] => {
  const tags = parseTags(extractJsdoc(ts, sf, stmt))
  return tags === undefined ? [] : stmt.declarationList.declarations.map((d) => varDeclEntry(ts, sf, tags, d)).filter((e): e is CollectedEntry => e !== undefined)
}
const readFnContract = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").FunctionDeclaration): readonly CollectedEntry[] => {
  const tags = stmt.name !== undefined ? parseTags(extractJsdoc(ts, sf, stmt)) : undefined
  return tags !== undefined && stmt.name !== undefined ? [{ info: { name: stmt.name.text, sourcePath: sf.fileName, ...tags }, fnNode: stmt }] : []
}
const readStmtContracts = (ts: TsModule, sf: TsSourceFile, stmt: import("typescript").Statement): readonly CollectedEntry[] => {
  if (ts.isFunctionDeclaration(stmt)) return readFnContract(ts, sf, stmt)
  return ts.isVariableStatement(stmt) ? readVarContract(ts, sf, stmt) : []
}
const collectFileContracts = (ts: TsModule, sf: TsSourceFile, includeInternal: boolean): readonly CollectedEntry[] =>
  sf.statements.filter((s) => includeInternal || isExportedOrDeclared(ts, s)).flatMap((s) => readStmtContracts(ts, sf, s))

const splitScoped = (parts: readonly string[]): { readonly pkgName: string; readonly subpath: string } => {
  const rest = parts.slice(2).join("/")
  return { pkgName: `${parts[0]}/${parts[1]}`, subpath: rest.length > 0 ? `./${rest}` : "." }
}
const splitUnscoped = (spec: string, parts: readonly string[]): { readonly pkgName: string; readonly subpath: string } => {
  const rest = parts.slice(1).join("/")
  return { pkgName: parts[0] ?? spec, subpath: rest.length > 0 ? `./${rest}` : "." }
}
const splitPackageSpec = (spec: string): { readonly pkgName: string; readonly subpath: string } => {
  const parts = spec.split("/")
  return spec.startsWith("@") && parts.length >= 2 ? splitScoped(parts) : splitUnscoped(spec, parts)
}
const readPkgJson = (filePath: string): Record<string, unknown> | undefined => {
  try {
    const parsed: unknown = JSON.parse(readFileSync(filePath, "utf8"))
    return isRecord(parsed) ? parsed : undefined
  } catch {
    return undefined
  }
}
const pickObjTypes = (entry: Record<string, unknown>): string | undefined =>
  typeof entry.types === "string" ? entry.types : isRecord(entry.import) && typeof entry.import.types === "string" ? entry.import.types : undefined
const pickTypesFromExport = (entry: unknown): string | undefined =>
  isRecord(entry) ? pickObjTypes(entry) : typeof entry === "string" && entry.endsWith(".d.ts") ? entry : undefined
const pickRootTypes = (pkg: Record<string, unknown>): string => (typeof pkg.types === "string" ? pkg.types : typeof pkg.typings === "string" ? pkg.typings : "index.d.ts")
const pickDtsRel = (pkg: Record<string, unknown>, subpath: string): string | undefined =>
  (isRecord(pkg.exports) ? pickTypesFromExport(pkg.exports[subpath]) : undefined) ?? (subpath === "." ? pickRootTypes(pkg) : undefined)
const checkExistingPkgFile = (pkgDir: string, abs: string): string | undefined => (isInsidePkg(pkgDir, abs) && existsSync(abs) ? abs : undefined)
const existingInside = (pkgDir: string, rel: string | undefined): string | undefined => (rel !== undefined ? checkExistingPkgFile(pkgDir, resolve(pkgDir, rel)) : undefined)
const resolveDtsAt = (dir: string, pkgName: string, subpath: string): string | undefined => {
  const pkgDir = join(dir, "node_modules", pkgName)
  const pkgPath = join(pkgDir, "package.json")
  const pkg = existsSync(pkgPath) ? readPkgJson(pkgPath) : undefined
  return existingInside(pkgDir, pkg !== undefined ? pickDtsRel(pkg, subpath) : undefined)
}
const resolvePackageDts = (rootDir: string, spec: string): string | undefined => {
  const { pkgName, subpath } = splitPackageSpec(spec)
  let dir = resolve(rootDir)
  for (let i = 0; i < 16; i += 1) {
    const hit = resolveDtsAt(dir, pkgName, subpath)
    if (hit !== undefined) return hit
    const parent = dirname(dir)
    if (parent === dir) break
    dir = parent
  }
  return undefined
}
const parseDtsContracts = (ts: TsModule, dtsPath: string, all: JsdocContractInfo[]): ContractMap => {
  const code = readFileSync(dtsPath, "utf8")
  const map = new Map<string, JsdocContractInfo>()
  if (!hasJsdocContractCue(code)) return map
  for (const e of collectFileContracts(ts, ts.createSourceFile(dtsPath, code, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS), false)) {
    map.set(e.info.name, e.info)
    all.push(e.info)
  }
  return map
}
const loadPkgDts = (ctx: VerifyCtx, spec: string, dtsCache: Map<string, ContractMap>): ContractMap => {
  if (dtsCache.has(spec)) return dtsCache.get(spec)!
  const dtsPath = resolvePackageDts(ctx.opts.rootDir!, spec)
  const map = dtsPath !== undefined ? parseDtsContracts(ctx.ts, dtsPath, ctx.contracts) : new Map<string, JsdocContractInfo>()
  dtsCache.set(spec, map)
  return map
}
const loadImportTarget = (
  ctx: VerifyCtx,
  from: string,
  spec: string,
  fileSet: ReadonlySet<string>,
  byPath: ReadonlyMap<string, ContractMap>,
  dtsCache: Map<string, ContractMap>
): ContractMap | undefined => {
  const local = resolveLocalTsImport(from, spec, fileSet)
  if (local !== undefined) return byPath.get(local)
  return ctx.opts.rootDir !== undefined && !spec.startsWith(".") ? loadPkgDts(ctx, spec, dtsCache) : undefined
}
const bindNamedEl = (el: import("typescript").ImportSpecifier, target: ContractMap, out: Map<string, JsdocContractInfo>): void => {
  const info = target.get((el.propertyName ?? el.name).text)
  if (info !== undefined) out.set(el.name.text, info)
}
const bindClause = (ts: TsModule, clause: import("typescript").ImportClause | undefined, target: ContractMap, out: Map<string, JsdocContractInfo>): void => {
  const named = clause?.namedBindings
  if (named !== undefined && ts.isNamedImports(named)) for (const el of named.elements) bindNamedEl(el, target, out)
}
const buildImportMap = (
  ctx: VerifyCtx,
  sf: TsSourceFile,
  fileSet: ReadonlySet<string>,
  byPath: ReadonlyMap<string, ContractMap>,
  dtsCache: Map<string, ContractMap>
): ContractMap => {
  const out = new Map<string, JsdocContractInfo>()
  const imports = sf.statements.filter((s) => ctx.ts.isImportDeclaration(s) && ctx.ts.isStringLiteral(s.moduleSpecifier)) as import("typescript").ImportDeclaration[]
  for (const stmt of imports) {
    const target = loadImportTarget(ctx, sf.fileName, (stmt.moduleSpecifier as import("typescript").StringLiteral).text, fileSet, byPath, dtsCache)
    if (target !== undefined) bindClause(ctx.ts, stmt.importClause, target, out)
  }
  return out
}

const isMemberAccess = (ts: TsModule, e: Expr): e is import("typescript").PropertyAccessExpression | import("typescript").ElementAccessExpression =>
  ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)
const getRootIdent = (ts: TsModule, node: Expr): string | undefined => {
  let cur = unwrapExpr(ts, node)
  while (isMemberAccess(ts, cur)) cur = unwrapExpr(ts, cur.expression)
  return ts.isIdentifier(cur) ? cur.text : undefined
}
const isGlobalRoot = (root: string | undefined, expr: Expr): boolean =>
  root !== undefined && (MUTATED_GLOBAL_ROOTS.has(root) || (root === "process" && /\bprocess\.env\b/.test(expr.getText())))
const isMutatedGlobal = (ts: TsModule, expr: Expr): boolean => {
  const u = unwrapExpr(ts, expr)
  return isMemberAccess(ts, u) && isGlobalRoot(getRootIdent(ts, u), u)
}
const propCallee = (ts: TsModule, u: import("typescript").PropertyAccessExpression): string | undefined => {
  const obj = getCalleeName(ts, u.expression)
  return obj !== undefined ? `${obj}.${u.name.text}` : undefined
}
const getCalleeName = (ts: TsModule, expr: Expr): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  return ts.isPropertyAccessExpression(u) ? propCallee(ts, u) : undefined
}
const isAssignToGlobal = (ts: TsModule, sf: TsSourceFile, node: TsNode): boolean =>
  ts.isBinaryExpression(node) && ASSIGN_OPS.has(node.operatorToken.getText(sf)) && isMutatedGlobal(ts, node.left)
const checkGlobalAssign = (ts: TsModule, sf: TsSourceFile, node: TsNode): string | undefined => {
  if (isAssignToGlobal(ts, sf, node)) return `mutates global "${(node as import("typescript").BinaryExpression).left.getText(sf)}"`
  return ts.isDeleteExpression(node) && isMutatedGlobal(ts, node.expression) ? `deletes global property "${node.expression.getText(sf)}"` : undefined
}
const isUnaryGlobal = (ts: TsModule, node: TsNode): node is import("typescript").PrefixUnaryExpression | import("typescript").PostfixUnaryExpression =>
  (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) && isMutatedGlobal(ts, node.operand)
const checkNondetCall = (ts: TsModule, node: TsNode): string | undefined => {
  const name = ts.isCallExpression(node) ? getCalleeName(ts, node.expression) : undefined
  return name !== undefined && NONDET_CALLS.has(name) ? `calls non-deterministic API "${name}()"` : undefined
}
const checkPureNode = (ts: TsModule, sf: TsSourceFile, node: TsNode): { readonly line: number; readonly reason: string } | undefined => {
  const reason = checkGlobalAssign(ts, sf, node) ?? (isUnaryGlobal(ts, node) ? `mutates global "${node.operand.getText(sf)}"` : checkNondetCall(ts, node))
  return reason !== undefined ? { line: lineOf(sf, node), reason } : undefined
}
const findPurityViolation = (ts: TsModule, sf: TsSourceFile, body: TsNode): { readonly line: number; readonly reason: string } | undefined => {
  let violation: { readonly line: number; readonly reason: string } | undefined
  const visit = (n: TsNode): void => {
    if (violation !== undefined) return
    violation = checkPureNode(ts, sf, n)
    if (violation === undefined) ts.forEachChild(n, visit)
  }
  visit(body)
  return violation
}
const verifyPureFn = (ctx: VerifyCtx, sf: TsSourceFile, info: JsdocContractInfo, fnNode: FnLike): void => {
  if (fnNode.body === undefined) return
  ctx.coveredRuleIds.add("core/jsdoc-purity-violation")
  const violation = findPurityViolation(ctx.ts, sf, fnNode.body)
  if (violation !== undefined) {
    ctx.findings.push({
      severity: "error",
      code: "core/jsdoc-purity-violation",
      location: `${sf.fileName}:${violation.line}`,
      message: `@screenproof-pure function "${info.name}" ${violation.reason}.`,
      remediation: "Remove global mutation and non-deterministic API calls, or drop @screenproof-pure.",
      level: "ast-pattern",
    })
    return
  }
  ctx.proved.push({ subject: `${sf.fileName}:${info.name}`, property: "pure (no global mutation or nondeterminism)", level: "ast-pattern", detail: "@screenproof-pure AST check" })
}

const isUsingDecl = (ts: TsModule, d: import("typescript").VariableDeclaration): boolean => ts.isVariableDeclarationList(d.parent) && (d.parent.flags & ts.NodeFlags.Using) !== 0
const isCleanupRegistrar = (ts: TsModule, call: CallExpr): boolean => {
  const callee = getCalleeName(ts, call.expression)
  return callee !== undefined && (CLEANUP_REGISTRARS.has(callee) || callee.endsWith(".onDestroy"))
}
const isEffectCallParent = (ts: TsModule, cur: TsNode): boolean => {
  const p = cur.parent
  const name = p !== undefined && ts.isCallExpression(p) ? getCalleeName(ts, p.expression) : undefined
  return name !== undefined && EFFECT_HOOKS.has(name)
}
const isEffectCallbackNode = (ts: TsModule, cur: TsNode): boolean => isFnExpr(ts, cur) && isEffectCallParent(ts, cur)
const isInsideEffectCallback = (ts: TsModule, node: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (isEffectCallbackNode(ts, cur)) return true
    cur = cur.parent
  }
  return false
}
const isInFinally = (ts: TsModule, cur: TsNode, target: TsNode): boolean =>
  ts.isTryStatement(cur) && cur.finallyBlock !== undefined && target.pos >= cur.finallyBlock.pos && target.end <= cur.finallyBlock.end
const isInCleanupCall = (ts: TsModule, cur: TsNode): boolean => ts.isCallExpression(cur) && isCleanupRegistrar(ts, cur)
const isCleanupContextNode = (ts: TsModule, cur: TsNode, target: TsNode): boolean =>
  isInFinally(ts, cur, target) || isInCleanupCall(ts, cur) || (ts.isReturnStatement(cur) && isInsideEffectCallback(ts, cur))
const isInsideCleanup = (ts: TsModule, node: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (isCleanupContextNode(ts, cur, node)) return true
    cur = cur.parent
  }
  return false
}
const isIdentCallInCleanup = (ts: TsModule, n: TsNode, id: string): boolean =>
  ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === id && isInsideCleanup(ts, n)
const isPassedToCleanup = (ts: TsModule, n: TsNode, id: string): boolean =>
  ts.isCallExpression(n) && isCleanupRegistrar(ts, n) && n.arguments.some((a) => ts.isIdentifier(a) && a.text === id)
const isIdentExpr = (ts: TsModule, expr: Expr | undefined, id: string): boolean => expr !== undefined && ts.isIdentifier(expr) && expr.text === id
const isEffectReturnOf = (ts: TsModule, n: TsNode, id: string): boolean => ts.isReturnStatement(n) && isIdentExpr(ts, n.expression, id) && isInsideEffectCallback(ts, n)
const isSafeDisposerNode = (ts: TsModule, n: TsNode, id: string): boolean => isIdentCallInCleanup(ts, n, id) || isPassedToCleanup(ts, n, id) || isEffectReturnOf(ts, n, id)
const isDisposerSafe = (ts: TsModule, id: string, scope: TsNode): boolean => {
  let safe = false
  const visit = (n: TsNode): void => {
    if (safe) return
    safe = isSafeDisposerNode(ts, n, id)
    if (!safe) ts.forEachChild(n, visit)
  }
  visit(scope)
  return safe
}
const findEnclosingBlock = (ts: TsModule, node: TsNode): TsNode => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isBlock(cur) || ts.isSourceFile(cur)) return cur
    cur = cur.parent
  }
  return node.getSourceFile()
}
const isSafeVarDisposer = (ts: TsModule, p: import("typescript").VariableDeclaration, call: CallExpr): boolean =>
  isUsingDecl(ts, p) || (ts.isIdentifier(p.name) && isDisposerSafe(ts, p.name.text, findEnclosingBlock(ts, call)))
const isDirectCleanupReturn = (ts: TsModule, p: TsNode): boolean => ts.isReturnStatement(p) && isInsideEffectCallback(ts, p)
const isDirectCleanupArg = (ts: TsModule, p: TsNode): boolean => ts.isCallExpression(p) && isCleanupRegistrar(ts, p)
const isCleanupParentSafe = (ts: TsModule, p: TsNode, call: CallExpr): boolean =>
  isDirectCleanupReturn(ts, p) || isDirectCleanupArg(ts, p) || (ts.isVariableDeclaration(p) && isSafeVarDisposer(ts, p, call))
const checkCleanupCall = (ctx: VerifyCtx, sf: TsSourceFile, call: CallExpr, info: JsdocContractInfo): void => {
  ctx.coveredRuleIds.add("core/jsdoc-cleanup-leak")
  if (call.parent !== undefined && isCleanupParentSafe(ctx.ts, call.parent, call)) return
  ctx.findings.push({
    severity: "error",
    code: "core/jsdoc-cleanup-leak",
    location: `${sf.fileName}:${lineOf(sf, call)}`,
    message: `Call to @screenproof-cleanup function "${info.name}" leaks its disposer; invoke it inside useEffect return, onUnmounted, onCleanup, DestroyRef.onDestroy, finally, or using.`,
    remediation: "Capture the returned disposer and call it in a lifecycle cleanup hook or declare it with `using`.",
    level: "ast-pattern",
  })
}
const isDestructuredVar = (ts: TsModule, node: TsNode | undefined): boolean =>
  node !== undefined && ts.isVariableDeclaration(node) && (ts.isObjectBindingPattern(node.name) || ts.isArrayBindingPattern(node.name))
const checkNoDestructureCall = (ctx: VerifyCtx, sf: TsSourceFile, call: CallExpr, info: JsdocContractInfo): void => {
  ctx.coveredRuleIds.add("core/jsdoc-reactive-destructure")
  if (!isDestructuredVar(ctx.ts, call.parent)) return
  ctx.findings.push({
    severity: "error",
    code: "core/jsdoc-reactive-destructure",
    location: `${sf.fileName}:${lineOf(sf, call)}`,
    message: `Result of @screenproof-no-destructure function "${info.name}" must not be destructured because it breaks reactivity.`,
    remediation: `Store the return value in a variable (e.g. const state = ${info.name}()) and read properties directly.`,
    level: "ast-pattern",
  })
}

const verifyOneInvariant = (ctx: VerifyCtx, sf: TsSourceFile, info: JsdocContractInfo, fnNode: FnLike, invExpr: string): Promise<void> =>
  verifyJsdocInvariant(
    {
      ...ctx,
      skipSmt: ctx.opts.skipSmt === true,
      ...(ctx.opts.cache !== undefined ? { cache: ctx.opts.cache } : {}),
      ...(ctx.opts.signal !== undefined ? { signal: ctx.opts.signal } : {}),
    },
    sf,
    info.name,
    fnNode,
    invExpr
  )
const verifyCall = (ctx: VerifyCtx, sf: TsSourceFile, node: CallExpr, info: JsdocContractInfo): void => {
  if (info.cleanup) checkCleanupCall(ctx, sf, node, info)
  if (info.noDestructure) checkNoDestructureCall(ctx, sf, node, info)
}
const checkCallNode = (ctx: VerifyCtx, sf: TsSourceFile, node: TsNode, bindings: ContractMap): void => {
  if (!ctx.ts.isCallExpression(node) || !ctx.ts.isIdentifier(node.expression)) return
  const info = bindings.get(node.expression.text)
  if (info !== undefined) verifyCall(ctx, sf, node, info)
}
const checkConsumerFile = (ctx: VerifyCtx, sf: TsSourceFile, bindings: ContractMap): void => {
  if (bindings.size === 0) return
  const visit = (node: TsNode): void => {
    checkCallNode(ctx, sf, node, bindings)
    ctx.ts.forEachChild(node, visit)
  }
  visit(sf)
}
const verifyEntryDef = async (ctx: VerifyCtx, sf: TsSourceFile, entry: CollectedEntry): Promise<void> => {
  if (entry.fnNode === undefined) return
  if (entry.info.pure) verifyPureFn(ctx, sf, entry.info, entry.fnNode)
  for (const inv of entry.info.invariants) await verifyOneInvariant(ctx, sf, entry.info, entry.fnNode, inv)
}
const indexSourceContracts = async (ctx: VerifyCtx, item: { readonly path: string; readonly code: string; readonly sf: TsSourceFile }): Promise<Map<string, JsdocContractInfo>> => {
  const localMap = new Map<string, JsdocContractInfo>()
  if (!hasJsdocContractCue(item.code)) return localMap
  for (const entry of collectFileContracts(ctx.ts, item.sf, true)) {
    localMap.set(entry.info.name, entry.info)
    ctx.contracts.push(entry.info)
    await verifyEntryDef(ctx, item.sf, entry)
  }
  return localMap
}
const mergeBindings = (imported: ContractMap, local: ContractMap | undefined): ContractMap => {
  const active = new Map<string, JsdocContractInfo>(imported)
  if (local !== undefined) for (const [k, v] of local) active.set(k, v)
  return active
}
const runVerification = async (ctx: VerifyCtx, files: readonly JsdocContractSourceFile[], opts: JsdocContractOptions): Promise<JsdocContractReport> => {
  const astCache = opts.astCache ?? new Map<string, TsSourceFile>()
  const fileSet = new Set(files.map((f) => f.path))
  const parsed = files.map((f) => ({ path: f.path, code: f.code, sf: f.sourceFile ?? getCachedAst(ctx.ts, astCache, f.path, f.code) }))
  const byPath = new Map<string, Map<string, JsdocContractInfo>>()
  for (const item of parsed) byPath.set(item.path, await indexSourceContracts(ctx, item))
  const dtsCache = new Map<string, ContractMap>()
  for (const item of parsed) checkConsumerFile(ctx, item.sf, mergeBindings(buildImportMap(ctx, item.sf, fileSet, byPath, dtsCache), byPath.get(item.path)))
  return { findings: ctx.findings, proved: ctx.proved, coveredRuleIds: ctx.coveredRuleIds, trustBoundary: ctx.trustBoundary, contracts: ctx.contracts }
}
/** Verify `@screenproof-cleanup`, `@screenproof-no-destructure`, `@screenproof-pure`, and `@screenproof-invariant` JSDoc contracts across project files and imported `.d.ts` files. */
export const verifyJsdocContracts = async (files: readonly JsdocContractSourceFile[], opts: JsdocContractOptions = {}): Promise<JsdocContractReport> => {
  const ts = await loadTypeScript()
  const empty: JsdocContractReport = { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [], contracts: [] }
  return ts === undefined ? empty : runVerification({ ts, opts, findings: [], proved: [], trustBoundary: [], coveredRuleIds: new Set(), contracts: [] }, files, opts)
}

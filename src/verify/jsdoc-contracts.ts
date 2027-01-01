// Verifies @screenproof-cleanup, @screenproof-no-destructure, @screenproof-pure, and @screenproof-invariant JSDoc contracts across source and .d.ts files.
import { mapAsync } from "../lang/ts/async"
import { parseSource } from "../lang/ts/client"
import { existsSync, readFileSync } from "node:fs"
import { dirname, isAbsolute, join, relative, resolve } from "node:path"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { getCachedAst, lineOf, loadTypeScript, resolveLocalTsImport, unwrapExpr, type SharedAstCache, type TsModule, type TsNode, type TsSourceFile } from "./ast-utils"
import type { VcCache } from "./cache"
import { verifyJsdocCleanupBatch, verifyJsdocInvariant, type CleanupObligation } from "./jsdoc-smt"

type FnLike = import("../lang/ts").FunctionLikeDeclarationBase
type Expr = import("../lang/ts").Expression
type CallExpr = import("../lang/ts").CallExpression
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
  readonly cleanupObligations: CleanupObligation[]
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
  readonly timeoutMs?: number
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

const CONTRACT_TAGS = ["screenproof-cleanup", "screenproof-no-destructure", "screenproof-pure", "screenproof-invariant"] as const
type ContractTag = (typeof CONTRACT_TAGS)[number]
const CLEANUP_REGISTRARS = new Set(["onUnmounted", "onCleanup", "onDestroy", "ngOnDestroy"])
const EFFECT_HOOKS = new Set(["useEffect", "useLayoutEffect"])
const MUTATED_GLOBAL_ROOTS = new Set(["window", "document", "globalThis"])
const NONDET_CALLS = new Set(["Date.now", "Math.random", "crypto.randomUUID"])
const ASSIGN_OPS = new Set(["=", "+=", "-=", "*=", "/=", "%=", "&&=", "||=", "??=", "&=", "|=", "^=", "<<=", ">>=", ">>>="])

/** Fast predicate that is false only when the source text cannot hold a contract tag. The parsed tree decides which tags apply. */
export const hasJsdocContractCue = (code: string): boolean => CONTRACT_TAGS.some((tag) => code.includes(`@${tag}`))

const isRecord = (v: unknown): v is Record<string, unknown> => typeof v === "object" && v !== null && !Array.isArray(v)
const isInsidePkg = (root: string, abs: string): boolean => {
  const rel = relative(root, abs)
  return rel.length > 0 && !rel.startsWith("..") && !isAbsolute(rel)
}
/** True when only the comment delimiter is before the tag on its line. A tag name inside a sentence is not a contract. */
const startsLine = (sf: TsSourceFile, tag: import("../lang/ts").JSDocTag): boolean => {
  const line = sf.getLineAndCharacterOfPosition(tag.pos).line
  return ["", "*", "/**"].includes(sf.text.slice(sf.getPositionOfLineAndCharacter(line, 0), tag.pos).trim())
}
const tagName = (tag: import("../lang/ts").JSDocTag): string => tag.tagName.text
const readTags = (ts: TsModule, sf: TsSourceFile, node: TsNode): Omit<JsdocContractInfo, "name" | "sourcePath"> | undefined => {
  const tags = (node.jsDoc ?? []).flatMap((doc) => [...(doc.tags ?? [])]).filter((tag) => CONTRACT_TAGS.includes(tagName(tag) as ContractTag) && startsLine(sf, tag))
  const has = (name: ContractTag): boolean => tags.some((tag) => tagName(tag) === name)
  return tags.length === 0
    ? undefined
    : {
        cleanup: has("screenproof-cleanup"),
        noDestructure: has("screenproof-no-destructure"),
        pure: has("screenproof-pure"),
        invariants: tags.flatMap((tag) => {
          const text = tagName(tag) === "screenproof-invariant" ? ts.getTextOfJSDocComment(tag.comment)?.replaceAll("\n", " ").trim() : undefined
          return text ? [text] : []
        }),
      }
}
const isExportedOrDeclared = (ts: TsModule, node: TsNode): boolean =>
  ts.canHaveModifiers(node) && (ts.getModifiers(node) ?? []).some((m) => m.kind === ts.SyntaxKind.ExportKeyword || m.kind === ts.SyntaxKind.DeclareKeyword)
const optFn = (fnNode: FnLike | undefined): { readonly fnNode?: FnLike } => (fnNode !== undefined ? { fnNode } : {})
const isFnExpr = (ts: TsModule, node: TsNode): node is FnLike => ts.isArrowFunction(node) || ts.isFunctionExpression(node)
const extractFnInit = (ts: TsModule, d: import("../lang/ts").VariableDeclaration): FnLike | undefined => {
  const init = d.initializer !== undefined ? unwrapExpr(ts, d.initializer) : undefined
  return init !== undefined && isFnExpr(ts, init) ? init : undefined
}
const varDeclEntry = (
  ts: TsModule,
  sf: TsSourceFile,
  tags: Omit<JsdocContractInfo, "name" | "sourcePath">,
  d: import("../lang/ts").VariableDeclaration
): CollectedEntry | undefined => (ts.isIdentifier(d.name) ? { info: { name: d.name.text, sourcePath: sf.fileName, ...tags }, ...optFn(extractFnInit(ts, d)) } : undefined)
const readVarContract = (ts: TsModule, sf: TsSourceFile, stmt: import("../lang/ts").VariableStatement): readonly CollectedEntry[] => {
  const tags = readTags(ts, sf, stmt)
  return tags === undefined ? [] : stmt.declarationList.declarations.map((d) => varDeclEntry(ts, sf, tags, d)).filter((e): e is CollectedEntry => e !== undefined)
}
const readFnContract = (ts: TsModule, sf: TsSourceFile, stmt: import("../lang/ts").FunctionDeclaration): readonly CollectedEntry[] => {
  const tags = stmt.name !== undefined ? readTags(ts, sf, stmt) : undefined
  return tags !== undefined && stmt.name !== undefined ? [{ info: { name: stmt.name.text, sourcePath: sf.fileName, ...tags }, fnNode: stmt }] : []
}
const readStmtContracts = (ts: TsModule, sf: TsSourceFile, stmt: import("../lang/ts").Statement): readonly CollectedEntry[] => {
  if (ts.isFunctionDeclaration(stmt)) return readFnContract(ts, sf, stmt)
  return ts.isVariableStatement(stmt) ? readVarContract(ts, sf, stmt) : []
}
const collectFileContracts = (ts: TsModule, sf: TsSourceFile, includeInternal: boolean): readonly CollectedEntry[] =>
  sf.statements.filter((s) => includeInternal || isExportedOrDeclared(ts, s)).flatMap((s) => readStmtContracts(ts, sf, s))

const splitPackageSpec = (spec: string): { readonly pkgName: string; readonly subpath: string } => {
  const parts = spec.split("/")
  if (spec.startsWith("@") && parts.length >= 2) {
    const rest = parts.slice(2).join("/")
    return { pkgName: `${parts[0]}/${parts[1]}`, subpath: rest.length > 0 ? `./${rest}` : "." }
  }
  const rest = parts.slice(1).join("/")
  return { pkgName: parts[0] ?? spec, subpath: rest.length > 0 ? `./${rest}` : "." }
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
const existingInside = (pkgDir: string, rel: string | undefined): string | undefined => {
  if (rel === undefined) return undefined
  const abs = resolve(pkgDir, rel)
  return isInsidePkg(pkgDir, abs) && existsSync(abs) ? abs : undefined
}
const resolvePackageDts = (rootDir: string, spec: string): string | undefined => {
  const { pkgName, subpath } = splitPackageSpec(spec)
  let dir = resolve(rootDir)
  for (let i = 0; i < 16; i += 1) {
    const pkgDir = join(dir, "node_modules", pkgName)
    const pkgPath = join(pkgDir, "package.json")
    const pkg = existsSync(pkgPath) ? readPkgJson(pkgPath) : undefined
    const hit = existingInside(pkgDir, pkg !== undefined ? pickDtsRel(pkg, subpath) : undefined)
    if (hit !== undefined) return hit
    const parent = dirname(dir)
    if (parent === dir) break
    dir = parent
  }
  return undefined
}
const parseDtsContracts = async (ts: TsModule, dtsPath: string, all: JsdocContractInfo[]): Promise<ContractMap> => {
  const code = readFileSync(dtsPath, "utf8")
  const map = new Map<string, JsdocContractInfo>()
  if (!hasJsdocContractCue(code)) return map
  for (const e of collectFileContracts(ts, await parseSource(dtsPath, code), false)) {
    map.set(e.info.name, e.info)
    all.push(e.info)
  }
  return map
}
const loadPkgDts = async (ctx: VerifyCtx, spec: string, dtsCache: Map<string, ContractMap>): Promise<ContractMap> => {
  if (dtsCache.has(spec)) return dtsCache.get(spec)!
  const dtsPath = resolvePackageDts(ctx.opts.rootDir!, spec)
  const map = dtsPath !== undefined ? await parseDtsContracts(ctx.ts, dtsPath, ctx.contracts) : new Map<string, JsdocContractInfo>()
  dtsCache.set(spec, map)
  return map
}
const loadImportTarget = async (
  ctx: VerifyCtx,
  from: string,
  spec: string,
  fileSet: ReadonlySet<string>,
  byPath: ReadonlyMap<string, ContractMap>,
  dtsCache: Map<string, ContractMap>
): Promise<ContractMap | undefined> => {
  const local = resolveLocalTsImport(from, spec, fileSet)
  if (local !== undefined) return byPath.get(local)
  return ctx.opts.rootDir !== undefined && !spec.startsWith(".") ? await loadPkgDts(ctx, spec, dtsCache) : undefined
}
const buildImportMap = async (
  ctx: VerifyCtx,
  sf: TsSourceFile,
  fileSet: ReadonlySet<string>,
  byPath: ReadonlyMap<string, ContractMap>,
  dtsCache: Map<string, ContractMap>
): Promise<ContractMap> => {
  const out = new Map<string, JsdocContractInfo>()
  for (const stmt of sf.statements) {
    if (!ctx.ts.isImportDeclaration(stmt) || !ctx.ts.isStringLiteral(stmt.moduleSpecifier)) continue
    const target = await loadImportTarget(ctx, sf.fileName, stmt.moduleSpecifier.text, fileSet, byPath, dtsCache)
    const named = stmt.importClause?.namedBindings
    if (target !== undefined && named !== undefined && ctx.ts.isNamedImports(named)) {
      for (const el of named.elements) {
        const info = target.get((el.propertyName ?? el.name).text)
        if (info !== undefined) out.set(el.name.text, info)
      }
    }
  }
  return out
}

const isMemberAccess = (ts: TsModule, e: Expr): e is import("../lang/ts").PropertyAccessExpression | import("../lang/ts").ElementAccessExpression =>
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
const getCalleeName = (ts: TsModule, expr: Expr): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (ts.isPropertyAccessExpression(u)) {
    const obj = getCalleeName(ts, u.expression)
    return obj !== undefined ? `${obj}.${u.name.text}` : undefined
  }
  return undefined
}
const checkPureNode = (ts: TsModule, sf: TsSourceFile, node: TsNode): { readonly line: number; readonly reason: string } | undefined => {
  let reason: string | undefined
  if (ts.isBinaryExpression(node) && ASSIGN_OPS.has(node.operatorToken.getText(sf)) && isMutatedGlobal(ts, node.left)) {
    reason = `mutates global "${node.left.getText(sf)}"`
  } else if (ts.isDeleteExpression(node) && isMutatedGlobal(ts, node.expression)) {
    reason = `deletes global property "${node.expression.getText(sf)}"`
  } else if ((ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) && isMutatedGlobal(ts, node.operand)) {
    reason = `mutates global "${node.operand.getText(sf)}"`
  } else if (ts.isCallExpression(node)) {
    const name = getCalleeName(ts, node.expression)
    if (name !== undefined && NONDET_CALLS.has(name)) reason = `calls non-deterministic API "${name}()"`
  }
  return reason !== undefined ? { line: lineOf(sf, node), reason } : undefined
}
const verifyPureFn = (ctx: VerifyCtx, sf: TsSourceFile, info: JsdocContractInfo, fnNode: FnLike): void => {
  if (fnNode.body === undefined) return
  ctx.coveredRuleIds.add("core/jsdoc-purity-violation")
  let violation: { readonly line: number; readonly reason: string } | undefined
  const visit = (n: TsNode): void => {
    if (violation !== undefined) return
    violation = checkPureNode(ctx.ts, sf, n)
    if (violation === undefined) ctx.ts.forEachChild(n, visit)
  }
  visit(fnNode.body)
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
  ctx.proved.push({
    ruleId: "core/jsdoc-purity-violation",
    subject: `${sf.fileName}:${info.name}`,
    property: "pure (no global mutation or nondeterminism)",
    level: "ast-pattern",
    detail: "@screenproof-pure AST check",
  })
}

const isUsingDecl = (ts: TsModule, d: import("../lang/ts").VariableDeclaration): boolean => ts.isVariableDeclarationList(d.parent) && (d.parent.flags & ts.NodeFlags.Using) !== 0
const isCleanupRegistrar = (ts: TsModule, call: CallExpr): boolean => {
  const callee = getCalleeName(ts, call.expression)
  return callee !== undefined && (CLEANUP_REGISTRARS.has(callee) || callee.endsWith(".onDestroy"))
}
const isInsideEffectCallback = (ts: TsModule, node: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    const p = cur.parent
    const name = p !== undefined && ts.isCallExpression(p) ? getCalleeName(ts, p.expression) : undefined
    if (isFnExpr(ts, cur) && name !== undefined && EFFECT_HOOKS.has(name)) return true
    cur = cur.parent
  }
  return false
}
const findEnclosingBlock = (ts: TsModule, node: TsNode): TsNode => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined) {
    if (ts.isBlock(cur) || ts.isSourceFile(cur)) return cur
    cur = cur.parent
  }
  return node.getSourceFile()
}
const collectCleanupCall = (ctx: VerifyCtx, sf: TsSourceFile, call: CallExpr, info: JsdocContractInfo): void => {
  const base = { fileName: sf.fileName, line: lineOf(sf, call), fnName: info.name, registrars: CLEANUP_REGISTRARS, effectHooks: EFFECT_HOOKS }
  const p = call.parent
  if (p !== undefined && (tsIsReturnInEffect(ctx.ts, p) || (ctx.ts.isCallExpression(p) && isCleanupRegistrar(ctx.ts, p)))) {
    ctx.cleanupObligations.push({ ...base, kind: "direct-safe" })
    return
  }
  if (p !== undefined && ctx.ts.isVariableDeclaration(p)) {
    if (isUsingDecl(ctx.ts, p)) {
      ctx.cleanupObligations.push({ ...base, kind: "using-safe", ...(ctx.ts.isIdentifier(p.name) ? { handleName: p.name.text } : {}) })
      return
    }
    if (ctx.ts.isIdentifier(p.name)) {
      ctx.cleanupObligations.push({
        ...base,
        kind: "cfg",
        handleName: p.name.text,
        scope: findEnclosingBlock(ctx.ts, call),
        startAfterNode: p.parent?.parent ?? p,
      })
      return
    }
  }
  ctx.cleanupObligations.push({ ...base, kind: "discarded" })
}
const tsIsReturnInEffect = (ts: TsModule, p: TsNode): boolean => ts.isReturnStatement(p) && isInsideEffectCallback(ts, p)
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

const makeSmtCtx = (ctx: VerifyCtx) => ({
  ts: ctx.ts,
  skipSmt: ctx.opts.skipSmt === true,
  findings: ctx.findings,
  proved: ctx.proved,
  trustBoundary: ctx.trustBoundary,
  coveredRuleIds: ctx.coveredRuleIds,
  ...(ctx.opts.timeoutMs !== undefined ? { timeoutMs: ctx.opts.timeoutMs } : {}),
  ...(ctx.opts.cache !== undefined ? { cache: ctx.opts.cache } : {}),
  ...(ctx.opts.signal !== undefined ? { signal: ctx.opts.signal } : {}),
})
const verifyEntryDef = async (ctx: VerifyCtx, sf: TsSourceFile, entry: CollectedEntry): Promise<void> => {
  if (entry.fnNode === undefined) return
  if (entry.info.pure) verifyPureFn(ctx, sf, entry.info, entry.fnNode)
  for (const inv of entry.info.invariants) await verifyJsdocInvariant(makeSmtCtx(ctx), sf, entry.info.name, entry.fnNode, inv)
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
const checkConsumerFile = (ctx: VerifyCtx, sf: TsSourceFile, bindings: ContractMap): void => {
  if (bindings.size === 0) return
  const visit = (node: TsNode): void => {
    if (ctx.ts.isCallExpression(node) && ctx.ts.isIdentifier(node.expression)) {
      const info = bindings.get(node.expression.text)
      if (info !== undefined) {
        if (info.cleanup) collectCleanupCall(ctx, sf, node, info)
        if (info.noDestructure) checkNoDestructureCall(ctx, sf, node, info)
      }
    }
    ctx.ts.forEachChild(node, visit)
  }
  visit(sf)
}
const mergeBindings = (imported: ContractMap, local: ContractMap | undefined): ContractMap => {
  const active = new Map<string, JsdocContractInfo>(imported)
  if (local !== undefined) for (const [k, v] of local) active.set(k, v)
  return active
}
const runVerification = async (ctx: VerifyCtx, files: readonly JsdocContractSourceFile[], opts: JsdocContractOptions): Promise<JsdocContractReport> => {
  const astCache = opts.astCache ?? new Map<string, TsSourceFile>()
  const fileSet = new Set(files.map((f) => f.path))
  const parsed = await mapAsync(files, async (f) => ({ path: f.path, code: f.code, sf: f.sourceFile ?? (await getCachedAst(ctx.ts, astCache, f.path, f.code)) }))
  const byPath = new Map<string, Map<string, JsdocContractInfo>>()
  for (const item of parsed) byPath.set(item.path, await indexSourceContracts(ctx, item))
  const dtsCache = new Map<string, ContractMap>()
  for (const item of parsed) checkConsumerFile(ctx, item.sf, mergeBindings(await buildImportMap(ctx, item.sf, fileSet, byPath, dtsCache), byPath.get(item.path)))
  await verifyJsdocCleanupBatch(makeSmtCtx(ctx), ctx.cleanupObligations)
  return { findings: ctx.findings, proved: ctx.proved, coveredRuleIds: ctx.coveredRuleIds, trustBoundary: ctx.trustBoundary, contracts: ctx.contracts }
}

/** Verify `@screenproof-cleanup`, `@screenproof-no-destructure`, `@screenproof-pure`, and `@screenproof-invariant` JSDoc contracts across project files and imported `.d.ts` files. */
export const verifyJsdocContracts = async (files: readonly JsdocContractSourceFile[], opts: JsdocContractOptions = {}): Promise<JsdocContractReport> => {
  const ts = await loadTypeScript()
  const empty: JsdocContractReport = { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [], contracts: [] }
  return ts === undefined
    ? empty
    : runVerification({ ts, opts, findings: [], proved: [], trustBoundary: [], coveredRuleIds: new Set(), contracts: [], cleanupObligations: [] }, files, opts)
}

// Shared in-memory TypeScript-checker program with compact synthetic lib for standalone data-flow analysis.
import { everyAsync, someAsync } from "../../lang/ts/async"
import { CompilerAbortedError, createProgram, parseSources, type ImportEdge } from "../../lang/ts"
import { resolveLocalTsImport, unwrapExpr, type SharedAstCache, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { SYNTHETIC_LIB, SYNTHETIC_LIB_PATH } from "./lib-source"

export interface DataflowProgramOptions {
  readonly signal?: AbortSignal
  readonly astCache?: SharedAstCache
}

const throwIfAborted = (signal: AbortSignal | undefined): void => {
  if (signal?.aborted) throw new CompilerAbortedError("Dataflow program creation was cancelled.", { cause: signal.reason })
}

const lookupCachedAst = async (cache: SharedAstCache | undefined, rawPath: string, normPath: string, code: string): Promise<TsSourceFile | undefined> => {
  if (cache === undefined) return undefined
  if (cache instanceof Map) {
    const hit = cache.get(rawPath) ?? (normPath !== rawPath ? cache.get(normPath) : undefined)
    return hit !== undefined && hit.text === code ? hit : undefined
  }
  if (cache.has(rawPath, code)) {
    const hit = await cache.get(rawPath, code)
    if (hit.text === code) return hit
  }
  if (normPath !== rawPath && cache.has(normPath, code)) {
    const hit = await cache.get(normPath, code)
    if (hit.text === code) return hit
  }
  return undefined
}

export interface DataflowFile {
  readonly path: string
  readonly code: string
  readonly imports?: ReadonlyMap<string, string>
}

export interface DataflowProgram {
  readonly ts: TsModule
  readonly program: import("../../lang/ts").CompilerProgram
  readonly checker: import("../../lang/ts").TypeChecker
  readonly getSourceFile: (path: string) => TsSourceFile | undefined
  readonly resolveSourceFile: (from: string, specifier: string) => TsSourceFile | undefined
  readonly symbolOf: (node: TsNode) => Promise<import("../../lang/ts").Symbol | undefined>
  readonly symbolId: (node: TsNode) => Promise<string | undefined>
  /** True for a JavaScript variable that copies a `require` result. The checker reports it as an alias of the export. */
  readonly isRequireBinding: (node: TsNode) => Promise<boolean>
  readonly isPromiseType: (exprOrType: TsExpression | import("../../lang/ts").Type) => Promise<boolean>
  readonly isNumericType: (expr: TsExpression) => Promise<boolean>
  readonly isMutableCollection: (expr: TsExpression) => Promise<boolean>
  readonly resolveCalleeDecl: (call: import("../../lang/ts").CallExpression) => Promise<import("../../lang/ts").FunctionLikeDeclaration | undefined>
  readonly isKnownConstantBool: (expr: TsExpression) => Promise<boolean | undefined>
}

export interface DataflowProgramCache {
  readonly get: (ts: TsModule, files: readonly DataflowFile[], opts?: DataflowProgramOptions) => Promise<DataflowProgram>
  readonly clear: () => void
  readonly size: () => number
}

const normalizePath = (p: string): string => {
  const slash = p.replaceAll("\\", "/")
  return slash.startsWith("/") ? slash : `/${slash.replace(/^\.\//, "")}`
}

const stripLeadingSlash = (p: string): string => p.replace(/^\/+/, "")
const isTypeObject = (v: TsExpression | import("../../lang/ts").Type): v is import("../../lang/ts").Type => !("kind" in v)

const isFnLikeDecl = (ts: TsModule, node: TsNode): node is import("../../lang/ts").FunctionLikeDeclaration =>
  ts.isFunctionDeclaration(node) ||
  ts.isFunctionExpression(node) ||
  ts.isArrowFunction(node) ||
  ts.isMethodDeclaration(node) ||
  ts.isConstructorDeclaration(node) ||
  ts.isGetAccessorDeclaration(node) ||
  ts.isSetAccessorDeclaration(node)

const READONLY_COLLECTION_NAMES = new Set(["ReadonlySet", "ReadonlyMap", "ReadonlyArray"])
const MUTABLE_COLLECTION_NAMES = new Set(["Set", "Map", "WeakSet", "WeakMap", "Array"])
const PROMISE_NAMES = new Set(["Promise", "PromiseLike"])

const hasMutableMember = async (ts: TsModule, checker: import("../../lang/ts").TypeChecker, t: import("../../lang/ts").Type): Promise<boolean> => {
  for (const idx of await checker.getIndexInfosOfType(t)) {
    if (!idx.isReadonly) return true
  }
  const props = await checker.getPropertiesOfType(t)
  if (props.length === 0) return false
  for (const prop of props) {
    const decl = prop.valueDeclaration ?? prop.declarations?.[0]
    if (!decl) continue
    if (ts.isPropertySignature(decl) || ts.isPropertyDeclaration(decl)) {
      if ((ts.getCombinedModifierFlags(decl) & ts.ModifierFlags.Readonly) === 0) return true
    } else if (ts.isPropertyAssignment(decl) || ts.isShorthandPropertyAssignment(decl)) {
      return true
    }
  }
  return false
}

const isPromiseTypeInner = async (
  ts: TsModule,
  checker: import("../../lang/ts").TypeChecker,
  t: import("../../lang/ts").Type,
  seen: Set<import("../../lang/ts").Type>
): Promise<boolean> => {
  if (seen.has(t)) return false
  seen.add(t)
  if (t.isUnionOrIntersection()) return await someAsync(t.types, async (m) => await isPromiseTypeInner(ts, checker, m, seen))
  const sym = t.getSymbol() ?? t.aliasSymbol
  if (sym && PROMISE_NAMES.has(sym.getName())) return true
  if ((t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.Never | ts.TypeFlags.Void | ts.TypeFlags.Null | ts.TypeFlags.Undefined)) !== 0) return false
  const thenProp = await t.getProperty("then")
  if (thenProp) {
    const thenDecl = thenProp.valueDeclaration ?? thenProp.declarations?.[0]
    const thenType = thenDecl ? await checker.getTypeOfSymbolAtLocation(thenProp, thenDecl) : await checker.getTypeOfSymbol(thenProp)
    if ((await thenType.getCallSignatures()).length > 0) return true
  }
  return false
}

const isNumericTypeInner = async (ts: TsModule, t: import("../../lang/ts").Type, seen: Set<import("../../lang/ts").Type>): Promise<boolean> => {
  if (seen.has(t)) return false
  seen.add(t)
  if ((t.flags & (ts.TypeFlags.Number | ts.TypeFlags.NumberLiteral | ts.TypeFlags.BigInt | ts.TypeFlags.BigIntLiteral | ts.TypeFlags.Never)) !== 0) return true
  if (t.isUnion()) {
    const nonNever = t.types.filter((m) => (m.flags & ts.TypeFlags.Never) === 0)
    return nonNever.length > 0 && (await everyAsync(nonNever, async (m) => await isNumericTypeInner(ts, m, seen)))
  }
  if (t.isTypeParameter()) {
    const constraint = await t.getConstraint()
    return constraint ? await isNumericTypeInner(ts, constraint, seen) : false
  }
  return false
}

const isMutableCollectionInner = async (
  ts: TsModule,
  checker: import("../../lang/ts").TypeChecker,
  t: import("../../lang/ts").Type,
  seen: Set<import("../../lang/ts").Type>
): Promise<boolean> => {
  if (seen.has(t)) return false
  seen.add(t)
  if (t.isUnionOrIntersection()) return await someAsync(t.types, async (m) => await isMutableCollectionInner(ts, checker, m, seen))
  const nonObj =
    ts.TypeFlags.StringLike |
    ts.TypeFlags.NumberLike |
    ts.TypeFlags.BooleanLike |
    ts.TypeFlags.ESSymbolLike |
    ts.TypeFlags.BigIntLike |
    ts.TypeFlags.Null |
    ts.TypeFlags.Undefined |
    ts.TypeFlags.Void |
    ts.TypeFlags.Never |
    ts.TypeFlags.Any |
    ts.TypeFlags.Unknown
  if ((t.flags & nonObj) !== 0) return false
  const symName = (t.getSymbol() ?? t.aliasSymbol)?.getName()
  if (symName && READONLY_COLLECTION_NAMES.has(symName)) return false
  if (symName && MUTABLE_COLLECTION_NAMES.has(symName)) return true
  if (await checker.isTupleType(t)) return t.tuple?.readonly !== true
  if (await checker.isArrayType(t)) return true
  if ((await t.getCallSignatures()).length > 0 && (await checker.getPropertiesOfType(t)).length === 0) return false
  if (symName && PROMISE_NAMES.has(symName)) return false
  return await hasMutableMember(ts, checker, t)
}

/** Build an in-memory TypeScript Program backed by the compact synthetic ambient lib. */
export const createDataflowProgram = async (ts: TsModule, files: readonly DataflowFile[], opts?: DataflowProgramOptions): Promise<DataflowProgram> => {
  throwIfAborted(opts?.signal)
  const fileMap = new Map<string, string>([[SYNTHETIC_LIB_PATH, SYNTHETIC_LIB]])
  const rawPaths = new Map<string, string>()
  const imports = new Map<string, ReadonlyMap<string, string>>()
  const relSet = new Set<string>()
  const rootNames: string[] = [SYNTHETIC_LIB_PATH]
  for (const f of files) {
    const norm = normalizePath(f.path)
    fileMap.set(norm, f.code)
    rawPaths.set(norm, f.path)
    if (f.imports !== undefined) imports.set(norm, f.imports)
    relSet.add(stripLeadingSlash(norm))
    rootNames.push(norm)
  }

  const sourcePath = (from: string, spec: string) => {
    const norm = normalizePath(from)
    const edges = imports.get(norm)
    return edges === undefined ? resolveLocalTsImport(stripLeadingSlash(norm), spec, relSet) : edges.get(spec)
  }
  const options: import("../../lang/ts").CompilerOptions = {
    target: ts.ScriptTarget.ES2022,
    module: ts.ModuleKind.ESNext,
    moduleResolution: ts.ModuleResolutionKind.Bundler,
    jsx: ts.JsxEmit.Preserve,
    strictNullChecks: true,
    noLib: true,
    skipLibCheck: true,
    allowJs: true,
    noEmit: true,
  }

  const sources = [...fileMap].map(([path, code]) => ({ path, code }))
  const edges: ImportEdge[] = []
  const collectEdges = (path: string, file: TsSourceFile): void => {
    for (const specifier of new Set(file.imports.filter(ts.isStringLiteralLike).map((node) => node.text))) {
      const hit = sourcePath(path, specifier)
      if (hit) edges.push({ importer: path, specifier, target: normalizePath(hit) })
    }
  }
  const uncached: { path: string; code: string }[] = []
  for (const [path, code] of fileMap) {
    if (path === SYNTHETIC_LIB_PATH) continue
    throwIfAborted(opts?.signal)
    const cached = await lookupCachedAst(opts?.astCache, rawPaths.get(path) ?? path, path, code)
    if (cached !== undefined) collectEdges(path, cached)
    else uncached.push({ path, code })
  }
  throwIfAborted(opts?.signal)
  if (uncached.length > 0) {
    const parsed = await parseSources(uncached, {
      ...(opts?.signal === undefined ? {} : { signal: opts.signal }),
      skipDiagnostics: true,
    })
    throwIfAborted(opts?.signal)
    for (const [path, file] of parsed) collectEdges(path, file)
  }
  throwIfAborted(opts?.signal)
  const program = await createProgram(sources, options, edges, opts?.signal)
  if (opts?.signal?.aborted) {
    await program.dispose().catch(() => undefined)
    throwIfAborted(opts.signal)
  }
  const { checker } = program
  const symIds = new WeakMap<import("../../lang/ts").Symbol, string>()
  let nextSyntheticId = 1

  const getSourceFile = (filePath: string): TsSourceFile | undefined => program.getSourceFile(normalizePath(filePath))

  const symbolOf = async (node: TsNode): Promise<import("../../lang/ts").Symbol | undefined> => {
    let sym = await checker.getSymbolAtLocation(node)
    if (!sym) return undefined
    let depth = 0
    while ((sym.flags & ts.SymbolFlags.Alias) !== 0 && depth < 16) {
      const aliased = await checker.getAliasedSymbol(sym)
      if (!aliased || aliased === sym || aliased.flags === ts.SymbolFlags.None || aliased.name === "unknown") break
      sym = aliased
      depth++
    }
    return sym
  }

  // `const { x } = require(...)` copies a value. It is not a live binding, so it needs its own identity.
  const requireBinding = async (node: TsNode): Promise<import("../../lang/ts").Symbol | undefined> => {
    const sym = await checker.getSymbolAtLocation(node)
    const decl = sym && (sym.flags & ts.SymbolFlags.Alias) !== 0 ? sym.declarations?.[0] : undefined
    return decl && (ts.isVariableDeclaration(decl) || ts.isBindingElement(decl)) ? sym : undefined
  }
  const isRequireBinding = async (node: TsNode): Promise<boolean> => (await requireBinding(node)) !== undefined

  const symbolId = async (node: TsNode): Promise<string | undefined> => {
    const sym = (await requireBinding(node)) ?? (await symbolOf(node))
    if (!sym) return undefined
    const cached = symIds.get(sym)
    if (cached) return cached
    const decl = sym.valueDeclaration ?? sym.declarations?.[0]
    const id = decl ? `${decl.getSourceFile().fileName}:${decl.pos}:${decl.end}:${sym.getName()}` : `__sym_${nextSyntheticId++}:${sym.getName()}`
    symIds.set(sym, id)
    return id
  }

  const isPromiseType = async (exprOrType: TsExpression | import("../../lang/ts").Type): Promise<boolean> => {
    const t = isTypeObject(exprOrType) ? exprOrType : await checker.getTypeAtLocation(exprOrType)
    return await isPromiseTypeInner(ts, checker, t, new Set())
  }

  const isNumericType = async (expr: TsExpression): Promise<boolean> => await isNumericTypeInner(ts, await checker.getTypeAtLocation(expr), new Set())

  const isMutableCollection = async (expr: TsExpression): Promise<boolean> => await isMutableCollectionInner(ts, checker, await checker.getTypeAtLocation(expr), new Set())

  const resolveDeclFromSym = (sym: import("../../lang/ts").Symbol | undefined): import("../../lang/ts").FunctionLikeDeclaration | undefined => {
    if (!sym) return undefined
    const decls = sym.declarations ?? (sym.valueDeclaration ? [sym.valueDeclaration] : [])
    let fallback: import("../../lang/ts").FunctionLikeDeclaration | undefined
    for (const d of decls) {
      if (isFnLikeDecl(ts, d)) {
        if (d.body) return d
        if (!fallback) fallback = d
      } else if ((ts.isVariableDeclaration(d) || ts.isPropertyAssignment(d) || ts.isPropertyDeclaration(d)) && d.initializer) {
        const init = unwrapExpr(ts, d.initializer)
        if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) return init
      }
    }
    return fallback
  }

  const resolveCalleeDecl = async (call: import("../../lang/ts").CallExpression): Promise<import("../../lang/ts").FunctionLikeDeclaration | undefined> => {
    const sigDecl = (await checker.getResolvedSignature(call))?.declaration
    if (sigDecl && isFnLikeDecl(ts, sigDecl)) {
      if (sigDecl.body) return sigDecl
      return resolveDeclFromSym(sigDecl.name ? await symbolOf(sigDecl.name) : await symbolOf(call.expression)) ?? sigDecl
    }
    return resolveDeclFromSym(await symbolOf(call.expression))
  }

  const evalConstBool = async (expr: TsExpression, visiting: Set<string>): Promise<boolean | undefined> => {
    const u = unwrapExpr(ts, expr)
    if (u.kind === ts.SyntaxKind.TrueKeyword) return true
    if (u.kind === ts.SyntaxKind.FalseKeyword) return false
    if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
      const inner = await evalConstBool(u.operand, visiting)
      return inner === undefined ? undefined : !inner
    }
    if (ts.isBinaryExpression(u)) {
      if (u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
        const l = await evalConstBool(u.left, visiting)
        if (l === false) return false
        const r = await evalConstBool(u.right, visiting)
        if (r === false) return false
        return l === true && r === true ? true : undefined
      }
      if (u.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
        const l = await evalConstBool(u.left, visiting)
        if (l === true) return true
        const r = await evalConstBool(u.right, visiting)
        if (r === true) return true
        return l === false && r === false ? false : undefined
      }
    }
    if (ts.isIdentifier(u)) {
      const id = await symbolId(u)
      if (!id || visiting.has(id)) return undefined
      const decl = (await symbolOf(u))?.valueDeclaration ?? (await symbolOf(u))?.declarations?.[0]
      if (decl && ts.isVariableDeclaration(decl) && decl.initializer && ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const) !== 0) {
        visiting.add(id)
        const res = await evalConstBool(decl.initializer, visiting)
        visiting.delete(id)
        return res
      }
    }
    return undefined
  }

  const isKnownConstantBool = async (expr: TsExpression): Promise<boolean | undefined> => await evalConstBool(expr, new Set())

  const resolveSourceFile = (from: string, spec: string) => {
    const path = sourcePath(from, spec)
    return path ? getSourceFile(path) : undefined
  }
  return {
    ts,
    program,
    checker,
    getSourceFile,
    resolveSourceFile,
    symbolOf,
    symbolId,
    isRequireBinding,
    isPromiseType,
    isNumericType,
    isMutableCollection,
    resolveCalleeDecl,
    isKnownConstantBool,
  }
}

const filesKey = (files: readonly DataflowFile[]): string =>
  files.map((f) => `${f.path.length}:${f.path}:${f.code.length}:${f.code}:${JSON.stringify(f.imports === undefined ? null : [...f.imports])}`).join("\0")

/** Create an LRU cache of DataflowProgram instances keyed by file list contents. */
export const createDataflowProgramCache = (maxEntries = 16): DataflowProgramCache => {
  const entries = new Map<string, Promise<DataflowProgram>>()
  return {
    get: async (ts, files, opts) => {
      throwIfAborted(opts?.signal)
      const key = filesKey(files)
      const hit = entries.get(key)
      if (hit) {
        entries.delete(key)
        entries.set(key, hit)
        return hit
      }
      const prog = createDataflowProgram(ts, files, opts)
      entries.set(key, prog)
      prog.catch(() => {
        if (entries.get(key) === prog) entries.delete(key)
      })
      if (entries.size > maxEntries) {
        const oldest = entries.keys().next().value
        if (oldest !== undefined) entries.delete(oldest)
      }
      return prog
    },
    clear: () => {
      entries.clear()
    },
    size: () => entries.size,
  }
}

const weakBatchCache = new WeakMap<readonly DataflowFile[], Promise<DataflowProgram>>()

/** Reuse a DataflowProgram for an identical immutable batch array reference. */
export const getOrCreateDataflowProgram = async (ts: TsModule, files: readonly DataflowFile[], opts?: DataflowProgramOptions): Promise<DataflowProgram> => {
  throwIfAborted(opts?.signal)
  const hit = weakBatchCache.get(files)
  if (hit) return hit
  const prog = createDataflowProgram(ts, files, opts)
  weakBatchCache.set(files, prog)
  prog.catch(() => {
    if (weakBatchCache.get(files) === prog) weakBatchCache.delete(files)
  })
  return prog
}

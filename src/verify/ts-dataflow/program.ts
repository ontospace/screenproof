// Shared in-memory TypeScript-checker program with compact synthetic lib for standalone data-flow analysis.
import { getScriptKind, resolveLocalTsImport, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { SYNTHETIC_LIB, SYNTHETIC_LIB_PATH } from "./lib-source"

export interface DataflowFile {
  readonly path: string
  readonly code: string
  readonly imports?: ReadonlyMap<string, string>
}

export interface DataflowProgram {
  readonly ts: TsModule
  readonly program: import("typescript").Program
  readonly checker: import("typescript").TypeChecker
  readonly getSourceFile: (path: string) => TsSourceFile | undefined
  readonly resolveSourceFile: (from: string, specifier: string) => TsSourceFile | undefined
  readonly symbolOf: (node: TsNode) => import("typescript").Symbol | undefined
  readonly symbolId: (node: TsNode) => string | undefined
  readonly isPromiseType: (exprOrType: TsExpression | import("typescript").Type) => boolean
  readonly isNumericType: (expr: TsExpression) => boolean
  readonly isMutableCollection: (expr: TsExpression) => boolean
  readonly resolveCalleeDecl: (call: import("typescript").CallExpression) => import("typescript").FunctionLikeDeclaration | undefined
  readonly isKnownConstantBool: (expr: TsExpression) => boolean | undefined
}

export interface DataflowProgramCache {
  readonly get: (ts: TsModule, files: readonly DataflowFile[]) => DataflowProgram
  readonly clear: () => void
  readonly size: () => number
}

const normalizePath = (p: string): string => {
  const slash = p.replaceAll("\\", "/")
  return slash.startsWith("/") ? slash : `/${slash.replace(/^\.\//, "")}`
}

const stripLeadingSlash = (p: string): string => p.replace(/^\/+/, "")
const isTypeObject = (v: TsExpression | import("typescript").Type): v is import("typescript").Type => !("kind" in v)

const isFnLikeDecl = (ts: TsModule, node: TsNode): node is import("typescript").FunctionLikeDeclaration =>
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

const hasMutableMember = (ts: TsModule, checker: import("typescript").TypeChecker, t: import("typescript").Type): boolean => {
  for (const idx of checker.getIndexInfosOfType(t)) {
    if (!idx.isReadonly) return true
  }
  const props = checker.getPropertiesOfType(t)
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

const isPromiseTypeInner = (ts: TsModule, checker: import("typescript").TypeChecker, t: import("typescript").Type, seen: Set<import("typescript").Type>): boolean => {
  if (seen.has(t)) return false
  seen.add(t)
  if (t.isUnionOrIntersection()) return t.types.some((m) => isPromiseTypeInner(ts, checker, m, seen))
  const sym = t.getSymbol() ?? t.aliasSymbol
  if (sym && PROMISE_NAMES.has(sym.getName())) return true
  if ((t.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown | ts.TypeFlags.Never | ts.TypeFlags.Void | ts.TypeFlags.Null | ts.TypeFlags.Undefined)) !== 0) return false
  const thenProp = t.getProperty("then")
  if (thenProp) {
    const thenDecl = thenProp.valueDeclaration ?? thenProp.declarations?.[0]
    const thenType = thenDecl ? checker.getTypeOfSymbolAtLocation(thenProp, thenDecl) : checker.getTypeOfSymbol(thenProp)
    if (thenType.getCallSignatures().length > 0) return true
  }
  return false
}

const isNumericTypeInner = (ts: TsModule, t: import("typescript").Type, seen: Set<import("typescript").Type>): boolean => {
  if (seen.has(t)) return false
  seen.add(t)
  if ((t.flags & (ts.TypeFlags.Number | ts.TypeFlags.NumberLiteral | ts.TypeFlags.BigInt | ts.TypeFlags.BigIntLiteral | ts.TypeFlags.Never)) !== 0) return true
  if (t.isUnion()) {
    const nonNever = t.types.filter((m) => (m.flags & ts.TypeFlags.Never) === 0)
    return nonNever.length > 0 && nonNever.every((m) => isNumericTypeInner(ts, m, seen))
  }
  if (t.isTypeParameter()) {
    const constraint = t.getConstraint()
    return constraint ? isNumericTypeInner(ts, constraint, seen) : false
  }
  return false
}

const isMutableCollectionInner = (ts: TsModule, checker: import("typescript").TypeChecker, t: import("typescript").Type, seen: Set<import("typescript").Type>): boolean => {
  if (seen.has(t)) return false
  seen.add(t)
  if (t.isUnionOrIntersection()) return t.types.some((m) => isMutableCollectionInner(ts, checker, m, seen))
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
  if (checker.isTupleType(t)) return !(t as import("typescript").TupleTypeReference).target.readonly
  if (checker.isArrayType(t)) return true
  if (t.getCallSignatures().length > 0 && checker.getPropertiesOfType(t).length === 0) return false
  if (symName && PROMISE_NAMES.has(symName)) return false
  return hasMutableMember(ts, checker, t)
}

/** Build an in-memory TypeScript Program backed by the compact synthetic ambient lib. */
export const createDataflowProgram = (ts: TsModule, files: readonly DataflowFile[]): DataflowProgram => {
  const fileMap = new Map<string, string>([[SYNTHETIC_LIB_PATH, SYNTHETIC_LIB]])
  const imports = new Map<string, ReadonlyMap<string, string>>()
  const relSet = new Set<string>()
  const rootNames: string[] = [SYNTHETIC_LIB_PATH]
  for (const f of files) {
    const norm = normalizePath(f.path)
    fileMap.set(norm, f.code)
    if (f.imports !== undefined) imports.set(norm, f.imports)
    relSet.add(stripLeadingSlash(norm))
    rootNames.push(norm)
  }

  const sourcePath = (from: string, spec: string) => {
    const norm = normalizePath(from)
    const edges = imports.get(norm)
    return edges === undefined ? resolveLocalTsImport(stripLeadingSlash(norm), spec, relSet) : edges.get(spec)
  }
  const sfCache = new Map<string, TsSourceFile>()
  const options: import("typescript").CompilerOptions = {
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

  const host: import("typescript").CompilerHost = {
    getSourceFile: (fileName) => {
      const norm = normalizePath(fileName)
      const cached = sfCache.get(norm)
      if (cached) return cached
      const code = fileMap.get(norm)
      if (code === undefined) return undefined
      const sf = ts.createSourceFile(norm, code, ts.ScriptTarget.ES2022, true, getScriptKind(ts, norm))
      sfCache.set(norm, sf)
      return sf
    },
    getDefaultLibFileName: () => SYNTHETIC_LIB_PATH,
    writeFile: () => undefined,
    getCurrentDirectory: () => "/",
    getDirectories: () => [],
    fileExists: (fileName) => fileMap.has(normalizePath(fileName)),
    readFile: (fileName) => fileMap.get(normalizePath(fileName)),
    getCanonicalFileName: (fileName) => normalizePath(fileName),
    useCaseSensitiveFileNames: () => true,
    getNewLine: () => "\n",
    resolveModuleNames: (moduleNames, containingFile) => {
      return moduleNames.map((specifier) => {
        const hit = sourcePath(containingFile, specifier)
        if (!hit) return undefined
        const resolvedFileName = normalizePath(hit)
        const ext = resolvedFileName.endsWith(".tsx")
          ? ts.Extension.Tsx
          : resolvedFileName.endsWith(".mts")
            ? ts.Extension.Mts
            : resolvedFileName.endsWith(".cts")
              ? ts.Extension.Cts
              : ts.Extension.Ts
        return { resolvedFileName, isExternalLibraryImport: false, extension: ext }
      })
    },
  }

  const program = ts.createProgram({ rootNames, options, host })
  const checker = program.getTypeChecker()
  const symIds = new WeakMap<import("typescript").Symbol, string>()
  let nextSyntheticId = 1

  const getSourceFile = (filePath: string): TsSourceFile | undefined => program.getSourceFile(normalizePath(filePath))

  const symbolOf = (node: TsNode): import("typescript").Symbol | undefined => {
    let sym = checker.getSymbolAtLocation(node)
    if (!sym) return undefined
    let depth = 0
    while ((sym.flags & ts.SymbolFlags.Alias) !== 0 && depth < 16) {
      const aliased = checker.getAliasedSymbol(sym)
      if (!aliased || aliased === sym || aliased.flags === ts.SymbolFlags.None || aliased.name === "unknown") break
      sym = aliased
      depth++
    }
    return sym
  }

  const symbolId = (node: TsNode): string | undefined => {
    const sym = symbolOf(node)
    if (!sym) return undefined
    const cached = symIds.get(sym)
    if (cached) return cached
    const decl = sym.valueDeclaration ?? sym.declarations?.[0]
    const id = decl ? `${decl.getSourceFile().fileName}:${decl.pos}:${decl.end}:${sym.getName()}` : `__sym_${nextSyntheticId++}:${sym.getName()}`
    symIds.set(sym, id)
    return id
  }

  const isPromiseType = (exprOrType: TsExpression | import("typescript").Type): boolean => {
    const t = isTypeObject(exprOrType) ? exprOrType : checker.getTypeAtLocation(exprOrType)
    return isPromiseTypeInner(ts, checker, t, new Set())
  }

  const isNumericType = (expr: TsExpression): boolean => isNumericTypeInner(ts, checker.getTypeAtLocation(expr), new Set())

  const isMutableCollection = (expr: TsExpression): boolean => isMutableCollectionInner(ts, checker, checker.getTypeAtLocation(expr), new Set())

  const resolveDeclFromSym = (sym: import("typescript").Symbol | undefined): import("typescript").FunctionLikeDeclaration | undefined => {
    if (!sym) return undefined
    const decls = sym.declarations ?? (sym.valueDeclaration ? [sym.valueDeclaration] : [])
    let fallback: import("typescript").FunctionLikeDeclaration | undefined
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

  const resolveCalleeDecl = (call: import("typescript").CallExpression): import("typescript").FunctionLikeDeclaration | undefined => {
    const sigDecl = checker.getResolvedSignature(call)?.declaration
    if (sigDecl && isFnLikeDecl(ts, sigDecl)) {
      if (sigDecl.body) return sigDecl
      return resolveDeclFromSym(sigDecl.name ? symbolOf(sigDecl.name) : symbolOf(call.expression)) ?? sigDecl
    }
    return resolveDeclFromSym(symbolOf(call.expression))
  }

  const evalConstBool = (expr: TsExpression, visiting: Set<string>): boolean | undefined => {
    const u = unwrapExpr(ts, expr)
    if (u.kind === ts.SyntaxKind.TrueKeyword) return true
    if (u.kind === ts.SyntaxKind.FalseKeyword) return false
    if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken) {
      const inner = evalConstBool(u.operand, visiting)
      return inner === undefined ? undefined : !inner
    }
    if (ts.isBinaryExpression(u)) {
      if (u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
        const l = evalConstBool(u.left, visiting)
        if (l === false) return false
        const r = evalConstBool(u.right, visiting)
        if (r === false) return false
        return l === true && r === true ? true : undefined
      }
      if (u.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
        const l = evalConstBool(u.left, visiting)
        if (l === true) return true
        const r = evalConstBool(u.right, visiting)
        if (r === true) return true
        return l === false && r === false ? false : undefined
      }
    }
    if (ts.isIdentifier(u)) {
      const id = symbolId(u)
      if (!id || visiting.has(id)) return undefined
      const decl = symbolOf(u)?.valueDeclaration ?? symbolOf(u)?.declarations?.[0]
      if (decl && ts.isVariableDeclaration(decl) && decl.initializer && ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const) !== 0) {
        visiting.add(id)
        const res = evalConstBool(decl.initializer, visiting)
        visiting.delete(id)
        return res
      }
    }
    return undefined
  }

  const isKnownConstantBool = (expr: TsExpression): boolean | undefined => evalConstBool(expr, new Set())

  const resolveSourceFile = (from: string, spec: string) => {
    const path = sourcePath(from, spec)
    return path ? getSourceFile(path) : undefined
  }
  return { ts, program, checker, getSourceFile, resolveSourceFile, symbolOf, symbolId, isPromiseType, isNumericType, isMutableCollection, resolveCalleeDecl, isKnownConstantBool }
}

const filesKey = (files: readonly DataflowFile[]): string =>
  files.map((f) => `${f.path.length}:${f.path}:${f.code.length}:${f.code}:${JSON.stringify(f.imports === undefined ? null : [...f.imports])}`).join("\0")

/** Create an LRU cache of DataflowProgram instances keyed by file list contents. */
export const createDataflowProgramCache = (maxEntries = 16): DataflowProgramCache => {
  const entries = new Map<string, DataflowProgram>()
  return {
    get: (ts, files) => {
      const key = filesKey(files)
      const hit = entries.get(key)
      if (hit) {
        entries.delete(key)
        entries.set(key, hit)
        return hit
      }
      const prog = createDataflowProgram(ts, files)
      entries.set(key, prog)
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

const weakBatchCache = new WeakMap<readonly DataflowFile[], DataflowProgram>()

/** Reuse a DataflowProgram for an identical immutable batch array reference. */
export const getOrCreateDataflowProgram = (ts: TsModule, files: readonly DataflowFile[]): DataflowProgram => {
  const hit = weakBatchCache.get(files)
  if (hit) return hit
  const prog = createDataflowProgram(ts, files)
  weakBatchCache.set(files, prog)
  return prog
}

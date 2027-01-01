// Fast Rust-backed TypeScript 7 type oracle using `tsrs/async` (works on both Bun and Node).
import { existsSync, readFileSync, statSync } from "node:fs"
import { createRequire } from "node:module"
import { dirname, join, resolve } from "node:path"
import { pathToFileURL } from "node:url"

/** Lightweight cached interface over `tsrs/async`'s Rust TypeScript 7 type checker. */
export interface TsrsTypeOracle {
  readonly tsconfigPath: string
  readonly getTypeStringAt: (filePath: string, pos: number) => Promise<string | undefined>
  readonly isNullableAt: (filePath: string, pos: number) => Promise<boolean | undefined>
  readonly isArrayOrStringAt: (filePath: string, pos: number) => Promise<boolean | undefined>
  readonly close: () => Promise<void>
}

interface TsrsNodeLike {
  readonly pos: number
  readonly end: number
  readonly kind?: number
  readonly name?: TsrsNodeLike
  readonly declarations?: readonly TsrsNodeLike[]
  readonly declarationList?: { readonly declarations?: readonly TsrsNodeLike[] }
  readonly forEachChild?: (cb: (child: TsrsNodeLike) => void) => void
  readonly [key: string]: unknown
}

interface TsrsSourceFileLike extends TsrsNodeLike {
  readonly statements?: readonly TsrsNodeLike[]
}

interface TsrsTypeLike {
  readonly flags?: number
  readonly isUnionType?: () => boolean
  readonly types?: readonly TsrsTypeLike[]
}

interface TsrsCheckerLike {
  readonly getTypeAtLocation: (node: TsrsNodeLike) => Promise<TsrsTypeLike>
  readonly typeToString: (type: unknown) => Promise<string>
  readonly isArrayType?: (type: TsrsTypeLike) => Promise<boolean>
  readonly isTupleType?: (type: TsrsTypeLike) => Promise<boolean>
}

interface TsrsProjectLike {
  readonly configFileName?: string
  readonly program: {
    readonly getSourceFile: (fileName: string) => Promise<TsrsSourceFileLike | undefined>
  }
  readonly checker: TsrsCheckerLike
}

interface TsrsSnapshotLike {
  readonly getProjects: () => readonly TsrsProjectLike[]
}

interface TsrsApiLike {
  readonly createSnapshot: (params: { readonly openProjects: readonly string[] }) => Promise<TsrsSnapshotLike>
  readonly close: () => Promise<void>
}

interface TsrsAsyncModuleLike {
  readonly API: new (options: { readonly cwd: string }) => TsrsApiLike
}

interface ParsedTsconfig {
  readonly references?: readonly { readonly path?: unknown }[]
  readonly files?: readonly unknown[]
}

const stripJsonCommentsAndTrailingCommas = (raw: string): string => {
  let out = ""
  let inStr = false
  let esc = false
  for (let i = 0; i < raw.length; i += 1) {
    const ch = raw[i]!
    const next = raw[i + 1]
    if (inStr) {
      out += ch
      if (esc) esc = false
      else if (ch === "\\") esc = true
      else if (ch === '"') inStr = false
      continue
    }
    if (ch === '"') {
      inStr = true
      out += ch
      continue
    }
    if (ch === "/" && next === "/") {
      while (i < raw.length && raw[i] !== "\n") i += 1
      out += "\n"
      continue
    }
    if (ch === "/" && next === "*") {
      i += 2
      while (i < raw.length && !(raw[i] === "*" && raw[i + 1] === "/")) i += 1
      i += 1
      continue
    }
    out += ch
  }
  return out.replace(/,\s*([}\]])/g, "$1")
}

const parseTsconfigFile = (tsconfigPath: string): ParsedTsconfig | undefined => {
  try {
    const raw = readFileSync(tsconfigPath, "utf8")
    const parsed: unknown = JSON.parse(stripJsonCommentsAndTrailingCommas(raw))
    if (typeof parsed !== "object" || parsed === null || Array.isArray(parsed)) return undefined
    return parsed as ParsedTsconfig
  } catch {
    return undefined
  }
}

const resolveReferenceTsconfig = (parentTsconfig: string, refPath: string): string | undefined => {
  const abs = resolve(dirname(parentTsconfig), refPath)
  if (!existsSync(abs)) return undefined
  try {
    if (statSync(abs).isDirectory()) {
      const nested = join(abs, "tsconfig.json")
      return existsSync(nested) ? nested : undefined
    }
    return abs
  } catch {
    return undefined
  }
}

const collectTsconfigProjects = (rootTsconfig: string): readonly string[] => {
  const visited = new Set<string>()
  const result: string[] = []
  const queue = [resolve(rootTsconfig)]
  while (queue.length > 0 && result.length < 32) {
    const current = queue.shift()!
    if (visited.has(current)) continue
    visited.add(current)
    const parsed = parseTsconfigFile(current)
    if (parsed === undefined) continue
    result.push(current)
    if (Array.isArray(parsed.references)) {
      for (const ref of parsed.references) {
        if (typeof ref?.path !== "string") continue
        const resolvedRef = resolveReferenceTsconfig(current, ref.path)
        if (resolvedRef !== undefined && !visited.has(resolvedRef)) {
          queue.push(resolvedRef)
        }
      }
    }
  }
  return result
}

const findNearestTsconfig = (rootDir: string, explicit?: string): string | undefined => {
  if (explicit !== undefined) {
    const abs = resolve(rootDir, explicit)
    return existsSync(abs) ? abs : undefined
  }
  let cur = resolve(rootDir)
  while (true) {
    const candidate = join(cur, "tsconfig.json")
    if (existsSync(candidate)) return candidate
    const parent = dirname(cur)
    if (parent === cur) return undefined
    cur = parent
  }
}

const isNodeLike = (value: unknown): value is TsrsNodeLike => typeof value === "object" && value !== null && "pos" in value && "end" in value

const findDeepestNodeAt = (root: TsrsNodeLike, targetPos: number): TsrsNodeLike | undefined => {
  if (targetPos < 0 || targetPos > root.end) return undefined
  let best: TsrsNodeLike | undefined
  const visit = (node: TsrsNodeLike): void => {
    if (node.pos > targetPos || node.end < targetPos) return
    if (node !== root) {
      if (best === undefined || node.end - node.pos <= best.end - best.pos) best = node
    }
    if (typeof node.forEachChild === "function") {
      node.forEachChild(visit)
      return
    }
    for (const [key, val] of Object.entries(node)) {
      if (key === "parent" || key === "sourceFile") continue
      if (Array.isArray(val)) {
        for (const item of val) {
          if (isNodeLike(item)) visit(item)
        }
      } else if (isNodeLike(val)) {
        visit(val)
      }
    }
  }
  visit(root)
  return best
}

const splitTopLevelUnion = (ty: string): readonly string[] => {
  const parts: string[] = []
  let depth = 0
  let start = 0
  for (let i = 0; i < ty.length; i += 1) {
    const ch = ty[i]!
    if (ch === "(" || ch === "<" || ch === "[" || ch === "{") depth += 1
    else if (ch === ")" || ch === ">" || ch === "]" || ch === "}") depth = Math.max(0, depth - 1)
    else if (ch === "|" && depth === 0) {
      parts.push(ty.slice(start, i).trim())
      start = i + 1
    }
  }
  const tail = ty.slice(start).trim()
  if (tail.length > 0) parts.push(tail)
  return parts
}

const stripOuterParens = (ty: string): string => {
  let s = ty.trim()
  while (s.startsWith("(") && s.endsWith(")")) {
    let depth = 0
    let wrapsAll = true
    for (let i = 0; i < s.length - 1; i += 1) {
      const ch = s[i]!
      if (ch === "(") depth += 1
      else if (ch === ")") depth -= 1
      if (depth === 0) {
        wrapsAll = false
        break
      }
    }
    if (!wrapsAll) break
    s = s.slice(1, -1).trim()
  }
  return s
}

const isSingleArrayOrString = (raw: string): boolean => {
  let s = stripOuterParens(raw)
  if (s.startsWith("readonly ")) s = stripOuterParens(s.slice(9))
  if (s === "string") return true
  if (s.startsWith("Array<") && s.endsWith(">")) return true
  if (s.startsWith("ReadonlyArray<") && s.endsWith(">")) return true
  if (s.endsWith("[]")) return true
  if (s.startsWith("[") && s.endsWith("]")) return true
  return false
}

const NULLABLE_TYPE_RE = /(?:^|\|)\s*(?:null|undefined)\s*(?:\||$)/

const isTsrsAsyncModule = (mod: unknown): mod is TsrsAsyncModuleLike =>
  typeof mod === "object" && mod !== null && "API" in mod && typeof (mod as { readonly API?: unknown }).API === "function"

const loadTsrsAsync = async (): Promise<TsrsAsyncModuleLike | undefined> => {
  try {
    const mod: unknown = await import("tsrs/async")
    if (isTsrsAsyncModule(mod)) return mod
  } catch {
    // Fall through to createRequire resolution for Node outside package root.
  }
  try {
    const req = createRequire(import.meta.url)
    const resolved = req.resolve("tsrs/async")
    const mod: unknown = await import(pathToFileURL(resolved).href)
    return isTsrsAsyncModule(mod) ? mod : undefined
  } catch {
    return undefined
  }
}

/**
 * Open a Rust-backed `tsrs/async` snapshot for a project (including referenced sub-projects)
 * and expose cached type queries. Returns `undefined` when no valid `tsconfig.json` exists or
 * `tsrs/async` is unavailable.
 */
export const createTsrsTypeOracle = async (rootDir: string, tsconfigPath?: string): Promise<TsrsTypeOracle | undefined> => {
  const tsconfig = findNearestTsconfig(rootDir, tsconfigPath)
  if (tsconfig === undefined) return undefined
  const openProjects = collectTsconfigProjects(tsconfig)
  if (openProjects.length === 0) return undefined
  const tsrsMod = await loadTsrsAsync()
  if (tsrsMod === undefined) return undefined

  let api: TsrsApiLike | undefined
  try {
    api = new tsrsMod.API({ cwd: dirname(tsconfig) })
    const snapshot = await api.createSnapshot({ openProjects })
    const projects = [...snapshot.getProjects()]
    if (projects.length === 0) {
      await api.close()
      return undefined
    }

    const fileCache = new Map<string, { readonly project: TsrsProjectLike; readonly sf: TsrsSourceFileLike } | null>()
    const typeCache = new Map<string, { readonly text: string; readonly isArrOrStr: boolean } | undefined>()
    let closed = false

    const resolveFileEntry = async (filePath: string): Promise<{ readonly project: TsrsProjectLike; readonly sf: TsrsSourceFileLike } | undefined> => {
      const abs = resolve(rootDir, filePath)
      if (fileCache.has(abs)) return fileCache.get(abs) ?? undefined
      const ordered = [...projects].sort((a, b) => {
        const aDir = a.configFileName !== undefined ? dirname(a.configFileName) : ""
        const bDir = b.configFileName !== undefined ? dirname(b.configFileName) : ""
        const aMatch = aDir.length > 0 && abs.startsWith(aDir) ? aDir.length : -1
        const bMatch = bDir.length > 0 && abs.startsWith(bDir) ? bDir.length : -1
        return bMatch - aMatch
      })
      for (const project of ordered) {
        const sf = await project.program.getSourceFile(abs)
        if (sf !== undefined) {
          const entry = { project, sf }
          fileCache.set(abs, entry)
          return entry
        }
      }
      fileCache.set(abs, null)
      return undefined
    }

    const checkArrayOrStringType = async (checker: TsrsCheckerLike, ty: TsrsTypeLike, text: string): Promise<boolean> => {
      try {
        if (typeof checker.isArrayType === "function" && (await checker.isArrayType(ty))) return true
        if (typeof checker.isTupleType === "function" && (await checker.isTupleType(ty))) return true
        if (typeof ty.isUnionType === "function" && ty.isUnionType() && Array.isArray(ty.types) && ty.types.length > 0) {
          for (const member of ty.types) {
            const mt = await checker.typeToString(member)
            if (!(await checkArrayOrStringType(checker, member, mt))) return false
          }
          return true
        }
      } catch {
        // Fall back to balanced string inspection.
      }
      const parts = splitTopLevelUnion(text)
      return parts.length > 0 && parts.every((p) => isSingleArrayOrString(p))
    }

    const queryAt = async (filePath: string, pos: number): Promise<{ readonly text: string; readonly isArrOrStr: boolean } | undefined> => {
      if (closed) return undefined
      const abs = resolve(rootDir, filePath)
      const key = `${abs}:${pos}`
      if (typeCache.has(key)) return typeCache.get(key)
      try {
        const entry = await resolveFileEntry(abs)
        if (entry === undefined) {
          typeCache.set(key, undefined)
          return undefined
        }
        if (pos < 0 || pos > entry.sf.end) {
          typeCache.set(key, undefined)
          return undefined
        }
        const node = findDeepestNodeAt(entry.sf, pos)
        if (node === undefined) {
          typeCache.set(key, undefined)
          return undefined
        }
        // Skip `return` / statement keywords that yield spurious `any`.
        const ty = await entry.project.checker.getTypeAtLocation(node)
        const text = (await entry.project.checker.typeToString(ty)).trim()
        if (text.length === 0) {
          typeCache.set(key, undefined)
          return undefined
        }
        const isArrOrStr = await checkArrayOrStringType(entry.project.checker, ty, text)
        const result = { text, isArrOrStr }
        typeCache.set(key, result)
        return result
      } catch {
        typeCache.set(key, undefined)
        return undefined
      }
    }

    const getTypeStringAt = async (filePath: string, pos: number): Promise<string | undefined> => (await queryAt(filePath, pos))?.text

    const isNullableAt = async (filePath: string, pos: number): Promise<boolean | undefined> => {
      const q = await queryAt(filePath, pos)
      if (q === undefined) return undefined
      if (q.text === "any" || q.text === "unknown") return true
      return splitTopLevelUnion(q.text).some((part) => part === "null" || part === "undefined" || NULLABLE_TYPE_RE.test(part))
    }

    const isArrayOrStringAt = async (filePath: string, pos: number): Promise<boolean | undefined> => (await queryAt(filePath, pos))?.isArrOrStr

    const close = async (): Promise<void> => {
      if (closed) return
      closed = true
      fileCache.clear()
      typeCache.clear()
      await api?.close().catch(() => undefined)
    }

    return { tsconfigPath: tsconfig, getTypeStringAt, isNullableAt, isArrayOrStringAt, close }
  } catch {
    await api?.close().catch(() => undefined)
    return undefined
  }
}

// Fast Rust-backed TypeScript 7 type oracle using `tsrs/async` (works on both Bun and Node).
import { existsSync, readFileSync, statSync } from "node:fs"
import { createRequire } from "node:module"
import { dirname, join, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import { TypeFlags } from "../lang/ts"
import { everyAsync } from "../lang/ts/async"
import { parseJsonc } from "../lang/ts/resolve"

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
  readonly flags: TypeFlags
  readonly isUnionType: () => boolean
  readonly getTypes?: () => Promise<readonly TsrsTypeLike[]>
}

interface TsrsCheckerLike {
  readonly getTypeAtLocation: (node: TsrsNodeLike) => Promise<TsrsTypeLike>
  readonly typeToString: (type: unknown) => Promise<string>
  readonly isArrayType: (type: TsrsTypeLike) => Promise<boolean>
  readonly isTupleType: (type: TsrsTypeLike) => Promise<boolean>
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

const parseTsconfigFile = async (tsconfigPath: string): Promise<ParsedTsconfig | undefined> => {
  try {
    const { config, error } = await parseJsonc(tsconfigPath, readFileSync(tsconfigPath, "utf8"))
    if (error !== undefined || typeof config !== "object" || config === null || Array.isArray(config)) return undefined
    return config as ParsedTsconfig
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

const collectTsconfigProjects = async (rootTsconfig: string): Promise<readonly string[]> => {
  const visited = new Set<string>()
  const result: string[] = []
  const queue = [resolve(rootTsconfig)]
  while (queue.length > 0 && result.length < 32) {
    const current = queue.shift()!
    if (visited.has(current)) continue
    visited.add(current)
    const parsed = await parseTsconfigFile(current)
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

interface TypeAnswer {
  readonly text: string
  readonly nullable: boolean
  readonly isArrOrStr: boolean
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

const membersOf = async (type: TsrsTypeLike): Promise<readonly TsrsTypeLike[]> => (type.isUnionType() ? ((await type.getTypes?.()) ?? [type]) : [type])

const acceptsNullish = (type: TsrsTypeLike): boolean => (type.flags & (TypeFlags.Null | TypeFlags.Undefined | TypeFlags.Any | TypeFlags.Unknown)) !== 0

const isArrayOrString = async (checker: TsrsCheckerLike, type: TsrsTypeLike): Promise<boolean> =>
  (type.flags & TypeFlags.StringLike) !== 0 || (await checker.isArrayType(type)) || (await checker.isTupleType(type))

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
  const openProjects = await collectTsconfigProjects(tsconfig)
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
    const typeCache = new Map<string, TypeAnswer | undefined>()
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

    const queryAt = async (filePath: string, pos: number): Promise<TypeAnswer | undefined> => {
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
        const members = await membersOf(ty)
        const result = { text, nullable: members.some(acceptsNullish), isArrOrStr: await everyAsync(members, (member) => isArrayOrString(entry.project.checker, member)) }
        typeCache.set(key, result)
        return result
      } catch {
        typeCache.set(key, undefined)
        return undefined
      }
    }

    const getTypeStringAt = async (filePath: string, pos: number): Promise<string | undefined> => (await queryAt(filePath, pos))?.text

    const isNullableAt = async (filePath: string, pos: number): Promise<boolean | undefined> => (await queryAt(filePath, pos))?.nullable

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

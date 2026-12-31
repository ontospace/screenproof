// Fast Rust-backed TypeScript 7 type oracle using `tsrs/async` (works on both Bun and Node).
import { existsSync } from "node:fs"
import { dirname, join, resolve } from "node:path"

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

interface TsrsCheckerLike {
  readonly getTypeAtLocation: (node: TsrsNodeLike) => Promise<unknown>
  readonly typeToString: (type: unknown) => Promise<string>
}

interface TsrsProjectLike {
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

const findDeepestNodeAt = (root: TsrsNodeLike, targetPos: number): TsrsNodeLike => {
  let best = root
  const visit = (node: TsrsNodeLike): void => {
    if (node.pos > targetPos || node.end < targetPos) return
    if (node.end - node.pos <= best.end - best.pos) best = node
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

const NULLABLE_TYPE_RE = /(?:^|\|)\s*(?:null|undefined)\s*(?:\||$)/
const ARRAY_OR_STRING_RE = /^(?:string|readonly\s+string|Array<|ReadonlyArray<|readonly\s+.+\[\]|.+\[\]$)/

const loadTsrsAsync = async (): Promise<TsrsAsyncModuleLike | undefined> => {
  try {
    const mod = (await import("tsrs/async")) as unknown as Partial<TsrsAsyncModuleLike>
    return typeof mod.API === "function" ? (mod as TsrsAsyncModuleLike) : undefined
  } catch {
    return undefined
  }
}

/**
 * Open a single Rust-backed `tsrs/async` snapshot for a project and expose cached type queries.
 * Returns `undefined` when no `tsconfig.json` exists or `tsrs/async` is unavailable.
 */
export const createTsrsTypeOracle = async (rootDir: string, tsconfigPath?: string): Promise<TsrsTypeOracle | undefined> => {
  const tsconfig = findNearestTsconfig(rootDir, tsconfigPath)
  if (tsconfig === undefined) return undefined
  const tsrsMod = await loadTsrsAsync()
  if (tsrsMod === undefined) return undefined

  let api: TsrsApiLike | undefined
  try {
    api = new tsrsMod.API({ cwd: dirname(tsconfig) })
    const snapshot = await api.createSnapshot({ openProjects: [tsconfig] })
    const projects = snapshot.getProjects()
    const project = projects[0]
    if (project === undefined) {
      await api.close()
      return undefined
    }

    const fileCache = new Map<string, TsrsSourceFileLike | null>()
    const typeCache = new Map<string, string | undefined>()
    let closed = false

    const getSourceFile = async (filePath: string): Promise<TsrsSourceFileLike | undefined> => {
      const abs = resolve(rootDir, filePath)
      if (fileCache.has(abs)) return fileCache.get(abs) ?? undefined
      const sf = await project.program.getSourceFile(abs)
      fileCache.set(abs, sf ?? null)
      return sf
    }

    const getTypeStringAt = async (filePath: string, pos: number): Promise<string | undefined> => {
      if (closed) return undefined
      const abs = resolve(rootDir, filePath)
      const key = `${abs}:${pos}`
      if (typeCache.has(key)) return typeCache.get(key)
      try {
        const sf = await getSourceFile(abs)
        if (sf === undefined) {
          typeCache.set(key, undefined)
          return undefined
        }
        const node = findDeepestNodeAt(sf, pos)
        const ty = await project.checker.getTypeAtLocation(node)
        const text = await project.checker.typeToString(ty)
        const clean = text.trim().length > 0 ? text.trim() : undefined
        typeCache.set(key, clean)
        return clean
      } catch {
        typeCache.set(key, undefined)
        return undefined
      }
    }

    const isNullableAt = async (filePath: string, pos: number): Promise<boolean | undefined> => {
      const ty = await getTypeStringAt(filePath, pos)
      if (ty === undefined) return undefined
      if (ty === "any" || ty === "unknown") return true
      return NULLABLE_TYPE_RE.test(ty)
    }

    const isArrayOrStringAt = async (filePath: string, pos: number): Promise<boolean | undefined> => {
      const ty = await getTypeStringAt(filePath, pos)
      if (ty === undefined) return undefined
      const parts = ty.split("|").map((p) => p.trim())
      return parts.every((p) => ARRAY_OR_STRING_RE.test(p))
    }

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

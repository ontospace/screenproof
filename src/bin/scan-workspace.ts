// `.git`-bounded workspace metadata/sibling reader and ancestor dependency import filter for `fs-scan`.
import { existsSync, readdirSync, readFileSync, realpathSync, statSync } from "node:fs"
import { basename, dirname, isAbsolute, join, relative, resolve, sep } from "node:path"
import picomatch from "picomatch"

export const ALWAYS_SKIP_DIRS = new Set([
  ".git",
  "node_modules",
  ".screenproof-cache",
  ".lemmascript",
  ".cache",
  ".next",
  ".nuxt",
  ".svelte-kit",
  ".turbo",
  ".vercel",
  ".expo",
  ".claude",
  ".agents",
  ".cursor",
  ".codex",
  ".gemini",
])
export const DEFAULT_MAX_FILE_BYTES = 2 * 1024 * 1024
const SCRIPT_IMPORT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/i
const IMPORT_FILE_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs|vue|svelte)$/i
const escapeRegExp = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
const pkgImportPattern = (pkg: string): RegExp => new RegExp(`(?:^|[\\s;{}])(?:from\\s+|import\\s+|(?:require|import)\\(\\s*)["']${escapeRegExp(pkg)}(?:/[^"']*)?["']`, "m")
const WORKSPACE_META_NAMES = new Set(["package.json", "pnpm-workspace.yaml", "tsconfig.json"])

const findGitContext = (startDir: string): { readonly repoRoot: string; readonly realRoot: string } | undefined => {
  for (let dir = resolve(startDir); ; dir = dirname(dir)) {
    if (existsSync(join(dir, ".git"))) {
      try {
        return { repoRoot: dir, realRoot: realpathSync(dir) }
      } catch {
        return undefined
      }
    }
    if (dirname(dir) === dir) return undefined
  }
}

const isInsideDir = (root: string, target: string): boolean => {
  const rel = relative(root, target)
  return rel === "" || (!rel.startsWith(".." + sep) && rel !== ".." && !isAbsolute(rel))
}

const isSafeRel = (p: string): boolean =>
  !p.includes(":") &&
  p
    .replaceAll("\\", "/")
    .split("/")
    .every((s) => s.length > 0 && s !== "." && s !== ".." && s.toLowerCase() !== "node_modules")

export const readDirSafe = (dir: string) => {
  try {
    return readdirSync(dir, { withFileTypes: true })
  } catch {
    return []
  }
}

const readBoundedSafe = (repoRoot: string, realRoot: string, relPath: string, maxBytes: number): string | undefined => {
  if (!isSafeRel(relPath)) return undefined
  const abs = resolve(repoRoot, relPath)
  try {
    const st = statSync(abs, { throwIfNoEntry: false })
    return st?.isFile() && st.size <= maxBytes && isInsideDir(realRoot, realpathSync(abs)) ? readFileSync(abs, "utf8") : undefined
  } catch {
    return undefined
  }
}

export const readAncestorDeps = (rootDir: string): Record<string, string> => {
  const absRoot = resolve(rootDir)
  const ctx = findGitContext(absRoot)
  if (!ctx || ctx.repoRoot === absRoot) return {}
  const merged: Record<string, string> = {}
  for (let dir = dirname(absRoot); isInsideDir(ctx.repoRoot, dir); dir = dirname(dir)) {
    const text = readBoundedSafe(ctx.repoRoot, ctx.realRoot, relative(ctx.repoRoot, join(dir, "package.json")).replaceAll("\\", "/"), DEFAULT_MAX_FILE_BYTES)
    if (text) {
      try {
        const parsed = JSON.parse(text) as { readonly dependencies?: Record<string, string>; readonly devDependencies?: Record<string, string> }
        Object.assign(merged, parsed.dependencies, parsed.devDependencies)
      } catch {
        /* ignore malformed ancestor manifest */
      }
    }
    if (dir === ctx.repoRoot || dirname(dir) === dir) break
  }
  return merged
}

/** Filter ancestor-only dependencies to packages actually imported (exact or subpath) by scanned source files. */
export const filterAncestorDepsByImports = (
  rootDir: string,
  files: readonly string[],
  ancestorDeps: Record<string, string>,
  localDeps: Record<string, string>,
  trackedDeps: ReadonlySet<string>
): Record<string, string> => {
  const remaining = new Map([...trackedDeps].filter((k) => k in ancestorDeps && !(k in localDeps)).map((k) => [k, pkgImportPattern(k)]))
  if (remaining.size === 0) return {}
  const kept: Record<string, string> = {}
  for (const rel of files) {
    if (remaining.size === 0) break
    if (!IMPORT_FILE_RE.test(rel)) continue
    let text: string
    try {
      const abs = resolve(rootDir, rel)
      const st = statSync(abs, { throwIfNoEntry: false })
      if (!st?.isFile() || st.size > DEFAULT_MAX_FILE_BYTES) continue
      text = readFileSync(abs, "utf8")
        .split(/\r?\n/)
        .filter((l) => !/^\s*(?:\/\/|\*|\/\*)/.test(l))
        .join("\n")
    } catch {
      continue
    }
    for (const [pkg, re] of remaining) {
      if (re.test(text)) {
        kept[pkg] = ancestorDeps[pkg]!
        remaining.delete(pkg)
      }
    }
  }
  return kept
}

export interface WorkspaceContextReader {
  readonly repoRoot: string
  readonly snapshotPrefix: string
  readonly readMetadata: (repoRelPath: string) => string | undefined
  readonly readWorkspaceManifests: (patterns: readonly string[]) => ReadonlyMap<string, string>
  readonly readWorkspaceSource: (repoRelPath: string) => string | undefined
  readonly accessedMetadata: () => readonly string[]
  readonly accessedSiblings: () => readonly string[]
}

/** Create a `.git`-bounded reader for ancestor metadata and declared workspace sibling package sources. */
export const createWorkspaceContextReader = (rootDir: string, options: { readonly maxFileBytes?: number } = {}): WorkspaceContextReader | undefined => {
  const absRoot = resolve(rootDir)
  const ctx = findGitContext(absRoot)
  if (!ctx) return undefined
  const { repoRoot, realRoot } = ctx
  const maxBytes = options.maxFileBytes ?? DEFAULT_MAX_FILE_BYTES
  const snapshotPrefix = relative(repoRoot, absRoot).replaceAll("\\", "/")
  const metaRead = new Set<string>()
  const siblingRead = new Set<string>()
  const track = (relPath: string, ok: boolean, set: Set<string>): string | undefined => {
    const text = ok ? readBoundedSafe(repoRoot, realRoot, relPath, maxBytes) : undefined
    if (text !== undefined && snapshotPrefix && !relPath.startsWith(snapshotPrefix + "/")) set.add(relPath)
    return text
  }
  return {
    repoRoot,
    snapshotPrefix,
    readMetadata: (relPath) => track(relPath, WORKSPACE_META_NAMES.has(basename(relPath)), metaRead),
    readWorkspaceSource: (relPath) => track(relPath, SCRIPT_IMPORT_RE.test(relPath), siblingRead),
    accessedMetadata: () => [...metaRead],
    accessedSiblings: () => [...siblingRead],
    readWorkspaceManifests: (patterns) => {
      const out = new Map<string, string>()
      const pos = patterns.filter((p) => !p.startsWith("!")).map((p) => picomatch(p))
      const neg = patterns.filter((p) => p.startsWith("!")).map((p) => picomatch(p.slice(1)))
      const record = (dirRel: string) => {
        if (!dirRel || !pos.some((t) => t(dirRel)) || neg.some((t) => t(dirRel))) return
        const text = readBoundedSafe(repoRoot, realRoot, `${dirRel}/package.json`, maxBytes)
        if (text !== undefined) out.set(`${dirRel}/package.json`, text)
      }
      for (const pat of patterns.filter((p) => !p.startsWith("!"))) {
        if (!isSafeRel(pat.replace(/\*/g, "x"))) continue
        if (!pat.includes("*")) {
          record(pat)
          continue
        }
        const parts = pat.split("/")
        const firstGlob = parts.findIndex((p) => p.includes("*"))
        const baseRel = parts.slice(0, firstGlob).join("/")
        const walk = (absDir: string, relDir: string, depth: number) => {
          if (depth > 4) return
          for (const e of readDirSafe(absDir)) {
            if (!e.isDirectory() || ALWAYS_SKIP_DIRS.has(e.name) || e.name.startsWith(".")) continue
            const nextRel = relDir ? `${relDir}/${e.name}` : e.name
            record(nextRel)
            if (parts[firstGlob]?.includes("**") || depth < parts.length - firstGlob - 1) walk(join(absDir, e.name), nextRel, depth + 1)
          }
        }
        walk(baseRel ? resolve(repoRoot, baseRel) : repoRoot, baseRel, 0)
      }
      return out
    },
  }
}

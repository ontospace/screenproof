// Zero-Bun .gitignore-aware file scanner with nested ignores, size caps, max-files, max-duration, and AbortSignal caps.
import { closeSync, existsSync, openSync, readdirSync, readFileSync, readSync, statSync } from "node:fs"
import { dirname, join, relative, resolve } from "node:path"
import { collapseDoubleStars } from "../kernel/define"
import type { ProjectCapabilities, ProjectSnapshot } from "../kernel/types"

export const ALWAYS_SKIP_DIRS = new Set([
  ".git",
  "node_modules",
  "dist",
  ".screenproof-cache",
  ".lemmascript",
  ".cache",
  "coverage",
  ".next",
  "build",
  "out",
  ".nuxt",
  ".svelte-kit",
  ".turbo",
  ".vercel",
  "storybook-static",
  "vendor",
  ".expo",
  ".claude",
  ".agents",
  ".cursor",
  ".codex",
  ".gemini",
])
const SOURCE_EXT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs|vue|svelte|css|scss|html?|svg|contract|prisma)$/i
export const SKIP_FILE_RE = /\.(?:d\.ts|d\.mts|d\.cts|min\.js|min\.mjs|min\.cjs)$/i
const SKIP_NON_CONTRACT_DIRS = new Set(["test", "tests", "__tests__", "e2e", "fixtures", "__fixtures__", "mock", "mocks", "__mocks__"])
const SKIP_NON_CONTRACT_FILE_RE = /\.(?:test|e2e)\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/i
const PUBLIC_JS_RE = /(?:^|\/)public\/.+\.(?:js|mjs|cjs)$/i
const EMSCRIPTEN_RE = /EMSCRIPTEN_START_FUNCS|["'](?:almost|use) asm["']/
/** Return true for vendored/minified or Emscripten/WASM-wrapper JS assets under `public/`. */
export const isMinifiedOrEmscriptenPublicAsset = (absPath: string, rel: string): boolean => {
  if (!PUBLIC_JS_RE.test(rel)) return false
  let fd: number | undefined
  try {
    fd = openSync(absPath, "r")
    const buf = Buffer.allocUnsafe(8192)
    const bytes = readSync(fd, buf, 0, buf.length, 0)
    const sample = buf.toString("utf8", 0, bytes)
    return EMSCRIPTEN_RE.test(sample) || sample.split(/\r?\n/).some((line) => line.length > 500)
  } catch {
    return false
  } finally {
    if (fd !== undefined) closeSync(fd)
  }
}
const isSkippedNonContractDir = (name: string): boolean => SKIP_NON_CONTRACT_DIRS.has(name)
const isSkippedNonContractFile = (name: string): boolean => !name.endsWith(".contract") && SKIP_NON_CONTRACT_FILE_RE.test(name)
const LOCALE_JSON_RE = /(?:^|\/)(?:locales|messages|i18n|translations)\/(?:.+\/)?[^/]+\.json$/i
const NON_UI_LOCALE_DIR_RE = /(?:^|\/)(?:data|fixtures|__fixtures__|mocks|__mocks__)\//i
const UI_ROOT_PREFIX_RE = /^(?:src|app|mobile|web)\//i
const isLocaleJsonFile = (rel: string): boolean => LOCALE_JSON_RE.test(rel) && (!NON_UI_LOCALE_DIR_RE.test(rel) || UI_ROOT_PREFIX_RE.test(rel))
const SPEC_JSON_RE =
  /(?:^|[./-])(?:statechart|layout|view|view-ir|focus|focus-obscured|contrast|reading-flow|aria-live|motion|rtl|algebra|protocol|routes|i18n|timing|plasticity|agent-trace|compliance|critical-fields|postmessage|sanitizer|signals|stream|stream-frames|lenses|cls|clickjacking|headers)\.json$/i
const isScannableFile = (rel: string, name: string): boolean => !SKIP_FILE_RE.test(name) && (SOURCE_EXT_RE.test(name) || isLocaleJsonFile(rel) || SPEC_JSON_RE.test(name))
const DEFAULT_MAX_FILE_BYTES = 2 * 1024 * 1024

interface IgnoreMatcher {
  readonly regex: RegExp
  readonly negated: boolean
  readonly dirOnly: boolean
  readonly baseRel: string
}

const globToRegex = (rawPattern: string): RegExp => {
  const pattern = collapseDoubleStars(rawPattern)
  let out = ""
  const anchored = pattern.startsWith("/")
  const clean = anchored ? pattern.slice(1) : pattern
  for (let i = 0; i < clean.length; i += 1) {
    const ch = clean[i] ?? ""
    if (ch === "*") {
      if (clean[i + 1] === "*") {
        out += clean[i + 2] === "/" ? "(?:.*/)?" : ".*"
        i += clean[i + 2] === "/" ? 2 : 1
      } else {
        out += "[^/]*"
      }
    } else if (ch === "?") {
      out += "[^/]"
    } else if (/[.+^${}()|[\]\\]/.test(ch)) {
      out += `\\${ch}`
    } else {
      out += ch
    }
  }
  const hasSlash = clean.includes("/")
  const prefix = anchored || hasSlash ? "^" : "(?:^|/)"
  return new RegExp(`${prefix}${out}(?:/.*)?$`)
}

const parseGitignoreFile = (filePath: string, baseRel: string): readonly IgnoreMatcher[] => {
  if (!existsSync(filePath)) return []
  let raw: string
  try {
    raw = readFileSync(filePath, "utf8")
  } catch {
    return []
  }
  const matchers: IgnoreMatcher[] = []
  for (const line of raw.split(/\r?\n/)) {
    const trimmed = line.trim()
    if (trimmed.length === 0 || trimmed.startsWith("#")) continue
    const negated = trimmed.startsWith("!")
    const body = negated ? trimmed.slice(1) : trimmed
    const dirOnly = body.endsWith("/")
    const pat = dirOnly ? body.slice(0, -1) : body
    if (pat.length === 0) continue
    matchers.push({ regex: globToRegex(pat), negated, dirOnly, baseRel })
  }
  return matchers
}

const collectAncestorMatchers = (scanRoot: string): readonly IgnoreMatcher[] => {
  const dirs: string[] = []
  let cur = dirname(scanRoot)
  while (true) {
    dirs.push(cur)
    if (existsSync(join(cur, ".git"))) break
    const parent = dirname(cur)
    if (parent === cur) break
    cur = parent
  }
  const out: IgnoreMatcher[] = []
  for (let i = dirs.length - 1; i >= 0; i -= 1) {
    const dir = dirs[i]!
    const gi = join(dir, ".gitignore")
    if (existsSync(gi)) {
      out.push(...parseGitignoreFile(gi, relative(dir, scanRoot).replaceAll("\\", "/")))
    }
  }
  return out
}

const isIgnored = (relPath: string, isDir: boolean, matchers: readonly IgnoreMatcher[]): boolean => {
  let ignored = false
  for (const m of matchers) {
    // Do not let an ancestor .gitignore rule that excludes the explicit scan root itself (e.g. `.claude/worktrees/`) wipe out the entire scan.
    if (m.baseRel.length > 0 && !m.baseRel.startsWith("..") && m.regex.test(`${m.baseRel}/`)) continue
    const target = m.baseRel.length === 0 || m.baseRel.startsWith("..") ? relPath : `${m.baseRel}/${relPath}`
    if (m.dirOnly && !isDir) {
      if (m.regex.test(`${target}/`) && !m.negated) ignored = true
      continue
    }
    if (m.regex.test(target)) ignored = !m.negated
  }
  return ignored
}

export interface ScanResult {
  readonly rootDir: string
  readonly files: readonly string[]
  readonly capHit: "max-files" | "max-duration" | "cancelled" | undefined
  readonly singleFile?: boolean
}

/** Walk `targetPath` respecting ancestor/nested `.gitignore`, `--max-files`, `--max-duration`, and `AbortSignal`. */
export const scanProjectFiles = (targetPath: string, options: { readonly maxFiles?: number; readonly maxDurationMs?: number; readonly signal?: AbortSignal } = {}): ScanResult => {
  const abs = resolve(targetPath)
  if (!existsSync(abs)) throw new Error(`Path does not exist: ${targetPath}`)
  const st = statSync(abs)
  if (st.isFile()) {
    const rootDir = dirname(abs)
    return { rootDir, files: [relative(rootDir, abs).replaceAll("\\", "/")], capHit: undefined, singleFile: true }
  }

  const rootMatchers = [...collectAncestorMatchers(abs), ...parseGitignoreFile(join(abs, ".gitignore"), "")]
  const deadline = options.maxDurationMs !== undefined ? Date.now() + options.maxDurationMs : undefined
  const files: string[] = []
  let capHit: ScanResult["capHit"]

  const checkCap = (): boolean => {
    if (capHit !== undefined) return true
    if (options.signal?.aborted) {
      capHit = "cancelled"
      return true
    }
    if (deadline !== undefined && Date.now() >= deadline) {
      capHit = "max-duration"
      return true
    }
    return false
  }

  const visit = (dir: string, relDir: string, matchers: readonly IgnoreMatcher[], isRoot: boolean): void => {
    if (checkCap()) return
    let entries
    try {
      entries = readdirSync(dir, { withFileTypes: true })
    } catch {
      return
    }
    const hasLocalGitignore = !isRoot && entries.some((e) => e.name === ".gitignore" && !e.isDirectory())
    const localMatchers = hasLocalGitignore ? parseLocalMatchers(dir, relDir, matchers) : matchers
    for (const entry of entries) {
      if (checkCap()) return
      const rel = relDir.length === 0 ? entry.name : `${relDir}/${entry.name}`
      if (entry.isDirectory()) {
        if (ALWAYS_SKIP_DIRS.has(entry.name) || (entry.name.startsWith(".") && entry.name !== ".github") || isSkippedNonContractDir(entry.name)) continue
        if (isIgnored(rel, true, localMatchers)) continue
        visit(join(dir, entry.name), rel, localMatchers, false)
        continue
      }
      if (!entry.isFile()) continue
      if (isSkippedNonContractFile(entry.name) || !isScannableFile(rel, entry.name)) continue
      if (isIgnored(rel, false, localMatchers)) continue
      if (isMinifiedOrEmscriptenPublicAsset(join(dir, entry.name), rel)) continue
      if (options.maxFiles !== undefined && files.length >= options.maxFiles) {
        capHit = "max-files"
        return
      }
      files.push(rel)
    }
  }

  visit(abs, "", rootMatchers, true)
  files.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
  return { rootDir: abs, files, capHit }
}

const parseLocalMatchers = (dir: string, relDir: string, parent: readonly IgnoreMatcher[]): readonly IgnoreMatcher[] => {
  const local = parseGitignoreFile(join(dir, ".gitignore"), "")
  if (local.length === 0) return parent
  const prefix = `${relDir}/`
  const wrapped: IgnoreMatcher[] = local.map((m) => ({
    ...m,
    regex: new RegExp(`^${prefix.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}${m.regex.source.replace(/^\^/, "").replace(/^\(\?:\^\|\/\)/, "(?:.*/)?")}`),
  }))
  return [...parent, ...wrapped]
}

export interface ProjectFeatures {
  readonly frameworks: readonly string[]
  readonly capabilities: ProjectCapabilities
  readonly isLibrary: boolean
}

interface PackageMeta {
  readonly deps: Record<string, string>
  readonly exports?: unknown
  readonly types?: unknown
  readonly typings?: unknown
  readonly main?: unknown
  readonly isPrivate: boolean
}

const HTTP_SERVER_DEPS = ["express", "fastify", "hono", "koa", "elysia", "@nestjs/core", "@hono/node-server", "@trpc/server"] as const
const DB_DEPS = ["prisma", "@prisma/client", "drizzle-orm", "pg", "mysql2", "better-sqlite3", "mongoose", "kysely", "@libsql/client", "typeorm", "sequelize"] as const
const ASTRO_CONFIG_FILES = ["astro.config.mjs", "astro.config.ts", "astro.config.js", "astro.config.mts"] as const
const REACT_IMPORT_RE = /(?:from\s+["'](?:react|react-dom)(?:\/[^"']*)?["']|require\(\s*["'](?:react|react-dom)(?:\/[^"']*)?["']\s*\))/
const TSX_FILE_RE = /\.(?:tsx|jsx)$/i

const readPackageMeta = (rootDir: string): PackageMeta => {
  const pkgPath = join(rootDir, "package.json")
  if (!existsSync(pkgPath)) return { deps: {}, isPrivate: false }
  try {
    const parsed = JSON.parse(readFileSync(pkgPath, "utf8")) as {
      readonly dependencies?: Record<string, string>
      readonly devDependencies?: Record<string, string>
      readonly exports?: unknown
      readonly types?: unknown
      readonly typings?: unknown
      readonly main?: unknown
      readonly private?: unknown
    }
    return {
      deps: { ...parsed.dependencies, ...parsed.devDependencies },
      exports: parsed.exports,
      types: parsed.types,
      typings: parsed.typings,
      main: parsed.main,
      isPrivate: parsed.private === true,
    }
  } catch {
    return { deps: {}, isPrivate: false }
  }
}

const SSR_DEPS = ["next", "remix", "@remix-run/react", "nuxt", "@sveltejs/kit"] as const
const APP_FRAMEWORK_DEPS = ["next", "nuxt", "remix", "@remix-run/react", "astro", "expo", "@sveltejs/kit"] as const
const LINT_CONFIG_FILES = ["eslint.config.js", "eslint.config.mjs", "eslint.config.ts", "oxlint.config.ts", ".oxlintrc.json"] as const

const fileMatches = (absPath: string, re: RegExp): boolean => {
  if (!existsSync(absPath)) return false
  try {
    return re.test(readFileSync(absPath, "utf8"))
  } catch {
    return false
  }
}

const isAstroStaticConfig = (rootDir: string): boolean => ASTRO_CONFIG_FILES.some((name) => fileMatches(join(rootDir, name), /output\s*:\s*["']static["']/))

const hasReactImportInFiles = (rootDir: string, files: readonly string[]): boolean =>
  files.some((rel) => TSX_FILE_RE.test(rel) && fileMatches(resolve(rootDir, rel), REACT_IMPORT_RE))

const hasAnyDep = (deps: Record<string, string>, names: readonly string[]): boolean => names.some((n) => n in deps)

const detectHasSsr = (rootDir: string, deps: Record<string, string>): boolean => hasAnyDep(deps, SSR_DEPS) || ("astro" in deps && !isAstroStaticConfig(rootDir))

const hasLibraryPackageFields = (pkg: PackageMeta): boolean =>
  [pkg.exports, pkg.types, pkg.typings].some((v) => v !== undefined) || (typeof pkg.main === "string" && !pkg.isPrivate)

const NESTED_FW_DEPS = ["next", "expo", "react-native", "astro"] as const
const NESTED_SKIP_DIRS = new Set([
  "node_modules",
  ".git",
  ".claude",
  ".worktrees",
  ".screenproof-cache",
  ".cache",
  ".next",
  "dist",
  "build",
  "out",
  "coverage",
  ".turbo",
  "fixtures",
  "e2e",
  "test",
  "tests",
  "__tests__",
])

const MAX_NESTED_DEPTH = 2

const readNestedWorkspaceDeps = (rootDir: string): Record<string, string> => {
  const out: Record<string, string> = {}
  const scan = (dir: string, depth: number): void => {
    if (depth > MAX_NESTED_DEPTH) return
    let entries: import("node:fs").Dirent[]
    try {
      entries = readdirSync(dir, { withFileTypes: true })
    } catch {
      return
    }
    for (const entry of entries) {
      if (!entry.isDirectory() || NESTED_SKIP_DIRS.has(entry.name) || entry.name.startsWith(".")) continue
      const sub = join(dir, entry.name)
      const pkg = readPackageMeta(sub)
      for (const name of NESTED_FW_DEPS) {
        if (name in pkg.deps) out[name] = pkg.deps[name]!
      }
      if (depth < MAX_NESTED_DEPTH) scan(sub, depth + 1)
    }
  }
  scan(rootDir, 1)
  return out
}

const VITE_CONFIG_FILES = ["vite.config.ts", "vite.config.js", "vite.config.mts", "vite.config.mjs"] as const
const SPA_APP_SUBDIRS = ["", "web", "app", "client"] as const
const hasViteSpaDir = (rootDir: string): boolean =>
  SPA_APP_SUBDIRS.some((sub) => {
    const dir = sub.length === 0 ? rootDir : join(rootDir, sub)
    if (!existsSync(join(dir, "index.html"))) return false
    const cfg = VITE_CONFIG_FILES.find((f) => existsSync(join(dir, f)))
    return cfg !== undefined && !fileMatches(join(dir, cfg), /\blib\s*:\s*\{/)
  })

const hasNestedLibraryOnly = (rootDir: string): boolean => {
  let entries: import("node:fs").Dirent[]
  try {
    entries = readdirSync(rootDir, { withFileTypes: true })
  } catch {
    return false
  }
  let foundLib = false
  for (const entry of entries) {
    if (!entry.isDirectory() || NESTED_SKIP_DIRS.has(entry.name) || entry.name.startsWith(".")) continue
    const subDir = join(rootDir, entry.name)
    const subPkg = readPackageMeta(subDir)
    if (Object.keys(subPkg.deps).length === 0 && !hasLibraryPackageFields(subPkg)) continue
    if (hasAnyDep(subPkg.deps, APP_FRAMEWORK_DEPS) || hasViteSpaDir(subDir)) return false
    if (hasLibraryPackageFields(subPkg)) foundLib = true
  }
  return foundLib
}

const detectIsLibrary = (rootDir: string, pkg: PackageMeta): boolean => {
  if (hasAnyDep(pkg.deps, APP_FRAMEWORK_DEPS) || ("vite" in pkg.deps && hasViteSpaDir(rootDir))) return false
  if (hasLibraryPackageFields(pkg)) return true
  return !existsSync(join(rootDir, "package.json")) && hasNestedLibraryOnly(rootDir)
}

const hasLintPresetMarker = (rootDir: string): boolean => LINT_CONFIG_FILES.some((f) => fileMatches(join(rootDir, f), /@ontoapp\/screenproof\/eslint/))

const detectHasReact = (rootDir: string, deps: Record<string, string>, files: readonly string[], hasOtherFrontend: boolean): boolean =>
  hasAnyDep(deps, ["react", "react-dom"]) || (!hasOtherFrontend && hasReactImportInFiles(rootDir, files))

/** Return the ordered list of detected framework/runtime IDs from `ProjectFeatures`. */
export const listDetectedFrameworks = (features: ProjectFeatures): readonly string[] => features.frameworks

/** Detect framework and lint preset markers read-only from `package.json` and lint config files. */
export const detectProjectFeatures = (rootDir: string, files: readonly string[] = []): ProjectFeatures => {
  const pkg = readPackageMeta(rootDir)
  const deps = pkg.deps
  const fwDeps = { ...readNestedWorkspaceDeps(rootDir), ...deps }
  const hasVue = "vue" in deps || files.some((f) => /\.vue$/i.test(f))
  const hasSvelte = "svelte" in deps || files.some((f) => /\.svelte$/i.test(f))
  const hasSolid = "solid-js" in deps
  const hasAngular = "@angular/core" in deps
  const hasOtherFrontend = [hasVue, hasSvelte, hasSolid, hasAngular].some(Boolean)
  const hasPrisma = hasAnyDep(deps, ["prisma", "@prisma/client"]) || files.some((f) => /\.prisma$/i.test(f))
  const candidates: ReadonlyArray<readonly [boolean, string]> = [
    [detectHasReact(rootDir, deps, files, hasOtherFrontend), "react"],
    ["next" in fwDeps, "nextjs"],
    [hasAnyDep(fwDeps, ["expo", "react-native"]), "expo"],
    ["astro" in fwDeps, "astro"],
    [hasVue, "vue"],
    [hasSvelte, "svelte"],
    [hasSolid, "solid"],
    [hasAngular, "angular"],
    ["effect" in deps, "effect"],
    [hasAnyDep(deps, ["exact", "@ontoapp/exact"]), "exact"],
    [hasAnyDep(deps, HTTP_SERVER_DEPS), "http"],
    [hasAnyDep(deps, DB_DEPS), "db"],
    [hasPrisma, "prisma"],
  ]
  const frameworks = candidates.filter(([on]) => on).map(([, id]) => id)
  return {
    frameworks,
    isLibrary: detectIsLibrary(rootDir, pkg),
    capabilities: {
      ssr: detectHasSsr(rootDir, deps),
      i18n: files.some((f) => isLocaleJsonFile(f)),
      aiBoundary: hasAnyDep(deps, ["ai", "@anthropic-ai/sdk", "openai", "@ai-sdk/react"]),
      lintPreset: hasLintPresetMarker(rootDir),
    },
  }
}

/** Build a cached `ProjectSnapshot` from a completed file scan for `runRules` with a per-file size cap. */
export const buildProjectSnapshot = (
  scan: { readonly rootDir: string; readonly files: readonly string[] },
  features: ProjectFeatures,
  options: { readonly maxFileBytes?: number } = {}
): ProjectSnapshot => {
  const maxBytes = options.maxFileBytes ?? DEFAULT_MAX_FILE_BYTES
  const fileCache = new Map<string, string | undefined>()
  return {
    rootDir: scan.rootDir,
    files: scan.files,
    frameworks: features.frameworks,
    capabilities: features.capabilities,
    mode: features.isLibrary ? "library" : "app",
    readFile: (relPath) => {
      if (fileCache.has(relPath)) return fileCache.get(relPath)
      const abs = resolve(scan.rootDir, relPath)
      let text: string | undefined
      try {
        const st = statSync(abs, { throwIfNoEntry: false })
        if (st && st.isFile() && st.size <= maxBytes) {
          text = readFileSync(abs, "utf8")
        }
      } catch {
        text = undefined
      }
      fileCache.set(relPath, text)
      return text
    },
  }
}

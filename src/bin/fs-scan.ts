// Zero-Bun .gitignore-aware file scanner with nested ignores, size caps, max-files, max-duration, and AbortSignal caps.
import { closeSync, existsSync, openSync, readdirSync, readFileSync, readSync, statSync } from "node:fs"
import { dirname, join, parse as parsePath, relative, resolve, sep } from "node:path"
import { collectAncestorMatchers, parseGitignoreFile, parseLocalMatchers, isIgnored, type IgnoreMatcher } from "./scan-ignore"
import { emptyExclusions, indexedPaths, type ScanExclusions } from "./scan-coverage"
import {
  ALWAYS_SKIP_DIRS,
  createWorkspaceContextReader,
  DEFAULT_MAX_FILE_BYTES,
  filterAncestorDepsByImports,
  readAncestorDeps,
  readDirSafe,
  type WorkspaceContextReader,
} from "./scan-workspace"
import { extensionOf } from "../lang/registry"
import type { ProjectCapabilities, ProjectSnapshot } from "../kernel/types"

export { ALWAYS_SKIP_DIRS, createWorkspaceContextReader, type WorkspaceContextReader }
const SOURCE_EXT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs|vue|svelte|css|s[ac]ss|html?|svg|prisma)$/i
export const SKIP_FILE_RE = /\.(?:d\.ts|d\.mts|d\.cts|min\.js|min\.mjs|min\.cjs)$/i
const SKIP_TEST_DIRS = new Set(["test", "tests", "__tests__", "e2e", "fixtures", "__fixtures__", "mock", "mocks", "__mocks__"])
const SKIP_TEST_FILE_RE = /\.(?:test|e2e)\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/i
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
const isSkippedTestDir = (name: string): boolean => SKIP_TEST_DIRS.has(name)
const isSkippedTestFile = (name: string): boolean => SKIP_TEST_FILE_RE.test(name)
const LOCALE_JSON_RE = /(?:^|\/)(?:locales|messages|i18n|translations)\/(?:.+\/)?[^/]+\.json$/i
const NON_UI_LOCALE_DIR_RE = /(?:^|\/)(?:data|fixtures|__fixtures__|mocks|__mocks__)\//i
const UI_ROOT_PREFIX_RE = /^(?:src|app|mobile|web)\//i
const isLocaleJsonFile = (rel: string): boolean => LOCALE_JSON_RE.test(rel) && (!NON_UI_LOCALE_DIR_RE.test(rel) || UI_ROOT_PREFIX_RE.test(rel))
const SPEC_JSON_RE =
  /(?:^|[./-])(?:statechart|layout|view|view-ir|focus|focus-obscured|contrast|reading-flow|aria-live|motion|rtl|algebra|protocol|routes|i18n|timing|plasticity|agent-trace|compliance|critical-fields|postmessage|sanitizer|signals|stream|stream-frames|lenses|cls|clickjacking|headers)\.json$/i
const isScannableFile = (rel: string, name: string, extra: ReadonlySet<string> | undefined): boolean =>
  !SKIP_FILE_RE.test(name) && (SOURCE_EXT_RE.test(name) || extra?.has(extensionOf(name)) === true || isLocaleJsonFile(rel) || SPEC_JSON_RE.test(name))

export interface ScanResult {
  readonly rootDir: string
  readonly files: readonly string[]
  readonly capHit: "max-files" | "max-duration" | "cancelled" | undefined
  readonly singleFile?: boolean
  readonly exclusions: ScanExclusions
}

/** Walk `targetPath` respecting ancestor/nested `.gitignore`, `--max-files`, `--max-duration`, and `AbortSignal`. */
export const scanProjectFiles = (
  targetPath: string,
  options: {
    readonly maxFiles?: number
    readonly maxDurationMs?: number
    readonly signal?: AbortSignal
    readonly ignore?: (file: string) => boolean
    readonly includeTests?: boolean
    /** More lowercase extensions to include, from `requestedExtensions` of the active plugins. */
    readonly extensions?: ReadonlySet<string>
  } = {}
): ScanResult => {
  const abs = resolve(targetPath)
  if (!existsSync(abs)) throw new Error(`Path does not exist: ${targetPath}`)
  const st = statSync(abs)
  const exclusions = emptyExclusions()
  if (st.isFile()) {
    const rootDir = dirname(abs)
    const file = relative(rootDir, abs).replaceAll("\\", "/")
    if (options.ignore?.(file)) exclusions.files.config++
    return { rootDir, files: exclusions.files.config ? [] : [file], capHit: undefined, singleFile: true, exclusions }
  }

  const rootMatchers = [...collectAncestorMatchers(abs), ...parseGitignoreFile(join(abs, ".gitignore"), "")]
  const deadline = options.maxDurationMs !== undefined ? Date.now() + options.maxDurationMs : undefined
  const tracked = indexedPaths(abs, exclusions, deadline)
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

  const visit = (dir: string, relDir: string, matchers: readonly IgnoreMatcher[], isRoot: boolean, trackedOnly = false): void => {
    if (checkCap()) return
    let entries
    try {
      entries = readdirSync(dir, { withFileTypes: true })
    } catch {
      const path = relDir || "."
      exclusions.directories.push({ path, reason: "unreadable" })
      exclusions.readFailures.set(path, "Cannot list the directory. Its contents were not checked.")
      return
    }
    const hasLocalGitignore = !isRoot && entries.some((e) => e.name === ".gitignore" && !e.isDirectory())
    const localMatchers = hasLocalGitignore ? parseLocalMatchers(dir, relDir, matchers) : matchers
    for (const entry of entries) {
      if (checkCap()) return
      const rel = relDir.length === 0 ? entry.name : `${relDir}/${entry.name}`
      if (entry.isDirectory()) {
        const internal = ALWAYS_SKIP_DIRS.has(entry.name) || (entry.name.startsWith(".") && entry.name !== ".github")
        const test = !options.includeTests && isSkippedTestDir(entry.name)
        const ignored = !internal && !test && (trackedOnly || isIgnored(rel, true, localMatchers))
        if (internal || test || (ignored && !tracked(rel))) {
          exclusions.directories.push({ path: rel, reason: internal ? "internal" : test ? "test" : "gitignore" })
          continue
        }
        visit(join(dir, entry.name), rel, localMatchers, false, ignored)
        continue
      }
      if (!entry.isFile()) continue
      if (SKIP_FILE_RE.test(entry.name)) {
        exclusions.files.generated++
        continue
      }
      if (!isScannableFile(rel, entry.name, options.extensions)) continue
      if (!options.includeTests && isSkippedTestFile(entry.name)) {
        exclusions.files.test++
        continue
      }
      if ((trackedOnly || isIgnored(rel, false, localMatchers)) && !tracked(rel)) {
        exclusions.files.gitignore++
        continue
      }
      if (isMinifiedOrEmscriptenPublicAsset(join(dir, entry.name), rel)) {
        exclusions.files.generated++
        continue
      }
      if (options.ignore?.(rel)) {
        exclusions.files.config++
        continue
      }
      if (checkCap()) return
      if (options.maxFiles !== undefined && files.length >= options.maxFiles) {
        capHit = "max-files"
        return
      }
      files.push(rel)
    }
  }

  visit(abs, "", rootMatchers, true)
  files.sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
  return { rootDir: abs, files, capHit, exclusions }
}

const commonAncestorDir = (dirs: readonly string[]): string => {
  const first = dirs[0]
  if (first === undefined) return process.cwd()
  const root = parsePath(first).root
  let prefix = first.split(sep).filter(Boolean)
  for (let i = 1; i < dirs.length; i += 1) {
    const dir = dirs[i]!
    if (parsePath(dir).root !== root) return root
    const parts = dir.split(sep).filter(Boolean)
    let j = 0
    while (j < prefix.length && j < parts.length && prefix[j] === parts[j]) j += 1
    prefix = prefix.slice(0, j)
  }
  return prefix.length === 0 ? root : `${root}${prefix.join(sep)}`
}

/** Return the common base directory for one or more CLI target paths (using parent directory for files). */
export const resolveCommonTargetDir = (targets: readonly string[]): string => {
  const dirs = targets.map((t) => {
    const abs = resolve(t)
    const st = existsSync(abs) ? statSync(abs, { throwIfNoEntry: false }) : undefined
    return st?.isFile() ? dirname(abs) : abs
  })
  return commonAncestorDir(dirs)
}

/** Scan one or more file/directory target paths into a single deduplicated `ScanResult` rooted at their common ancestor. */
export const scanProjectTargets = (targets: readonly string[], options: Parameters<typeof scanProjectFiles>[1] = {}): ScanResult => {
  if (targets.length === 0) return scanProjectFiles(".", options)
  if (targets.length === 1) return scanProjectFiles(targets[0]!, options)
  const resolved = targets.map((t) => {
    const abs = resolve(t)
    if (!existsSync(abs)) throw new Error(`Path does not exist: ${t}`)
    const st = statSync(abs)
    return { abs, dir: st.isFile() ? dirname(abs) : abs }
  })
  const rootDir = commonAncestorDir(resolved.map((r) => r.dir))
  const seen = new Set<string>()
  const exclusions = emptyExclusions()
  const deadline = options.maxDurationMs !== undefined ? Date.now() + options.maxDurationMs : undefined
  let capHit: ScanResult["capHit"]
  const toRootRel = (subRoot: string, rel: string): string => relative(rootDir, resolve(subRoot, rel)).replaceAll("\\", "/")

  for (const item of resolved) {
    if (capHit !== undefined) break
    const remainingMax = options.maxFiles !== undefined ? options.maxFiles - seen.size : undefined
    if (remainingMax !== undefined && remainingMax <= 0) {
      capHit = "max-files"
      break
    }
    const remainingMs = deadline !== undefined ? Math.max(0, deadline - Date.now()) : undefined
    const sub = scanProjectFiles(item.abs, {
      ...options,
      ...(remainingMax !== undefined ? { maxFiles: remainingMax } : {}),
      ...(remainingMs !== undefined ? { maxDurationMs: remainingMs } : {}),
      ...(options.ignore ? { ignore: (rel) => options.ignore!(toRootRel(item.dir, rel)) } : {}),
    })
    for (const rel of sub.files) seen.add(toRootRel(sub.rootDir, rel))
    for (const d of sub.exclusions.directories) exclusions.directories.push({ path: toRootRel(sub.rootDir, d.path), reason: d.reason })
    exclusions.files.gitignore += sub.exclusions.files.gitignore
    exclusions.files.test += sub.exclusions.files.test
    exclusions.files.generated += sub.exclusions.files.generated
    exclusions.files.config += sub.exclusions.files.config
    for (const [path, msg] of sub.exclusions.readFailures) exclusions.readFailures.set(toRootRel(sub.rootDir, path), msg)
    if (sub.capHit !== undefined && capHit === undefined) capHit = sub.capHit
  }
  const files = [...seen].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
  return { rootDir, files, capHit, exclusions }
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
  readonly exists: boolean
}

const HTTP_SERVER_DEPS = ["express", "fastify", "hono", "koa", "elysia", "@nestjs/core", "@hono/node-server", "@trpc/server"] as const
const DB_DEPS = ["prisma", "@prisma/client", "drizzle-orm", "pg", "mysql2", "better-sqlite3", "mongoose", "kysely", "@libsql/client", "typeorm", "sequelize"] as const
const AI_DEPS = ["ai", "@anthropic-ai/sdk", "openai", "@ai-sdk/react"] as const
const ASTRO_CONFIG_FILES = ["astro.config.mjs", "astro.config.ts", "astro.config.js", "astro.config.mts"] as const
const REACT_IMPORT_RE = /(?:from\s+["'](?:react|react-dom)(?:\/[^"']*)?["']|require\(\s*["'](?:react|react-dom)(?:\/[^"']*)?["']\s*\))/
const EXPO_IMPORT_RE =
  /(?:from\s+["'](?:expo-router|expo(?:\/|-)|react-native|@react-native-async-storage)|require\(\s*["'](?:expo-router|expo(?:\/|-)|react-native|@react-native-async-storage))/
const TSX_FILE_RE = /\.(?:tsx|jsx)$/i
const SCRIPT_IMPORT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/i

const readPackageMeta = (rootDir: string): PackageMeta => {
  const pkgPath = join(rootDir, "package.json")
  if (!existsSync(pkgPath)) return { deps: {}, isPrivate: false, exists: false }
  try {
    const p = JSON.parse(readFileSync(pkgPath, "utf8")) as Record<string, unknown>
    const rec = (v: unknown) => v as Record<string, string> | undefined
    return {
      deps: { ...rec(p.peerDependencies), ...rec(p.devDependencies), ...rec(p.dependencies) },
      exports: p.exports,
      types: p.types,
      typings: p.typings,
      main: p.main,
      isPrivate: p.private === true,
      exists: true,
    }
  } catch {
    return { deps: {}, isPrivate: false, exists: true }
  }
}

const SSR_DEPS = ["next", "remix", "@remix-run/react", "nuxt", "@sveltejs/kit"] as const
const APP_FRAMEWORK_DEPS = ["next", "nuxt", "remix", "@remix-run/react", "astro", "expo", "@sveltejs/kit"] as const
const TRACKED_ANCESTOR_DEPS = new Set([
  ...HTTP_SERVER_DEPS,
  ...DB_DEPS,
  ...SSR_DEPS,
  ...APP_FRAMEWORK_DEPS,
  ...AI_DEPS,
  "react",
  "react-dom",
  "vue",
  "svelte",
  "solid-js",
  "@angular/core",
  "effect",
  "react-native",
])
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

const hasExpoImportInFiles = (rootDir: string, files: readonly string[]): boolean =>
  files.some((rel) => SCRIPT_IMPORT_RE.test(rel) && fileMatches(resolve(rootDir, rel), EXPO_IMPORT_RE))

const hasAnyDep = (deps: Record<string, string>, names: readonly string[]): boolean => names.some((n) => n in deps)

const detectHasSsr = (rootDir: string, deps: Record<string, string>): boolean => hasAnyDep(deps, SSR_DEPS) || ("astro" in deps && !isAstroStaticConfig(rootDir))

const hasLibraryPackageFields = (pkg: PackageMeta): boolean =>
  [pkg.exports, pkg.types, pkg.typings].some((v) => v !== undefined) || (typeof pkg.main === "string" && !pkg.isPrivate)

const NESTED_FW_DEPS = ["next", "expo", "react-native", "astro"] as const
const NESTED_SKIP_DIRS = new Set([...ALWAYS_SKIP_DIRS, "dist", "build", "out", "coverage", "fixtures", "e2e", "test", "tests", "__tests__"])

const MAX_NESTED_DEPTH = 2

const readNestedWorkspaceDeps = (rootDir: string): Record<string, string> => {
  const out: Record<string, string> = {}
  const scan = (dir: string, depth: number): void => {
    if (depth > MAX_NESTED_DEPTH) return
    for (const entry of readDirSafe(dir)) {
      if (!entry.isDirectory() || NESTED_SKIP_DIRS.has(entry.name) || entry.name.startsWith(".")) continue
      const sub = join(dir, entry.name)
      const pkg = readPackageMeta(sub)
      for (const name of NESTED_FW_DEPS) if (name in pkg.deps) out[name] = pkg.deps[name]!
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
  let foundLib = false
  for (const entry of readDirSafe(rootDir)) {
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
  const ancestorDeps = readAncestorDeps(rootDir)
  const deps = { ...(pkg.exists ? filterAncestorDepsByImports(rootDir, files, ancestorDeps, pkg.deps, TRACKED_ANCESTOR_DEPS) : ancestorDeps), ...pkg.deps }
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
    [hasAnyDep(fwDeps, ["expo", "react-native"]) || hasExpoImportInFiles(rootDir, files), "expo"],
    ["astro" in fwDeps, "astro"],
    [hasVue, "vue"],
    [hasSvelte, "svelte"],
    [hasSolid, "solid"],
    [hasAngular, "angular"],
    ["effect" in deps, "effect"],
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
      aiBoundary: hasAnyDep(deps, AI_DEPS),
      lintPreset: hasLintPresetMarker(rootDir),
    },
  }
}

/** Build a cached `ProjectSnapshot` from a completed file scan for `runRules` with a per-file size cap. */
export const buildProjectSnapshot = (
  scan: { readonly rootDir: string; readonly files: readonly string[]; readonly exclusions?: ScanExclusions },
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
        } else if (st?.isFile() && st.size > maxBytes) {
          scan.exclusions?.readFailures.set(relPath, `File has ${st.size} bytes. Snapshot limit is ${maxBytes} bytes.`)
        }
      } catch {
        text = undefined
      }
      if (text === undefined && scan.exclusions && !scan.exclusions.readFailures.has(relPath) && scan.files.includes(relPath))
        scan.exclusions.readFailures.set(relPath, "Cannot read the selected file.")
      fileCache.set(relPath, text)
      return text
    },
  }
}

// lemmascript-exempt(io-adapter): Zero-Bun .gitignore-aware file scanner with nested ignores, size caps, max-files, max-duration, and AbortSignal caps.
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs"
import { dirname, join, relative, resolve } from "node:path"
import type { ProjectSnapshot } from "../kernel/types"

const ALWAYS_SKIP_DIRS = new Set([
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
const SOURCE_EXT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs|vue|svelte|css|scss|html?|contract|prisma)$/i
const SKIP_FILE_RE = /\.(?:d\.ts|d\.mts|d\.cts|min\.js|min\.mjs|min\.cjs)$/i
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

const collapseDoubleStars = (pattern: string): string => pattern.replace(/(?:\*\*\/)+/g, "**/").replace(/\*{3,}/g, "**")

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
    const target = m.baseRel.length === 0 ? relPath : m.baseRel.startsWith("..") ? relPath : `${m.baseRel}/${relPath}`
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

  const visit = (dir: string, relDir: string, matchers: readonly IgnoreMatcher[], isRoot: boolean): void => {
    if (capHit !== undefined) return
    if (options.signal?.aborted) {
      capHit = "cancelled"
      return
    }
    if (deadline !== undefined && Date.now() >= deadline) {
      capHit = "max-duration"
      return
    }
    let entries
    try {
      entries = readdirSync(dir, { withFileTypes: true })
    } catch {
      return
    }
    const localMatchers = isRoot ? matchers : entries.some((e) => e.name === ".gitignore" && !e.isDirectory()) ? parseLocalMatchers(dir, relDir, matchers) : matchers
    for (const entry of entries) {
      if (capHit !== undefined) return
      if (options.signal?.aborted) {
        capHit = "cancelled"
        return
      }
      if (deadline !== undefined && Date.now() >= deadline) {
        capHit = "max-duration"
        return
      }
      const rel = relDir.length === 0 ? entry.name : `${relDir}/${entry.name}`
      if (entry.isDirectory()) {
        if (ALWAYS_SKIP_DIRS.has(entry.name)) continue
        if (isIgnored(rel, true, localMatchers)) continue
        visit(join(dir, entry.name), rel, localMatchers, false)
        continue
      }
      if (!entry.isFile()) continue
      if (!isScannableFile(rel, entry.name)) continue
      if (isIgnored(rel, false, localMatchers)) continue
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
  readonly hasReact: boolean
  readonly hasVue?: boolean
  readonly hasSvelte?: boolean
  readonly hasSolid?: boolean
  readonly hasAngular?: boolean
  readonly hasNextjs?: boolean
  readonly hasHttpServer?: boolean
  readonly hasDb?: boolean
  readonly isLibrary?: boolean
  readonly hasExpo: boolean
  readonly hasEffect: boolean
  readonly hasExact: boolean
  readonly hasLintPreset: boolean
  readonly hasI18nCatalog?: boolean
  readonly hasSsr?: boolean
  readonly hasAiBoundary?: boolean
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

const detectIsLibrary = (pkg: PackageMeta): boolean => !hasAnyDep(pkg.deps, APP_FRAMEWORK_DEPS) && hasLibraryPackageFields(pkg)

const hasLintPresetMarker = (rootDir: string): boolean => LINT_CONFIG_FILES.some((f) => fileMatches(join(rootDir, f), /@ontoapp\/screenproof\/eslint/))

const detectHasReact = (rootDir: string, deps: Record<string, string>, files: readonly string[], hasOtherFrontend: boolean): boolean =>
  hasAnyDep(deps, ["react", "react-dom"]) || (!hasOtherFrontend && hasReactImportInFiles(rootDir, files))

/** Return the ordered list of detected framework/runtime names from `ProjectFeatures`. */
export const listDetectedFrameworks = (features: ProjectFeatures): string[] => {
  const flags: ReadonlyArray<readonly [boolean | undefined, string]> = [
    [features.hasReact, "react"],
    [features.hasNextjs, "nextjs"],
    [features.hasExpo, "expo"],
    [features.hasVue, "vue"],
    [features.hasSvelte, "svelte"],
    [features.hasSolid, "solid"],
    [features.hasAngular, "angular"],
    [features.hasEffect, "effect"],
    [features.hasExact, "exact"],
    [features.hasHttpServer, "http-server"],
    [features.hasDb, "db"],
  ]
  return flags.filter(([on]) => on === true).map(([, name]) => name)
}

/** Detect framework and lint preset markers read-only from `package.json` and lint config files. */
export const detectProjectFeatures = (rootDir: string, files: readonly string[] = []): ProjectFeatures => {
  const pkg = readPackageMeta(rootDir)
  const deps = pkg.deps
  const hasVue = "vue" in deps || files.some((f) => /\.vue$/i.test(f))
  const hasSvelte = "svelte" in deps || files.some((f) => /\.svelte$/i.test(f))
  const hasSolid = "solid-js" in deps
  const hasAngular = "@angular/core" in deps
  const hasOtherFrontend = [hasVue, hasSvelte, hasSolid, hasAngular].some(Boolean)
  return {
    hasReact: detectHasReact(rootDir, deps, files, hasOtherFrontend),
    hasVue,
    hasSvelte,
    hasSolid,
    hasAngular,
    hasNextjs: "next" in deps,
    hasHttpServer: hasAnyDep(deps, HTTP_SERVER_DEPS),
    hasDb: hasAnyDep(deps, DB_DEPS),
    isLibrary: detectIsLibrary(pkg),
    hasExpo: hasAnyDep(deps, ["expo", "react-native"]),
    hasEffect: "effect" in deps,
    hasExact: "exact" in deps || existsSync(join(rootDir, "contracts")),
    hasLintPreset: hasLintPresetMarker(rootDir),
    hasI18nCatalog: files.some((f) => isLocaleJsonFile(f)),
    hasSsr: detectHasSsr(rootDir, deps),
    hasAiBoundary: hasAnyDep(deps, ["ai", "@anthropic-ai/sdk", "openai", "@ai-sdk/react"]),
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
    ...features,
    detectedFrameworks: listDetectedFrameworks(features),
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

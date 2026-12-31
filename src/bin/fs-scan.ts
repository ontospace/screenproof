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
const SOURCE_EXT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs|css|scss|html?|contract)$/i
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
  readonly hasExpo: boolean
  readonly hasEffect: boolean
  readonly hasExact: boolean
  readonly hasLintPreset: boolean
  readonly hasI18nCatalog?: boolean
  readonly hasSsr?: boolean
  readonly hasAiBoundary?: boolean
}

/** Detect framework and lint preset markers read-only from `package.json` and lint config files. */
export const detectProjectFeatures = (rootDir: string, files: readonly string[] = []): ProjectFeatures => {
  const pkgPath = join(rootDir, "package.json")
  let deps: Record<string, string> = {}
  if (existsSync(pkgPath)) {
    try {
      const parsed = JSON.parse(readFileSync(pkgPath, "utf8")) as {
        readonly dependencies?: Record<string, string>
        readonly devDependencies?: Record<string, string>
      }
      deps = { ...parsed.dependencies, ...parsed.devDependencies }
    } catch {
      deps = {}
    }
  }
  const hasLintPreset = ["eslint.config.js", "eslint.config.mjs", "eslint.config.ts", "oxlint.config.ts", ".oxlintrc.json"].some((f) => {
    const p = join(rootDir, f)
    if (!existsSync(p)) return false
    try {
      return readFileSync(p, "utf8").includes("@ontoapp/screenproof/eslint")
    } catch {
      return false
    }
  })
  const hasI18nCatalog = files.some((f) => isLocaleJsonFile(f))
  const hasSsr = "next" in deps || "remix" in deps || "@remix-run/react" in deps || "nuxt" in deps || "astro" in deps
  const hasAiBoundary = "ai" in deps || "@anthropic-ai/sdk" in deps || "openai" in deps || "@ai-sdk/react" in deps
  return {
    hasReact: "react" in deps || "react-dom" in deps,
    hasExpo: "expo" in deps || "react-native" in deps,
    hasEffect: "effect" in deps,
    hasExact: "exact" in deps || existsSync(join(rootDir, "contracts")),
    hasLintPreset,
    hasI18nCatalog,
    hasSsr,
    hasAiBoundary,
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
    hasReact: features.hasReact,
    hasEffect: features.hasEffect,
    hasExpo: features.hasExpo,
    hasExact: features.hasExact,
    hasLintPreset: features.hasLintPreset,
    ...(features.hasI18nCatalog !== undefined ? { hasI18nCatalog: features.hasI18nCatalog } : {}),
    ...(features.hasSsr !== undefined ? { hasSsr: features.hasSsr } : {}),
    ...(features.hasAiBoundary !== undefined ? { hasAiBoundary: features.hasAiBoundary } : {}),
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

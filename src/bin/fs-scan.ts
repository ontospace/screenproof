// lemmascript-exempt(io-adapter): Zero-Bun .gitignore-aware file scanner with max-files, max-duration, and AbortSignal caps.
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs"
import { join, relative, resolve } from "node:path"
import type { ProjectSnapshot } from "../kernel/types"

const ALWAYS_SKIP_DIRS = new Set([".git", "node_modules", "dist", ".screenproof-cache", ".lemmascript", ".cache", "coverage"])
const SOURCE_EXT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs|contract|json)$/

interface IgnoreMatcher {
  readonly regex: RegExp
  readonly negated: boolean
  readonly dirOnly: boolean
}

const globToRegex = (pattern: string): RegExp => {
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

const parseGitignore = (rootDir: string): readonly IgnoreMatcher[] => {
  const path = join(rootDir, ".gitignore")
  if (!existsSync(path)) return []
  const raw = readFileSync(path, "utf8")
  const matchers: IgnoreMatcher[] = []
  for (const line of raw.split(/\r?\n/)) {
    const trimmed = line.trim()
    if (trimmed.length === 0 || trimmed.startsWith("#")) continue
    const negated = trimmed.startsWith("!")
    const body = negated ? trimmed.slice(1) : trimmed
    const dirOnly = body.endsWith("/")
    const pat = dirOnly ? body.slice(0, -1) : body
    if (pat.length === 0) continue
    matchers.push({ regex: globToRegex(pat), negated, dirOnly })
  }
  return matchers
}

const isIgnored = (relPath: string, isDir: boolean, matchers: readonly IgnoreMatcher[]): boolean => {
  let ignored = false
  for (const m of matchers) {
    if (m.dirOnly && !isDir) {
      if (m.regex.test(`${relPath}/`) && !m.negated) ignored = true
      continue
    }
    if (m.regex.test(relPath)) ignored = !m.negated
  }
  return ignored
}

export interface ScanResult {
  readonly rootDir: string
  readonly files: readonly string[]
  readonly capHit: "max-files" | "max-duration" | "cancelled" | undefined
}

/** Walk `targetPath` respecting `.gitignore`, `--max-files`, `--max-duration`, and `AbortSignal`. */
export const scanProjectFiles = (targetPath: string, options: { readonly maxFiles?: number; readonly maxDurationMs?: number; readonly signal?: AbortSignal } = {}): ScanResult => {
  const abs = resolve(targetPath)
  if (!existsSync(abs)) throw new Error(`Path does not exist: ${targetPath}`)
  const st = statSync(abs)
  if (st.isFile()) return { rootDir: resolve(abs, ".."), files: [abs], capHit: undefined }

  const matchers = parseGitignore(abs)
  const deadline = options.maxDurationMs !== undefined ? Date.now() + options.maxDurationMs : undefined
  const files: string[] = []
  let capHit: ScanResult["capHit"]

  const visit = (dir: string): void => {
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
      entries = readdirSync(dir, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))
    } catch {
      return
    }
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
      const full = join(dir, entry.name)
      const rel = relative(abs, full).replaceAll("\\", "/")
      if (entry.isDirectory()) {
        if (ALWAYS_SKIP_DIRS.has(entry.name)) continue
        if (isIgnored(rel, true, matchers)) continue
        visit(full)
        continue
      }
      if (!entry.isFile()) continue
      if (!SOURCE_EXT_RE.test(entry.name)) continue
      if (isIgnored(rel, false, matchers)) continue
      if (options.maxFiles !== undefined && files.length >= options.maxFiles) {
        capHit = "max-files"
        return
      }
      files.push(rel)
    }
  }

  visit(abs)
  return { rootDir: abs, files, capHit }
}

export interface ProjectFeatures {
  readonly hasReact: boolean
  readonly hasExpo: boolean
  readonly hasEffect: boolean
  readonly hasExact: boolean
  readonly hasLintPreset: boolean
}

/** Detect framework and lint preset markers read-only from `package.json` and lint config files. */
export const detectProjectFeatures = (rootDir: string): ProjectFeatures => {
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
  return {
    hasReact: "react" in deps || "react-dom" in deps,
    hasExpo: "expo" in deps || "react-native" in deps,
    hasEffect: "effect" in deps,
    hasExact: "exact" in deps || existsSync(join(rootDir, "contracts")),
    hasLintPreset,
  }
}

/** Build a cached `ProjectSnapshot` from a completed file scan for `runRules`. */
export const buildProjectSnapshot = (scan: { readonly rootDir: string; readonly files: readonly string[] }, features: ProjectFeatures): ProjectSnapshot => {
  const fileCache = new Map<string, string | undefined>()
  return {
    rootDir: scan.rootDir,
    files: scan.files,
    hasReact: features.hasReact,
    hasEffect: features.hasEffect,
    hasExpo: features.hasExpo,
    hasExact: features.hasExact,
    hasLintPreset: features.hasLintPreset,
    readFile: (relPath) => {
      if (fileCache.has(relPath)) return fileCache.get(relPath)
      const abs = resolve(scan.rootDir, relPath)
      const text = existsSync(abs) ? readFileSync(abs, "utf8") : undefined
      fileCache.set(relPath, text)
      return text
    },
  }
}

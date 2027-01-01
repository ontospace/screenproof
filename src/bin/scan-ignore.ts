import { existsSync, readFileSync } from "node:fs"
import { dirname, join, relative } from "node:path"
import { collapseDoubleStars } from "../kernel/define"

export interface IgnoreMatcher {
  readonly regex: RegExp
  readonly negated: boolean
  readonly dirOnly: boolean
  readonly baseRel: string
  readonly localPrefix?: string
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

export const parseGitignoreFile = (filePath: string, baseRel: string): readonly IgnoreMatcher[] => {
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

export const collectAncestorMatchers = (scanRoot: string): readonly IgnoreMatcher[] => {
  if (existsSync(join(scanRoot, ".git"))) return []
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

export const isIgnored = (relPath: string, isDir: boolean, matchers: readonly IgnoreMatcher[]): boolean => {
  let ignored = false
  for (const m of matchers) {
    // Do not let an ancestor .gitignore rule that excludes the explicit scan root itself (e.g. `.claude/worktrees/`) wipe out the entire scan.
    if (m.baseRel.length > 0 && !m.baseRel.startsWith("..") && m.regex.test(`${m.baseRel}/`)) continue
    if (m.dirOnly && !isDir) continue
    // Match relative to the directory that owns this ignore file. Do not
    // rewrite the glob regexp: RegExp.source also escapes path separators.
    if (m.localPrefix && !relPath.startsWith(m.localPrefix)) continue
    const target = m.localPrefix ? relPath.slice(m.localPrefix.length) : m.baseRel.length === 0 ? relPath : `${m.baseRel}/${relPath}`
    if (m.regex.test(target)) ignored = !m.negated
  }
  return ignored
}

export const parseLocalMatchers = (dir: string, relDir: string, parent: readonly IgnoreMatcher[]): readonly IgnoreMatcher[] => {
  const local = parseGitignoreFile(join(dir, ".gitignore"), "")
  if (local.length === 0) return parent
  return [...parent, ...local.map((m) => ({ ...m, localPrefix: `${relDir}/` }))]
}

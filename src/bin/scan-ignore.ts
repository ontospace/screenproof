import { existsSync, readFileSync } from "node:fs"
import { dirname, join, relative } from "node:path"
import ignore, { type Ignore } from "ignore"

/** The rules of one .gitignore file, and where its paths start relative to the scan root. */
export interface IgnoreMatcher {
  readonly rules: Ignore
  /** Path from the directory of the file to the scan root. Empty when the file is in the scan. */
  readonly baseRel: string
  /** Path from the scan root to the directory of the file, with a slash at the end. */
  readonly localPrefix?: string
}

// Git compares the exact case on a case-sensitive file system. Use one result on every platform.
const createRules = (): Ignore => ignore({ ignorecase: false })

export const parseGitignoreFile = (filePath: string, baseRel: string): readonly IgnoreMatcher[] => {
  if (!existsSync(filePath)) return []
  let lines: readonly string[]
  try {
    lines = readFileSync(filePath, "utf8").split(/\r?\n/)
  } catch {
    return []
  }
  // Do not let an ancestor .gitignore rule that excludes the explicit scan root itself (e.g. `.claude/worktrees/`) wipe out the entire scan.
  const applies = (line: string): boolean => baseRel.length === 0 || !createRules().add(line).ignores(`${baseRel}/`)
  return [{ rules: createRules().add(lines.filter(applies)), baseRel }]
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
  return dirs.toReversed().flatMap((dir) => parseGitignoreFile(join(dir, ".gitignore"), relative(dir, scanRoot).replaceAll("\\", "/")))
}

/** The last rule that matches decides. Call this from the top down and do not enter an ignored directory. */
export const isIgnored = (relPath: string, isDir: boolean, matchers: readonly IgnoreMatcher[]): boolean => {
  let ignored = false
  for (const { rules, baseRel, localPrefix } of matchers) {
    if (localPrefix !== undefined && !relPath.startsWith(localPrefix)) continue
    const target = localPrefix !== undefined ? relPath.slice(localPrefix.length) : baseRel.length === 0 ? relPath : `${baseRel}/${relPath}`
    // A deeper file included this parent again. Then the rule on the parent does not decide for its entries.
    const parent = dirname(target)
    if (parent !== "." && rules.ignores(`${parent}/`)) continue
    const result = rules.test(isDir ? `${target}/` : target)
    if (result.ignored) ignored = true
    else if (result.unignored) ignored = false
  }
  return ignored
}

export const parseLocalMatchers = (dir: string, relDir: string, parent: readonly IgnoreMatcher[]): readonly IgnoreMatcher[] => [
  ...parent,
  ...parseGitignoreFile(join(dir, ".gitignore"), "").map((matcher) => ({ ...matcher, localPrefix: `${relDir}/` })),
]

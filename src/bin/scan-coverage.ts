import { execFileSync } from "node:child_process"
import { existsSync } from "node:fs"
import { dirname, join } from "node:path"
import type { ReceiptFinding } from "../receipt"

type DirectoryReason = "internal" | "test" | "gitignore" | "unreadable"
export interface ScanExclusions {
  readonly directories: { path: string; reason: DirectoryReason }[]
  readonly files: { gitignore: number; test: number; generated: number; config: number }
  readonly readFailures: Map<string, string>
}
export interface ScanCoverage {
  readonly discoveredFiles: number
  readonly selectedFiles: number
  readonly configExcludedFiles: number
  readonly outsideScopeFiles: number
  readonly skippedDirectories: readonly { path: string; reason: DirectoryReason }[]
  readonly skippedFiles: Omit<ScanExclusions["files"], "config">
  readonly unreadable: string[]
}
export const emptyExclusions = (): ScanExclusions => ({
  directories: [],
  files: { gitignore: 0, test: 0, generated: 0, config: 0 },
  readFailures: new Map(),
})

const hasRepository = (root: string): boolean => {
  let current = root
  while (!existsSync(join(current, ".git"))) {
    const parent = dirname(current)
    if (parent === current) return false
    current = parent
  }
  return true
}

// A checkout may track source under an ignored directory. Query only when
// we have an ignore match. Index ancestors too, so siblings remain excluded.
export const indexedPaths = (root: string, excluded: ScanExclusions, deadline?: number) => {
  let indexed: Set<string> | undefined
  return (rel: string): boolean => {
    if (!indexed) {
      indexed = new Set<string>()
      if (!hasRepository(root)) return false
      try {
        const paths = execFileSync("git", ["-C", root, "ls-files", "--cached", "-z", "--", "."], {
          encoding: "utf8",
          stdio: ["ignore", "pipe", "ignore"],
          maxBuffer: 64 * 1024 * 1024,
          timeout: deadline === undefined ? 10000 : Math.min(10000, Math.max(1, deadline - Date.now())),
        })
        for (const path of paths.split("\0")) {
          if (!path) continue
          indexed.add(path)
          let offset = path.lastIndexOf("/")
          while (offset > 0) {
            const prefix = path.slice(0, offset)
            if (indexed.has(prefix)) break
            indexed.add(prefix)
            offset = prefix.lastIndexOf("/")
          }
        }
      } catch {
        excluded.readFailures.set(".", "Cannot read the Git index to check for tracked files under ignored paths.")
      }
    }
    return indexed.has(rel)
  }
}

export const scanCoverage = (files: readonly string[], exclusions: ScanExclusions, scope?: ReadonlySet<string>): ScanCoverage => {
  const { config, ...skippedFiles } = exclusions.files
  const selectedFiles = scope ? files.reduce((n, file) => (scope.has(file) ? n + 1 : n), 0) : files.length
  return {
    discoveredFiles: files.length + config,
    selectedFiles,
    configExcludedFiles: config,
    outsideScopeFiles: files.length - selectedFiles,
    skippedDirectories: exclusions.directories,
    skippedFiles,
    unreadable: [...exclusions.readFailures.keys()],
  }
}

export const scanFailures = (exclusions: ScanExclusions): ReceiptFinding[] =>
  Array.from(exclusions.readFailures, ([path, message]) => ({
    severity: "inconclusive",
    code: "core/scan-incomplete",
    location: path,
    message,
    meta: { analysisFailure: true },
  }))

import { readdir, readFile, realpath, stat } from "node:fs/promises"
import { join, resolve } from "node:path"
import { getCachedAst, type AstCache, type TsModule } from "../verify/ast-utils"
import { parseContracts } from "../verify/ts-dafny/contracts"
import type { ContractKind } from "../verify/ts-dafny/types"
import { contractDisplayPath, isTypeScriptImplementation, isWithinContractRoot } from "./contracts-targets"

export interface ContractCoverageIssue {
  readonly code: "unlisted-contracts" | "coverage-error" | "coverage-unavailable"
  readonly filePath: string
  readonly message: string
  readonly line?: number
  readonly column?: number
}

const coveredDirectives: ReadonlySet<ContractKind> = new Set(["requires", "ensures", "assert", "invariant", "decreases", "ghost", "verify", "assume", "skip", "extern"])
const ignoredDirectories = new Set([".git", "node_modules"])

/** Read only the requested coverage scope and let TypeScript identify directive-bearing trivia. */
export const checkContractCoverage = async (
  root: string,
  scopes: readonly string[],
  listedFiles: ReadonlySet<string>,
  ts: TsModule,
  astCache: AstCache,
  signal: AbortSignal
): Promise<readonly ContractCoverageIssue[]> => {
  const issues: ContractCoverageIssue[] = []
  const seen = new Set<string>()
  const display = (path: string): string => contractDisplayPath(root, path)
  const coverageError = (path: string, message: string) => issues.push({ code: "coverage-error", filePath: display(path), message })

  const checkFile = async (path: string): Promise<void> => {
    if (signal.aborted || listedFiles.has(path) || seen.has(path)) return
    seen.add(path)
    try {
      const source = await readFile(path, { encoding: "utf8", signal })
      if (!source.includes("//@") && !source.includes("@screenproof-")) return
      const parsed = parseContracts(ts, await getCachedAst(ts, astCache, path, source))
      const marker = parsed.directives.find((directive) => coveredDirectives.has(directive.kind)) ?? parsed.findings[0]
      if (marker !== undefined)
        issues.push({
          code: "unlisted-contracts",
          filePath: display(path),
          line: marker.line,
          column: marker.column,
          message: "Add this annotated TypeScript file to the manifest.",
        })
    } catch (error: unknown) {
      if (!signal.aborted) coverageError(path, `Cannot read coverage file (${(error as NodeJS.ErrnoException).code ?? "read error"}).`)
    }
  }

  const visitDirectory = async (scope: string): Promise<void> => {
    const dirs = [scope]
    for (const dir of dirs) {
      if (signal.aborted) return
      if (seen.has(dir)) continue
      seen.add(dir)
      try {
        const entries = await readdir(dir, { withFileTypes: true })
        for (const entry of entries) {
          if (signal.aborted) return
          const path = join(dir, entry.name)
          if (entry.isDirectory() && !ignoredDirectories.has(entry.name)) dirs.push(path)
          else if (entry.isFile() && isTypeScriptImplementation(entry.name)) await checkFile(path)
          else if (entry.isSymbolicLink() && isTypeScriptImplementation(entry.name)) {
            try {
              const resolved = await realpath(path)
              if (!isWithinContractRoot(root, resolved) || !(await stat(resolved)).isFile() || !isTypeScriptImplementation(resolved)) {
                coverageError(path, "Coverage symlink must resolve to a TypeScript implementation inside the manifest directory.")
              } else await checkFile(resolved)
            } catch {
              coverageError(path, "Cannot resolve coverage symlink.")
            }
          }
        }
      } catch (error: unknown) {
        coverageError(dir, `Cannot list coverage directory (${(error as NodeJS.ErrnoException).code ?? "read error"}).`)
      }
    }
  }

  for (const scope of scopes) {
    if (signal.aborted) break
    const path = resolve(root, scope)
    try {
      const resolved = await realpath(path)
      if (!scope.trim() || !isWithinContractRoot(root, path) || !isWithinContractRoot(root, resolved)) {
        coverageError(path, "Coverage scope must be inside the manifest directory.")
        continue
      }
      const entry = await stat(resolved)
      if (entry.isDirectory()) await visitDirectory(resolved)
      else if (entry.isFile() && isTypeScriptImplementation(resolved)) await checkFile(resolved)
      else coverageError(path, "Coverage scope must be a directory or a TypeScript implementation.")
    } catch (error: unknown) {
      coverageError(path, `Cannot access coverage scope (${(error as NodeJS.ErrnoException).code ?? "access error"}).`)
    }
  }
  return issues.sort((a, b) => a.filePath.localeCompare(b.filePath) || (a.line ?? 0) - (b.line ?? 0))
}

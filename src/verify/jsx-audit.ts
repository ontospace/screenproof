import { CompilerAbortedError, syntaxErrorsOf } from "../lang/ts"
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs"
import { dirname, join, relative, resolve } from "node:path"
import type { SourceFile } from "../lang/ts"
import { getCachedAst, isCodeRel, loadTypeScript, type SharedAstCache } from "./ast-utils"
import { isScriptFile } from "./script-files"
import { DecisionEngine, type DecisionOptions } from "./jsx-audit/decision"
import { gapTouchesSites, makeModel, propagateAuditRoots, SourceExecution } from "./jsx-audit/execution"
import { AuditResults, sourceLocation } from "./jsx-audit/findings"
import { checkBranchBudget, checkModules, detectEntry } from "./jsx-audit/modules"
import { checkElements } from "./jsx-audit/policies"
import { collectSites, hasFactorySeed } from "./jsx-audit/source-index"
import { ELEMENT_RULES, SOURCE_RULES, type AuditEvidence, type AuditIssue } from "./jsx-audit/types"
import { createDataflowProgram, type DataflowFile } from "./ts-dataflow"

export { auditBundleSecurity } from "./jsx-audit/assets"
export type { AuditIssue, BuiltAsset, BundleSecurityReport } from "./jsx-audit/types"

/** Options controlling `auditJsxDirectory`. */
export interface JsxAuditOptions extends DecisionOptions {
  /** Entry file relative to `dir` (auto-detected if omitted). */
  readonly entry?: string
  /** Optional maximum branching AST nodes allowed inside a `.tsx` file (disabled when omitted). */
  readonly maxTsxBranches?: number
  /** Severity for `branch-budget` issues (default `"warning"`). */
  readonly branchBudgetSeverity?: "warning" | "error"
  /** Exact forbidden module specifiers and their package subpaths. */
  readonly forbiddenImports?: readonly string[]
  /** Pre-scanned relative file paths (skips directory walk when provided). */
  readonly files?: readonly string[]
  /** Optional cached reader paired with `files`. */
  readonly readFile?: (relPath: string) => string | undefined
  /** Optional shared AST cache reused across verifiers. */
  readonly astCache?: SharedAstCache
  /** Rules selected by the caller; omitted enables all configured audit rules. */
  readonly enabledRuleIds?: ReadonlySet<string>
  /** Maximum alternatives per source execution step (hard limit 256). */
  readonly maxStates?: number
}

/** Result returned by `auditJsxDirectory`. */
export interface JsxAuditReport extends AuditEvidence {
  readonly ok: boolean
  readonly filesScanned: number
  readonly reachableFiles: readonly string[]
  readonly deadFiles: readonly string[]
  readonly issues: readonly AuditIssue[]
}

const SKIP_DIRS = new Set(["node_modules", "dist", ".git", ".lemmascript", ".screenproof-cache", ".cache", ".next", "build", "out", "coverage", ".turbo"])
const auditable = (file: string): boolean => isScriptFile(file) && isCodeRel(file)
const normalized = (file: string): string => file.replaceAll("\\", "/").replace(/^\.\//, "")

const walkFiles = (root: string, dir: string, out: string[]): void => {
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const current = join(dir, entry.name)
    if (entry.isDirectory()) {
      if (!SKIP_DIRS.has(entry.name)) walkFiles(root, current, out)
    } else {
      const name = normalized(relative(root, current))
      if (auditable(name)) out.push(name)
    }
  }
}

const read = (root: string, file: string, reader: JsxAuditOptions["readFile"]): string | undefined => {
  try {
    return reader ? reader(file) : readFileSync(resolve(root, file), "utf8")
  } catch {
    return undefined
  }
}

const parseErrors = (source: SourceFile) => syntaxErrorsOf(source)

const incompleteFile = (results: AuditResults, options: JsxAuditOptions, file: string, reason: string) => {
  for (const rule of SOURCE_RULES) {
    if ((rule === "branch-budget" && options.maxTsxBranches === undefined) || (rule === "forbidden-import" && !options.forbiddenImports?.length)) continue
    results.inconclusive(rule, { file }, reason)
  }
}

/** Audit emitted element configurations and module edges in a TypeScript or JavaScript source snapshot. */
export const auditJsxDirectory = async (dir: string, options: JsxAuditOptions = {}): Promise<JsxAuditReport> => {
  const abs = resolve(dir)
  const results = new AuditResults(options.enabledRuleIds)
  const empty = { ok: true, filesScanned: 0, reachableFiles: [], deadFiles: [], issues: [], ...results.evidence() }
  if (!options.files && !existsSync(abs)) return empty
  const stat = statSync(abs, { throwIfNoEntry: false })
  const root = stat?.isFile() ? dirname(abs) : abs
  const found: string[] = []
  if (options.files) found.push(...options.files.map(normalized).filter(auditable))
  else if (stat?.isFile()) {
    const single = normalized(relative(root, abs))
    if (auditable(single)) found.push(single)
  } else walkFiles(root, root, found)
  const list = [...new Set(found)].sort()
  const files = new Set(list)
  const ts = await loadTypeScript()
  if (!ts) {
    if (list.length) incompleteFile(results, options, root, "The TypeScript parser is unavailable.")
    return { ...empty, ok: results.ok, filesScanned: list.length, issues: results.issues, ...results.evidence() }
  }
  const entry = options.entry === undefined ? undefined : normalized(relative(root, resolve(root, options.entry)))
  const graphEnabled = results.has("dead-component") && detectEntry(files, entry) !== undefined
  const importsEnabled = graphEnabled || (results.has("forbidden-import") && Boolean(options.forbiddenImports?.length))
  const elementsEnabled = ELEMENT_RULES.some((rule) => results.has(rule))
  const data: DataflowFile[] = []
  const parsed: SourceFile[] = []
  let needsModel = false
  for (const file of list) {
    if (options.signal?.aborted) {
      incompleteFile(results, options, file, "JSX source inspection was cancelled.")
      break
    }
    if (file.startsWith("../") || file.startsWith("/")) {
      incompleteFile(results, options, file, "The audited path is outside the source snapshot.")
      continue
    }
    const code = read(root, file, options.readFile)
    if (code === undefined) {
      incompleteFile(results, options, file, "Cannot read source in the JSX audit snapshot.")
      continue
    }
    const source = await getCachedAst(ts, options.astCache, file, code)
    const error = parseErrors(source)[0]
    if (error) {
      incompleteFile(results, options, file, `Cannot lower malformed source: ${error.text}`)
      continue
    }
    parsed.push(source)
    data.push({ path: file, code })
    if (options.maxTsxBranches !== undefined) checkBranchBudget(ts, source, options.maxTsxBranches, results, options.branchBudgetSeverity ?? "warning")
    if (!needsModel && (elementsEnabled || importsEnabled)) {
      const sites = collectSites(ts, source, false)
      needsModel = (elementsEnabled && (sites.elements.length > 0 || hasFactorySeed(ts, source))) || (importsEnabled && sites.dynamicImports.length > 0)
    }
  }
  const engine = new DecisionEngine(options)
  let model: ReturnType<typeof makeModel> | undefined
  if (needsModel && !options.signal?.aborted) {
    let program: Awaited<ReturnType<typeof createDataflowProgram>> | undefined
    try {
      program = await createDataflowProgram(ts, data, {
        ...(options.signal ? { signal: options.signal } : {}),
        ...(options.astCache ? { astCache: options.astCache } : {}),
      })
    } catch (error) {
      if (!(error instanceof CompilerAbortedError)) throw error
      incompleteFile(results, options, list[0] ?? root, "JSX source inspection was cancelled.")
    }
    if (program !== undefined) {
      const boundSources = list.flatMap((file) => {
        const source = program.getSourceFile(file)
        return source ? [source] : []
      })
      model = makeModel(program, boundSources, files, options, importsEnabled)
      const execution = new SourceExecution(model)
      for (const file of propagateAuditRoots(model, boundSources)) {
        if (options.signal?.aborted) {
          incompleteFile(results, options, sourceLocation(file).file, "JSX source inspection was cancelled.")
          break
        }
        await execution.auditRoot(file)
      }
      if (elementsEnabled) {
        await checkElements(model, engine, results)
        for (const gap of model.observed.gaps) {
          if (!gapTouchesSites(gap, model.candidates)) continue
          if (gap.state && (await engine.decide(gap.state.conditions)).status === "unsat") continue
          for (const rule of ELEMENT_RULES) results.inconclusive(rule, sourceLocation(gap.node), gap.reason)
        }
        if (model.observed.elements.size > 0 || model.observed.gaps.length > 0)
          results.boundary({
            surface: "JSX factory and prop model",
            reason:
              "The model executes module initialization, declared callable entries, and reachable local calls under their modeled input types and React factory semantics. It explores effective own props before mounting and bounds paths, calls, loops, instruction count, and changing shared-state call schedules.",
            mitigation: "Provide the full source snapshot and plain-record component inputs. Verify browser behavior, event scheduling, and external components separately.",
          })
      }
    }
  } else if (needsModel && options.signal?.aborted) {
    incompleteFile(results, options, list[0] ?? root, "JSX source inspection was cancelled.")
  }
  const reachability = await checkModules(ts, parsed, files, model, engine, results, { ...options, ...(entry === undefined ? {} : { entry }) })
  return { ...reachability, ok: results.ok, filesScanned: data.length, issues: results.issues, ...results.evidence() }
}

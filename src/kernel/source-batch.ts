import { sourceIndex, type indexFiles } from "./sources"
import type { AnalysisInput, AnalysisReport, AnalysisRule } from "./analysis"
import type { EngineNeed } from "./types"
import type { RuleCatalogEntry } from "../standard/metadata"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache, type TsModule, type TsSourceFile } from "../verify/ast-utils"

const supported = new Set<string>(["ast", "hir", "view-ir", "smt", "bayleaf", "interval", "model-checker", "dfa", "browser", "native"])
export const ruleInfo = (r: RuleCatalogEntry): AnalysisRule => ({
  ...r,
  needs: r.needs.map((n) => {
    if (n === "chromium") return "browser"
    if (!supported.has(n)) throw new TypeError("Unknown engine for " + r.id + " " + n)
    return n as EngineNeed
  }),
})
export interface SourceBatch extends ReturnType<typeof indexFiles> {
  readonly opts: AnalysisInput
  readonly ts: TsModule
  readonly astCache: SharedAstCache
  readonly getAst: (path: string, code: string) => Promise<TsSourceFile>
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
  readonly coveredRuleIds: Set<string>
}

export type LowerSources = (ctx: SourceBatch) => Promise<void>
export const runSourceBatch = async (opts: AnalysisInput, run: LowerSources): Promise<AnalysisReport> => {
  const ts = await loadTypeScript()
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  const coveredRuleIds = new Set<string>()
  const reports = { findings, proved, trustBoundary, coveredRuleIds }
  const files = sourceIndex(opts)
  if (!ts) {
    for (const code of opts.enabledRuleIds)
      findings.push({ code, location: opts.project.rootDir, severity: "inconclusive", level: "unverified", message: "TypeScript is required to lower project code." })
    return reports
  }
  const astCache = opts.astCache ?? new Map<string, TsSourceFile>()
  const getAst = async (rel: string, code: string) => await getCachedAst(ts, astCache, rel, code)
  for (const path of files.missing) trustBoundary.push({ surface: path, reason: "Source unavailable during lowering.", mitigation: "Provide the source in the project snapshot." })
  await run({ opts, ...files, ...reports, ts, astCache, getAst })
  return reports
}

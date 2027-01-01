import { runCrawlProbe } from "./crawl-probe"
import { runAutoFuzzAudit } from "./fuzz-probe"
import { emptyAnalysis } from "../kernel/analysis"
import { batch, packs } from "./define"

/** Runtime hooks are never invoked on an in-memory snapshot by default. */
export const fuzz = Object.assign(
  batch("fuzz", packs("fuzz"), "runtime", async (opts) => {
    if (!opts.executeMachines) return emptyAnalysis()
    const result = await runAutoFuzzAudit({
      ...opts,
      runs: opts.runs ?? 1000,
      seed: opts.seed ?? 1337,
      twice: opts.twice ?? false,
    })
    return { ...emptyAnalysis(), ...result }
  }),
  { runMachines: runAutoFuzzAudit }
)

export const browser = Object.assign(
  batch("browser", packs("browser"), "browser", async (opts) => {
    if (!opts.browser) return emptyAnalysis()
    const report = await runCrawlProbe(opts.browser)
    if (report.status === "cancelled")
      return {
        ...emptyAnalysis(),
        findings: [...opts.enabledRuleIds].map((code) => ({
          code,
          severity: "inconclusive" as const,
          location: opts.browser?.url ?? opts.project.rootDir,
          message: "Browser run was cancelled.",
        })),
      }
    if (report.status === "completed") return { ...emptyAnalysis(), findings: report.findings, proved: report.proved, trustBoundary: report.trustBoundary }
    return { ...emptyAnalysis(), findings: report.findings, trustBoundary: [{ surface: opts.browser.url, reason: report.reason, mitigation: report.hint }] }
  }),
  { crawl: runCrawlProbe }
)

import type { AriaLivePolicy } from "../../check/aria-live"
import { emptyAnalysis, type AnalysisInput, type AnalysisReport } from "../../kernel/analysis"
import { compilerAnalysis } from "../../kernel/analysis-evidence"
import { sourceIndex } from "../../kernel/sources"
import { computeDigest, mintEngineReceipt, type ReceiptClaim, type ReceiptFinding } from "../../receipt"
import { getCachedAst, lineOf, loadTypeScript, type TsNode } from "../../verify/ast-utils"
import { sharedSourceTree } from "../../verify/deep/react-tree/source-tree"
import { schedules, timerBound, type Budget, type Sample } from "./schedule"

export const liveId = "a11y/aria-live-anti-storm"
const bound =
  "React client mount, one registered event after quiescence and up to " +
  timerBound +
  " scheduled callbacks. Each callback runs at its idle-queue deadline. React batches queued state updates before comparing committed live text."
const incomplete = (location: string, message: string): ReceiptFinding => ({ code: liveId, severity: "inconclusive", location, message, level: "unverified" })

const findingsFor = (sample: Sample) => {
  const { report, trace } = sample
  const diagnostics: ReceiptFinding[] = []
  for (const f of report.findings) {
    const location = trace.sites.get(f.regionId)
    if (!location) continue
    const receipt = mintEngineReceipt({
      ruleId: liveId,
      engine: "model-checker",
      status: "sat",
      projection: "violated",
      queryDigest: computeDigest(JSON.stringify([trace.events, f.code, f.eventIndex])),
      assertionCount: report.checkedEvents,
    })
    diagnostics.push({
      code: liveId,
      location,
      severity: f.severity === "warn" ? "warning" : "error",
      level: "bounded-model-checked",
      receipt,
      message: f.message,
      counterexample: JSON.stringify({
        events: trace.events.slice(0, f.eventIndex + 1),
        input: sample.inputs,
        ...(sample.interaction ? { dispatch: sample.interaction } : {}),
        violation: f.code,
      }),
    })
  }
  return diagnostics
}

const run = async (input: AnalysisInput): Promise<AnalysisReport> => {
  if (!input.enabledRuleIds.has(liveId)) return emptyAnalysis()
  const { codeFiles, tsxFiles } = sourceIndex(input)
  if (!tsxFiles.length) return emptyAnalysis()
  const ts = await loadTypeScript()
  if (!ts) return { ...emptyAnalysis(), findings: [incomplete(input.project.rootDir, "TypeScript is unavailable.")] }
  const candidates = new Set<string>()
  for (const { path, code } of tsxFiles) {
    const sf = await getCachedAst(ts, input.astCache, path, code)
    const visit = (n: TsNode): void => {
      // Only skip projects that cannot supply a live host. The client
      // interpreter resolves props, spreads, roles, visibility and children.
      if (
        (ts.isJsxAttribute(n) && ts.isIdentifier(n.name) && ["aria-live", "role"].includes(n.name.text)) ||
        ts.isJsxSpreadAttribute(n) ||
        (ts.isJsxOpeningElement(n) && ts.isIdentifier(n.tagName) && n.tagName.text === "output")
      ) {
        candidates.add(path + ":" + lineOf(sf, n))
      }
      ts.forEachChild(n, visit)
    }
    visit(sf)
  }
  if (!candidates.size) return emptyAnalysis()
  const finds = new Map<string, ReceiptFinding>()
  const proved: ReceiptClaim[] = []
  const policy: AriaLivePolicy = input.options?.get(liveId) ?? {}
  const gap = (location: string, why: string) => finds.set(location + "?", incomplete(location, why))
  const first = [...candidates][0]!
  const budget: Budget = { left: input.maxStates ?? 12000, deadline: globalThis.performance.now() + (input.timeoutMs ?? 30000), ...(input.signal ? { signal: input.signal } : {}) }
  const summary = new Map<string, { count: number; paths: string[] }>()
  const blocked = new Set<string>()
  const selected = (site: string) => !input.onlyFiles || input.onlyFiles.has(site.slice(0, site.lastIndexOf(":")))
  const report = (): AnalysisReport => {
    const unknown = [...finds.values()].some((f) => f.severity === "inconclusive")
    if (!unknown)
      for (const [location, row] of summary) {
        if (blocked.has(location) || row.count === 0) continue
        const i = location.lastIndexOf(":")
        const receipt = mintEngineReceipt({
          ruleId: liveId,
          engine: "model-checker",
          status: "verified",
          queryDigest: computeDigest(JSON.stringify([location, row.paths, policy])),
          assertionCount: row.count,
        })
        proved.push({
          ruleId: liveId,
          file: location.slice(0, i),
          line: Number(location.slice(i + 1)),
          subject: location,
          level: "bounded-model-checked",
          receipt,
          property: "Live text updates meet the supplied announcement-rate and mount-persistence policy.",
          detail: bound + " Checked " + row.count + " events across " + row.paths.length + " traces.",
        })
      }
    if (!summary.size && !finds.size) return emptyAnalysis()
    return {
      findings: [...finds.values()],
      proved,
      coveredRuleIds: new Set([liveId]),
      trustBoundary: [
        {
          surface: liveId,
          reason: bound,
          mitigation:
            "Supply timestamped traces or a lifecycle automaton for external inputs, scheduler delays or other timing policies. Text changes model announcement requests. Assistive technology controls actual speech.",
        },
      ],
    }
  }
  try {
    const source = await sharedSourceTree(codeFiles, {
      renderEnvironment: "client",
      ...(input.signal ? { signal: input.signal } : {}),
      ...(input.astCache ? { astCache: input.astCache } : {}),
    })
    if (!source) {
      gap(first, "A React source program is unavailable.")
      return report()
    }
    for (const tree of source.paths) {
      if (tree.server) continue
      const origin = source.roots.find((r) => tree.root === r.rt)
      if (!origin) continue
      const result = await schedules(origin, tree, policy, budget)
      for (const why of result.gaps) {
        for (const site of result.sites) if (selected(site)) gap(site, why)
        if (!result.sites.size && why.includes("live-region") && selected(first)) gap(first, why)
      }
      for (const sample of result.samples) {
        const hash = computeDigest(JSON.stringify(sample.trace.events))
        for (const site of new Set(sample.trace.sites.values())) {
          if (!selected(site)) continue
          const row = summary.get(site) ?? { count: 0, paths: [] }
          row.paths.push(hash)
          row.count += sample.report.checkedEvents
          summary.set(site, row)
        }
        for (const f of findingsFor(sample)) {
          if (!selected(f.location)) continue
          blocked.add(f.location)
          const key = f.location + ":" + f.message
          if (!finds.has(key)) finds.set(key, f)
        }
      }
      if (budget.left < 0 || input.signal?.aborted) break
    }
    if (source.incomplete.length && summary.size) gap(first, source.incomplete[0]!.reason)
  } catch (error) {
    gap(first, String(error))
  }
  return report()
}

export const liveAnalysis = compilerAnalysis({ phase: "extract", run })

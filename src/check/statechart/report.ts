// One interpretation of declared temporal properties across plugins, CLI, and source extraction.
import { verifyTemporalProperties } from "./temporal"
import type { Statechart, StatechartFinding, TemporalProperty } from "./types"
import { verifyStatechart } from "./verify"

export type DeclaredChart = Statechart & { readonly properties?: readonly TemporalProperty[] }

export interface ChartIssue {
  readonly severity: StatechartFinding["severity"]
  readonly code: string
  readonly nodeId: string
  readonly message: string
  readonly path?: readonly string[]
  readonly counterexample?: string
}

export const checkDeclaredChart = (chart: DeclaredChart, maxConfigurations?: number) => {
  const options = maxConfigurations !== undefined ? { maxConfigurations } : {}
  const report = verifyStatechart(chart, options)
  const temporal = chart.properties?.length ? verifyTemporalProperties(chart, chart.properties, options) : undefined
  const findings: ChartIssue[] = report.findings.map((f) => ({
    ...f,
    ...(f.path || f.transitionIds ? { counterexample: JSON.stringify({ path: f.path, transitionIds: f.transitionIds }) } : {}),
  }))
  for (const f of temporal?.findings ?? []) {
    if (f.ok) continue
    findings.push({
      code: "temporal-property",
      nodeId: f.propertyId,
      severity: f.reason === "inconclusive" ? "inconclusive" : "error",
      message: f.message,
      ...(f.counterexample ? { counterexample: JSON.stringify({ path: f.counterexample, cycle: f.cycle }) } : {}),
    })
  }
  const inconclusive = report.inconclusive || temporal?.inconclusive === true
  if (inconclusive && !findings.some((f) => f.severity !== "warning")) {
    findings.push({ code: "incomplete", severity: "inconclusive", nodeId: chart.id, message: "The chart or one of its temporal properties was not fully checked." })
  }
  return {
    ...report,
    ...(temporal ? { temporal } : {}),
    findings,
    inconclusive,
    ok: report.ok && !inconclusive && (temporal === undefined || temporal.ok),
  }
}

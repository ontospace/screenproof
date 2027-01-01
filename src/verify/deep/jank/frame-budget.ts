import { computeDigest, type EngineReceipt } from "../../../receipt"
import { loadTypeScript } from "../../ast-utils"
import { runZ3Smt2, type SmtRunResult } from "../../smt"
import {
  DEFAULT_FRAME_COST_MODEL,
  FRAME_TRUST_BOUNDARY,
  type FrameBudgetFinding,
  type FrameBudgetHotspot,
  type FrameBudgetOptions,
  type FrameBudgetReport,
  type FrameCostModel,
} from "./frame-budget-model"
import { breakdown, exactWeights, frameMs, frameQuery, frameTotal, frameTrace, type FramePath, type FramePoint } from "./frame-cost-trace"
import { browserProgram, runBrowserProgram, type BrowserProgram } from "./source-model"

export {
  DEFAULT_FRAME_COST_MODEL,
  type FrameBudgetFinding,
  type FrameBudgetHotspot,
  type FrameBudgetOptions,
  type FrameBudgetReport,
  type FrameCostModel,
} from "./frame-budget-model"

const MAX_ARRAY_LENGTH = 4294967295
const MAX_EXPLICIT_WORK = 160000
type Status = FrameBudgetReport["solverStatus"]
type Weights = ReturnType<typeof exactWeights>

const scheduleStatus = (result: SmtRunResult): string => result.reason ?? result.status
const solverInteger = (model: string | undefined, name: "N" | "path"): number | undefined => {
  const numeral = new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+Real\\s+(\\d+)(?:\\.0+)?\\)`).exec(model ?? "")?.[1]
  return numeral === undefined ? undefined : Number(numeral)
}
const edgeStatus = (status: Status, next: Status): Status => {
  const rank: Record<Status, number> = { unsat: 0, sat: 1, unknown: 2, unavailable: 3, timeout: 4 }
  return rank[next] > rank[status] ? next : status
}

const structuralFinding = (path: FramePath, code: "nested-loop-hot-path" | "sync-blocker-hot-path", file: string, budgetMs: number, items: number): FrameBudgetFinding => {
  const evidence = code === "nested-loop-hot-path" ? path.nested[0] : path.blockers.join(", ")
  const witness = `N=${items}: ${evidence}`
  return {
    code,
    severity: "warning",
    file,
    line: path.line,
    hotspot: path.name,
    budgetMs,
    level: "bounded-model-checked",
    message: `Reachable ${code === "nested-loop-hot-path" ? "nested iteration" : "synchronous work"} in ${path.name}: ${witness}.`,
    witness,
  }
}

const budgetFinding = (path: FramePath, weights: Weights, file: string, budgetMs: number, items: number, exactThreshold: boolean): FrameBudgetFinding => {
  const projectedFrameMs = frameMs(frameTotal(weights, path.counts), weights.scale)
  const costs = breakdown(weights, path.counts)
  const witness = `at N=${items} items, projected frame = ${projectedFrameMs}ms > ${budgetMs}ms (script=${costs.scriptMs}ms, reflow=${costs.reflowMs}ms, paint=${costs.paintMs}ms)`
  return {
    code: "frame-budget-exceeded",
    severity: "error",
    file,
    line: path.line,
    hotspot: path.name,
    budgetMs,
    ...(exactThreshold ? { thresholdN: items } : {}),
    projectedFrameMs,
    breakdown: costs,
    message: `Frame budget exceeded in "${path.name}": ${witness}.`,
    witness,
    level: "smt-proved",
  }
}

/** Lower reachable browser work to exact decimal costs and ask Z3 for a budget violation. */
export const analyzeFrameBudget = async (source: string, fileName = "module.ts", opts: FrameBudgetOptions = {}, shared?: BrowserProgram): Promise<FrameBudgetReport> => {
  const budgetMs = opts.budgetMs ?? (opts.targetFps === 120 ? 8.33 : 16.67)
  const maxItems = opts.maxItems ?? 1000
  const model: FrameCostModel = { ...DEFAULT_FRAME_COST_MODEL, ...opts.costModel }
  const problems = new Set<string>()
  const findings = new Map<string, FrameBudgetFinding>()
  const points = new Map<string, FramePoint[]>()
  const representative = new Map<string, FramePoint>()
  const receipts: EngineReceipt[] = []
  let solverStatus: Status = "unsat"
  let smtQuery: string | undefined
  let thresholdN: number | undefined
  let projectedAtThresholdMs: number | undefined
  if (!Number.isSafeInteger(maxItems) || maxItems < 1 || maxItems > MAX_ARRAY_LENGTH) problems.add("Frame item bound must be a positive JavaScript array length.")
  if (![budgetMs, ...Object.values(model)].every((value) => Number.isFinite(value) && value >= 0))
    problems.add("Frame budget and operation costs must be finite, non-negative numbers.")
  const ts = await loadTypeScript()
  if (!ts) problems.add("TypeScript is unavailable.")
  const weights = problems.size === 0 ? exactWeights(model, budgetMs) : undefined
  if (ts && weights) {
    const input = opts.sourceFile?.text ?? source
    const program = shared ?? browserProgram(ts, [{ path: fileName, code: input }])
    const digest = computeDigest(JSON.stringify([fileName, input, maxItems, model, budgetMs]))
    const earliest = new Map<string, number>()
    const incompleteAt = new Map<string, number>()
    let completeThrough = 0
    let work = 0
    let relevant = false
    for (let items = 1; program.hasHotCandidates && items <= maxItems; items++) {
      if (opts.signal?.aborted === true) {
        problems.add("Analysis was cancelled.")
        solverStatus = "timeout"
        break
      }
      const schedule = runBrowserProgram(program, items, opts.signal)
      const paths = schedule.runs.flatMap((run) => frameTrace(run) ?? [])
      relevant ||= paths.length > 0
      const independent = !schedule.observedCardinality && schedule.issues.length === 0 && paths.every((p) => p.issues.length === 0)
      completeThrough = independent ? maxItems : items
      if (relevant || schedule.issues.length > 0) schedule.issues.forEach((message) => problems.add(message))
      for (const path of paths) {
        path.issues.forEach((message) => problems.add(message))
        if (path.issues.length > 0 && !incompleteAt.has(path.key)) incompleteAt.set(path.key, items)
        if (path.issues.some((reason) => reason.startsWith("Guard depends on an opaque value"))) continue
        if (path.blockers.length > 0 && !findings.has(`blocker:${path.key}`))
          findings.set(`blocker:${path.key}`, structuralFinding(path, "sync-blocker-hot-path", fileName, budgetMs, items))
        if (path.nested.length > 0 && !findings.has(`nested:${path.key}`))
          findings.set(`nested:${path.key}`, structuralFinding(path, "nested-loop-hot-path", fileName, budgetMs, items))
        const earliestN = earliest.get(path.key)
        if (earliestN !== undefined && earliestN < items) continue
        const point = { lower: items, upper: independent || path.itemInvariant ? maxItems : items, path }
        if (!representative.has(path.key) || frameTotal(weights, path.counts) > frameTotal(weights, representative.get(path.key)!.path.counts)) representative.set(path.key, point)
        const pathPoints = points.get(path.key) ?? []
        if (!pathPoints.some((prior) => prior.lower <= items && prior.upper >= items && JSON.stringify(prior.path.counts) === JSON.stringify(path.counts))) pathPoints.push(point)
        points.set(path.key, pathPoints)
        if (frameTotal(weights, path.counts) > weights.budget && earliestN === undefined) earliest.set(path.key, items)
      }
      if (independent) break
      work += schedule.runs.reduce((sum, run) => sum + run.state.steps + run.state.effects.length, 0)
      if (earliest.size > 0 && [...points].every(([id, rows]) => earliest.has(id) || rows.every((row) => row.path.itemInvariant)) && items >= 3) break
      if (work > MAX_EXPLICIT_WORK || items >= MAX_EXPLICIT_WORK) {
        problems.add(`Frame execution work bound reached after N=${items} of ${maxItems} items.`)
        break
      }
    }
    if (completeThrough < maxItems && [...points].some(([id, rows]) => !earliest.has(id) && rows.some((row) => !row.path.itemInvariant)))
      problems.add(`Only N=1 through N=${completeThrough} could be modeled.`)
    const engine = {
      logic: "QF_LRA" as const,
      ruleId: "deep/jank/frame-budget-exceeded",
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
      ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    }
    const checks = await Promise.all(
      [...points].map(async ([key, rows]) => {
        const tentative = earliest.get(key)
        const query = frameQuery(rows, weights, digest, tentative ?? completeThrough)
        const result = await runZ3Smt2(query, engine)
        const prefix =
          result.status === "sat" && tentative !== undefined && tentative > 1 && rows.some((row) => row.lower < tentative)
            ? await runZ3Smt2(frameQuery(rows, weights, digest, tentative - 1), engine)
            : undefined
        return { key, rows, query, result, tentative, prefix }
      })
    )
    for (const { key, rows, query, result, tentative, prefix } of checks) {
      smtQuery ??= query
      solverStatus = edgeStatus(solverStatus, result.status)
      if (result.status === "unsat") {
        if (result.receipt && completeThrough === maxItems && !incompleteAt.has(key)) receipts.push(result.receipt)
        continue
      }
      if (result.status !== "sat") {
        problems.add(`${rows[0]?.path.name ?? fileName}: ${scheduleStatus(result)}.`)
        continue
      }
      const items = solverInteger(result.model, "N")
      const pathId = solverInteger(result.model, "path")
      const row = pathId === undefined ? undefined : rows[pathId]
      if (row === undefined || items === undefined || items < row.lower || items > row.upper || frameTotal(weights, row.path.counts) <= weights.budget) {
        problems.add("Frame counterexample could not be replayed against its operation counts.")
        solverStatus = edgeStatus(solverStatus, "unknown")
        continue
      }
      if (prefix !== undefined && prefix.status !== "unsat") {
        problems.add(`${row.path.name} threshold prefix: ${scheduleStatus(prefix)}.`)
        solverStatus = edgeStatus(solverStatus, prefix.status === "sat" ? "unknown" : prefix.status)
      }
      const exactThreshold = items === tentative && (prefix === undefined || prefix.status === "unsat") && (incompleteAt.get(key) ?? Infinity) > items && problems.size === 0
      const finding = budgetFinding(row.path, weights, fileName, budgetMs, items, exactThreshold)
      findings.set(`budget:${key}`, finding)
      if (exactThreshold && (thresholdN === undefined || items < thresholdN)) {
        thresholdN = items
        projectedAtThresholdMs = finding.projectedFrameMs
        smtQuery = query
      }
    }
  }
  if (opts.signal?.aborted === true) {
    problems.add("Analysis was cancelled.")
    solverStatus = "timeout"
  }
  const hotspots: FrameBudgetHotspot[] = [...representative.values()].map(({ path, lower }) => ({
    kind: path.kind,
    name: path.name,
    line: path.line,
    nestedLoopCount: path.counts.nestedLoopIterationMs,
    reflowConst: path.counts.layoutReflowMs,
    reflowLinear: 0,
    blockerTerms: path.blockers,
    baseMs: model.baseScriptMs,
    linearMsPerItem: 0,
    quadMsPerItemSq: 0,
    traceAtItems: lower,
    tracedFrameMs: frameMs(frameTotal(weights!, path.counts), weights!.scale),
  }))
  if (problems.size > 0 && (solverStatus === "unsat" || solverStatus === "sat")) solverStatus = "unknown"
  const items = [...findings.values()]
  return {
    ok: items.every((f) => f.severity !== "error"),
    file: fileName,
    budgetMs,
    maxItems,
    proofLevel: problems.size === 0 && checksRan(hotspots, solverStatus) ? "smt-proved" : "property-checked",
    solverStatus,
    ...(thresholdN !== undefined ? { thresholdN } : {}),
    ...(projectedAtThresholdMs !== undefined ? { projectedAtThresholdMs } : {}),
    ...(smtQuery ? { smtQuery } : {}),
    hotspots,
    findings: items,
    receipts,
    trustBoundary: hotspots.length > 0 ? FRAME_TRUST_BOUNDARY : [],
    ...(problems.size > 0 ? { incomplete: [...problems] } : {}),
  }
}
const checksRan = (hotspots: readonly FrameBudgetHotspot[], status: Status): boolean => hotspots.length > 0 && (status === "sat" || status === "unsat")

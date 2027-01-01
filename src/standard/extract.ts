import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import { locales } from "./locales"
export { locales }
import { verifyRouteTable } from "../check/routing/index"
import { computeDigest, mintEngineReceipt } from "../receipt"
import { checkDeclaredChart } from "../check/statechart/report"
import { verifySseAbortFsm } from "../check/stream/index"
import { verifyTimedAutomaton } from "../check/timing/index"
import { extractReducers, extractTiming } from "../extract/index"
import { shouldIncludeFile as inScope } from "../verify/formal-ts-pass"
import { rules, sourceBatch } from "./define"
import { routesOf } from "./routing"
export const statecharts = sourceBatch("statecharts", rules("core/statechart"), "extract", async (ctx) => {
  const { opts, ts, getAst, codeFiles, findings, proved, coveredRuleIds } = ctx
  const { enabledRuleIds, onlyFiles } = opts
  const maxStates = opts.maxStates ?? 50_000
  // 1. Reducers / XState -> Statechart + CTL/LTL
  if (enabledRuleIds.has("core/statechart")) {
    for (const f of codeFiles) {
      if (!inScope(f.path, onlyFiles)) continue
      const charts = await extractReducers({ source: f.code, filePath: f.path, ts, sourceFile: await getAst(f.path, f.code) })
      for (const ec of charts) {
        coveredRuleIds.add("core/statechart")
        const report = checkDeclaredChart(ec.chart, maxStates)
        // A source chart and a declared JSON chart can have opposite
        // results. Only claim the particular model that completed.
        if (report.ok && !report.inconclusive && report.configurationCount > 0) {
          const queryDigest = computeDigest(JSON.stringify([ec, maxStates, f.code]))
          proved.push({
            ruleId: "core/statechart",
            subject: `statechart:${ec.name} (${ec.file}:${ec.line})`,
            file: ec.file,
            line: ec.line,
            property: "Auto-extracted statechart reachability and transition checks",
            level: "model-checked",
            detail: `Checked ${report.configurationCount} reachable configuration(s) of the extracted ${ec.source} model with a cap of ${maxStates}.`,
            receipt: mintEngineReceipt({ ruleId: "core/statechart", engine: "model-checker", status: "checked", queryDigest, assertionCount: report.configurationCount }),
          })
        }
        for (const sf of report.findings) {
          findings.push({
            severity: sf.severity,
            ...(sf.counterexample ? { counterexample: sf.counterexample } : {}),
            code: "core/statechart",
            location: `${ec.file}:${ec.line}`,
            message: `${ec.name}: ${sf.message}`,
            level: sf.severity === "inconclusive" || report.configurationCount === 0 ? "unverified" : "model-checked",
          })
        }
      }
    }
  }
})

export const routes = sourceBatch("routes", rules("core/routing"), "extract", async (ctx) => {
  const { opts, codeFiles, findings, proved, coveredRuleIds } = ctx
  const { enabledRuleIds } = opts
  // 2. React Router / Next.js / Expo Router -> RouteTable
  if (enabledRuleIds.has("core/routing") && codeFiles.length > 0) {
    const res = await routesOf(ctx)
    if (res.routeTable.routes.length > 0) {
      coveredRuleIds.add("core/routing")
      const report = verifyRouteTable(res.routeTable)
      for (const rf of report.findings) {
        findings.push({
          severity: rf.severity === "error" ? "error" : "warning",
          code: "core/routing",
          location: rf.routeId,
          message: rf.message,
          level: "static-ir-proved",
        })
      }
      if (report.ok) {
        proved.push({
          subject: "core/routing",
          property: `Route table uniqueness & reachability (${res.routeTable.routes.length} routes)`,
          level: "static-ir-proved",
          detail: "Extracted via src/extract/routes.",
        })
      }
    }
  }
})

export const timers = sourceBatch("timers", rules("core/timing-dbm", "core/streaming-crash-free"), "extract", async (ctx) => {
  const { opts, ts, getAst, codeFiles, findings, coveredRuleIds } = ctx
  const { enabledRuleIds, onlyFiles } = opts
  const maxZones = opts.maxZones ?? 10_000
  // 5. Timers / AbortController -> DBM & SSE FSM
  const needTiming = enabledRuleIds.has("core/timing-dbm")
  const needSse = enabledRuleIds.has("core/streaming-crash-free")
  if (needTiming || needSse) {
    let timingCount = 0
    let sseCount = 0
    for (const f of codeFiles) {
      if (!inScope(f.path, onlyFiles)) continue
      const matchTimer = needTiming
      const matchSse = needSse
      const res = await extractTiming({ source: f.code, filePath: f.path, ts, sourceFile: await getAst(f.path, f.code) })
      if (matchTimer) {
        for (const ta of res.automata) {
          timingCount += 1
          const report = verifyTimedAutomaton(ta.automaton, ta.properties, { maxZones })
          for (const tf of report.findings) {
            findings.push({
              severity: tf.severity,
              ...(tf.counterexample
                ? {
                    counterexample: JSON.stringify({
                      path: tf.counterexample,
                      steps: tf.counterexampleTransitions,
                      clocks: tf.clockWitness,
                      cycle: tf.cycle,
                      cycleSteps: tf.cycleTransitions,
                    }),
                  }
                : {}),
              code: "core/timing-dbm",
              location: `${ta.file}:${ta.line}`,
              message: tf.message,
              level: tf.severity === "inconclusive" || report.zoneCount === 0 ? "unverified" : "model-checked",
            })
          }
        }
      }
      if (matchSse) {
        for (const sse of res.sseFsms) {
          sseCount += 1
          const report = verifySseAbortFsm(sse.spec)
          for (const sf of report.findings) {
            findings.push({
              severity: sf.severity === "error" ? "error" : "warning",
              code: "core/streaming-crash-free",
              location: `${sse.file}:${sse.line}`,
              message: sf.message,
              level: "model-checked",
            })
          }
        }
      }
    }
    if (timingCount > 0) coveredRuleIds.add("core/timing-dbm")
    if (sseCount > 0) coveredRuleIds.add("core/streaming-crash-free")
  }
})

// Reuse executable portable analyses, including their option schemas and
// applicability predicates. Assembly groups shared instances once per phase.
export const EXTRACT_PLUGINS = [
  statecharts,
  routes,
  locales,
  timers,
  ...ALL_BUILTIN_PLUGINS.flatMap((plugin) => {
    const rules = plugin.rules.filter((rule) => rule.analysis?.phase === "extract")
    return rules.length ? [{ ...plugin, rules }] : []
  }),
]

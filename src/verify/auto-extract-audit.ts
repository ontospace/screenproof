// lemmascript-exempt(io-adapter): Wires all 7 src/extract/* real-code auto-extractors into Screenproof's formal check engines.
import { checkContrast } from "../check/color/index"
import { verifyFocusGraph } from "../check/focus/index"
import { verifyI18nCatalogs } from "../check/i18n/index"
import { checkFocusNotObscured } from "../check/layout/index"
import { analyzeMotionFlash } from "../check/motion/index"
import { verifyRouteTable } from "../check/routing/index"
import { verifyStatechart, verifyTemporalProperties } from "../check/statechart/index"
import { verifySseAbortFsm } from "../check/stream/index"
import { verifyTimedAutomaton } from "../check/timing/index"
import { verifyEffectUi } from "../effect/index"
import {
  buildI18nVerifyInput,
  extractCssBundle,
  extractEffectUi,
  extractFocusGraphs,
  extractI18nCallSites,
  extractI18nCatalogs,
  extractReducers,
  extractRoutes,
  extractTiming,
} from "../extract/index"
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding } from "../receipt"
import type { FormalAuditResult } from "./formal-verifiers"
import { loadTypeScript } from "./hir"

export interface AutoExtractAuditOptions {
  readonly project: ProjectSnapshot
  readonly enabledRuleIds: ReadonlySet<string>
  readonly maxStates?: number
  readonly maxZones?: number
  readonly onlyFiles?: ReadonlySet<string>
  readonly astCache?: Map<string, import("typescript").SourceFile>
}

const isCodeRel = (f: string): boolean => /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(f) && !/\.(?:test|spec)\.[cm]?[jt]sx?$/.test(f)
const isTsxRel = (f: string): boolean => /\.(?:tsx|jsx)$/.test(f) && !/\.(?:test|spec)\.[jt]sx$/.test(f)
const isCssRel = (f: string): boolean => /\.css$/i.test(f)
const isLocaleJsonRel = (f: string): boolean => /(?:^|\/)(?:locales|messages|i18n)\/[^/]+\.json$/i.test(f)

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

/** Extract formal models directly from TS/TSX/CSS/locale files and verify them with Screenproof's check engines. */
export const runAutoExtractAudit = async (opts: AutoExtractAuditOptions): Promise<FormalAuditResult> => {
  const { project, enabledRuleIds, onlyFiles } = opts
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const ts = await loadTypeScript()
  const maxStates = opts.maxStates ?? 50_000
  const maxZones = opts.maxZones ?? 10_000

  const codeFiles: { path: string; code: string }[] = []
  const tsxFiles: { path: string; code: string }[] = []
  const cssFiles: { path: string; content: string }[] = []
  const localeFiles: { path: string; content: string }[] = []
  const astCache = opts.astCache ?? new Map<string, import("typescript").SourceFile>()

  for (const rel of project.files) {
    if (isCssRel(rel)) {
      const content = project.readFile(rel)
      if (content !== undefined) cssFiles.push({ path: rel, content })
      continue
    }
    if (isLocaleJsonRel(rel)) {
      const content = project.readFile(rel)
      if (content !== undefined) localeFiles.push({ path: rel, content })
      continue
    }
    if (isCodeRel(rel)) {
      const code = project.readFile(rel)
      if (code === undefined) continue
      codeFiles.push({ path: rel, code })
      if (isTsxRel(rel)) tsxFiles.push({ path: rel, code })
    }
  }

  const getAst = (rel: string, code: string): import("typescript").SourceFile | undefined => {
    if (ts === undefined) return undefined
    const hit = astCache.get(rel)
    if (hit !== undefined) return hit
    const kind = rel.endsWith(".tsx") || rel.endsWith(".jsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS
    const sf = ts.createSourceFile(rel, code, ts.ScriptTarget.ES2024, true, kind)
    astCache.set(rel, sf)
    return sf
  }

  // 1. Reducers / XState -> Statechart + CTL/LTL
  if (enabledRuleIds.has("core/statechart") && ts !== undefined) {
    let extractedCount = 0
    for (const f of codeFiles) {
      if (!inScope(f.path, onlyFiles)) continue
      if (!f.code.includes("useReducer") && !f.code.includes("createMachine") && !f.code.includes("Machine(")) continue
      const charts = await extractReducers({ source: f.code, filePath: f.path, ts, sourceFile: getAst(f.path, f.code) })
      for (const ec of charts) {
        extractedCount += 1
        const report = verifyStatechart(ec.chart, { maxConfigurations: maxStates })
        for (const sf of report.findings) {
          findings.push({
            severity: sf.severity === "error" ? "error" : "warning",
            code: "core/statechart",
            location: `${ec.file}:${ec.line}`,
            message: `${ec.name}: ${sf.message}`,
            level: "model-checked",
          })
        }
        const tempProps = (ec.chart as { readonly properties?: readonly import("../check/statechart/index").TemporalProperty[] }).properties
        if (tempProps !== undefined && tempProps.length > 0) {
          const tReport = verifyTemporalProperties(ec.chart, tempProps, { maxConfigurations: maxStates })
          for (const tf of tReport.findings) {
            findings.push({
              severity: "error",
              code: "core/statechart",
              location: `${ec.file}:${ec.line}`,
              message: `${ec.name}: ${tf.message}`,
              level: "model-checked",
            })
          }
        }
      }
    }
    if (extractedCount > 0) {
      coveredRuleIds.add("core/statechart")
      if (!findings.some((d) => d.code === "core/statechart" && d.severity === "error")) {
        proved.push({
          subject: "core/statechart",
          property: `Auto-extracted statecharts (${extractedCount})`,
          level: "model-checked",
          detail: "Verified via src/extract/reducers.",
        })
      }
    }
  }

  // 2. React Router / Next.js / Expo Router -> RouteTable
  if (enabledRuleIds.has("core/routing") && codeFiles.length > 0) {
    const astInputs =
      ts !== undefined
        ? codeFiles
            .filter((f) => f.code.includes("createBrowserRouter") || f.code.includes("<Route") || f.code.includes("createHashRouter"))
            .map((f) => ({ source: f.code, filePath: f.path, sourceFile: getAst(f.path, f.code) }))
        : []
    const res = await extractRoutes({
      filePaths: project.files,
      files: astInputs,
      ...(ts !== undefined ? { ts } : {}),
    })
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

  // 3. CSS custom props, contrast intervals, keyframes, focus clearance
  if (cssFiles.length > 0 && (enabledRuleIds.has("a11y/contrast") || enabledRuleIds.has("a11y/motion-flash") || enabledRuleIds.has("a11y/focus-not-obscured"))) {
    const bundle = extractCssBundle(cssFiles.map((f) => ({ filePath: f.path, source: f.content })))
    let contrastCount = 0
    let motionCount = 0
    let focusCount = 0
    for (const item of bundle) {
      const firstFile = cssFiles[0]?.path ?? "styles.css"
      if (enabledRuleIds.has("a11y/contrast")) {
        for (const c of item.contrastChecks) {
          contrastCount += 1
          const res = checkContrast(c)
          for (const d of res.diagnostics) {
            findings.push({
              severity: d.severity === "warn" ? "warning" : d.severity === "off" ? "warning" : d.severity,
              code: "a11y/contrast",
              location: c.id || firstFile,
              message: d.message,
              level: "interval-proved",
            })
          }
        }
      }
      if (enabledRuleIds.has("a11y/motion-flash")) {
        for (const m of item.motionChecks) {
          motionCount += 1
          const res = analyzeMotionFlash(m)
          for (const d of res.diagnostics) {
            findings.push({
              severity: d.severity === "warn" ? "warning" : d.severity === "off" ? "warning" : d.severity,
              code: "a11y/motion-flash",
              location: `${m.name}`,
              message: d.message,
              level: "static-ir-proved",
            })
          }
        }
      }
      if (enabledRuleIds.has("a11y/focus-not-obscured")) {
        for (const spec of item.focusObscuredSpecs) {
          focusCount += 1
          const res = checkFocusNotObscured(spec)
          for (const d of res.diagnostics) {
            findings.push({
              severity: d.severity === "warn" ? "warning" : d.severity === "off" ? "warning" : d.severity,
              code: "a11y/focus-not-obscured",
              location: `${firstFile}:${d.location}`,
              message: d.message,
              level: "interval-proved",
            })
          }
        }
      }
    }
    if (contrastCount > 0) {
      coveredRuleIds.add("a11y/contrast")
      if (!findings.some((d) => d.code === "a11y/contrast"))
        proved.push({ subject: "a11y/contrast", property: `Outward-rounded interval contrast (${contrastCount} pair(s))`, level: "interval-proved", detail: "Extracted from CSS." })
    }
    if (motionCount > 0) {
      coveredRuleIds.add("a11y/motion-flash")
      if (!findings.some((d) => d.code === "a11y/motion-flash"))
        proved.push({
          subject: "a11y/motion-flash",
          property: `Motion flash & reduced-motion (${motionCount} animation(s))`,
          level: "static-ir-proved",
          detail: "Extracted from CSS.",
        })
    }
    if (focusCount > 0) {
      coveredRuleIds.add("a11y/focus-not-obscured")
      if (!findings.some((d) => d.code === "a11y/focus-not-obscured"))
        proved.push({ subject: "a11y/focus-not-obscured", property: `Sticky/fixed clearance (${focusCount} spec(s))`, level: "interval-proved", detail: "Extracted from CSS." })
    }
  }

  // 4. i18n locale catalogs + t("key") call sites
  if (enabledRuleIds.has("core/i18n-cldr") && localeFiles.length > 0) {
    const catResult = extractI18nCatalogs(localeFiles.map((f) => ({ filePath: f.path, content: f.content })))
    const callSites = []
    if (ts !== undefined) {
      for (const f of codeFiles) {
        if (!f.code.includes("t(") && !f.code.includes("formatMessage(")) continue
        callSites.push(...(await extractI18nCallSites({ source: f.code, filePath: f.path, ts, sourceFile: getAst(f.path, f.code) })))
      }
    }
    const localeCount = Object.keys(catResult.catalogs).length
    if (localeCount > 0) {
      coveredRuleIds.add("core/i18n-cldr")
      const input = buildI18nVerifyInput(catResult, callSites)
      const report = verifyI18nCatalogs(input)
      for (const i18nF of report.findings) {
        findings.push({
          severity: i18nF.severity === "error" ? "error" : "warning",
          code: "core/i18n-cldr",
          location: `${i18nF.locale}:${i18nF.key}`,
          message: i18nF.message,
          level: "static-ir-proved",
        })
      }
      if (report.ok) {
        proved.push({
          subject: "core/i18n-cldr",
          property: `i18n parity & CLDR plurals (${localeCount} locale(s))`,
          level: "static-ir-proved",
          detail: "Extracted via src/extract/i18n.",
        })
      }
    }
  }

  // 5. Timers / AbortController -> DBM & SSE FSM
  if ((enabledRuleIds.has("core/timing-dbm") || enabledRuleIds.has("core/streaming-crash-free")) && ts !== undefined) {
    let timingCount = 0
    let sseCount = 0
    for (const f of codeFiles) {
      if (!inScope(f.path, onlyFiles)) continue
      if (!f.code.includes("setTimeout") && !f.code.includes("setInterval") && !f.code.includes("AbortController") && !f.code.includes("EventSource")) continue
      const res = await extractTiming({ source: f.code, filePath: f.path, ts, sourceFile: getAst(f.path, f.code) })
      if (enabledRuleIds.has("core/timing-dbm")) {
        for (const ta of res.automata) {
          timingCount += 1
          const report = verifyTimedAutomaton(ta.automaton, ta.properties, { maxZones })
          for (const tf of report.findings) {
            findings.push({
              severity: tf.severity === "error" ? "error" : "warning",
              code: "core/timing-dbm",
              location: `${ta.file}:${ta.line}`,
              message: tf.message,
              level: "model-checked",
            })
          }
        }
      }
      if (enabledRuleIds.has("core/streaming-crash-free")) {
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

  // 6. Modal / dialog focus graphs -> Tarjan SCC trap check
  if (enabledRuleIds.has("core/focus-trap") && ts !== undefined) {
    let fgCount = 0
    for (const f of tsxFiles) {
      if (!inScope(f.path, onlyFiles)) continue
      if (
        !f.code.includes("dialog") &&
        !f.code.includes("Dialog") &&
        !f.code.includes("Modal") &&
        !f.code.includes("aria-modal") &&
        !f.code.includes("Drawer") &&
        !f.code.includes("Sheet")
      )
        continue
      const graphs = await extractFocusGraphs({ source: f.code, filePath: f.path, ts, sourceFile: getAst(f.path, f.code) })
      for (const fg of graphs) {
        fgCount += 1
        const report = verifyFocusGraph(fg.graph)
        for (const ff of report.findings) {
          findings.push({
            severity: ff.severity === "error" ? "error" : "warning",
            code: "core/focus-trap",
            location: `${fg.file}:${fg.line}`,
            message: ff.message,
            level: "model-checked",
          })
        }
      }
    }
    if (fgCount > 0) coveredRuleIds.add("core/focus-trap")
  }

  // 7. Effect UI extraction & verification
  if (project.hasEffect === true && ts !== undefined) {
    let effCount = 0
    for (const f of codeFiles) {
      if (!inScope(f.path, onlyFiles)) continue
      if (!f.code.includes('"effect') && !f.code.includes("'effect") && !f.code.includes("@effect/")) continue
      const extracted = await extractEffectUi({ source: f.code, filePath: f.path, ts, sourceFile: getAst(f.path, f.code) })
      if (extracted.spec === undefined && extracted.hazards.length === 0) continue
      effCount += 1
      for (const h of extracted.hazards) {
        findings.push({ severity: "warning", code: `effect/${h.code}`, location: `${h.file}:${h.line}`, message: h.message, level: "static-ir-proved" })
      }
      if (extracted.spec !== undefined) {
        const report = verifyEffectUi(extracted.spec)
        for (const ef of report.diagnostics) {
          findings.push({
            severity: ef.severity === "warn" ? "warning" : ef.severity === "off" ? "warning" : ef.severity,
            code: ef.ruleId,
            location: `${f.path}:${ef.location}`,
            message: ef.message,
            level: ef.proofLevel,
          })
        }
      }
    }
    if (effCount > 0 && !findings.some((d) => d.code.startsWith("effect/") && d.severity === "error")) {
      proved.push({ subject: "effect/ui", property: `Effect UI verification (${effCount} file(s))`, level: "model-checked", detail: "Extracted via src/extract/effect-ui." })
    }
  }

  return { findings, proved, trustBoundary: [], coveredRuleIds }
}

import { compilerAnalysis } from "../kernel/analysis-evidence"
// Built-in corePlugin pack (category correctness, preset recommended) covering P1-P10 and platform rules.
import { type AlgebraLawSuite } from "../check/algebra/index"
import { type FocusGraph } from "../check/focus/index"
import { type I18nVerifyInput } from "../check/i18n/index"
import { I18N_RULE_ID } from "../check/i18n/types"
import { detectLocaleFromPath } from "../extract/i18n-catalogs"
import { lConst, type LayoutBox, type LinearExpr, type LinearVar, type LinearConstraint } from "../check/layout/index"
import { type SessionRole } from "../check/protocol/index"
import { type RouteTable } from "../check/routing/index"
import type { Statechart } from "../check/statechart/index"
import { type DeclaredChart } from "../check/statechart/report"
import { modelSeverity } from "./evidence"
import { type TimedAutomaton, type TimingProperty } from "../check/timing/index"
import { type ViewSoundnessSpec } from "../check/view/index"
import { runFocusAnalysis } from "../extract/focus/batch"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { corePlatformRules } from "./core-platform"
import { hasAnyFile, isTsxFile, makeDiag, readMatchingJson } from "./shared"

const statechartRule = defineRule({
  id: "core/statechart",
  title: "P1 statechart reachability, determinism, and dead-end freedom",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "finite expanded statechart configurations",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /statechart\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<DeclaredChart>(ctx, /statechart\.json$/i, out)) {
      const { result: report, receipt } = ctx.check.statechart(data)
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: path + ":" + f.nodeId,
            message: f.message,
            proofLevel: receipt.assertionCount < 1 || f.severity === "inconclusive" ? "unverified" : "model-checked",
            severity: modelSeverity(f.severity),
            receipt,
            counterexample: f.counterexample,
          })
        )
      }
    }
    return out
  },
})

const toExpr = (v: number | LinearExpr): LinearExpr => (typeof v === "number" ? lConst(v) : v)

const layoutOverlapRule = defineRule({
  id: "core/layout-overlap",
  title: "P2 layout non-overlap and containment",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "declarative layout box specifications",
  needs: ["smt", "interval"],
  appliesTo: (p) => hasAnyFile(p, (f) => /layout\.json$/i.test(f)),
  run: async (ctx) => {
    type RawBox = Omit<LayoutBox, "x" | "y" | "width" | "height"> & {
      readonly x: number | LinearExpr
      readonly y: number | LinearExpr
      readonly width: number | LinearExpr
      readonly height: number | LinearExpr
    }
    const out: RuleDiagnostic[] = []
    const specs = await readMatchingJson<{
      readonly boxes?: readonly RawBox[]
      readonly variables?: readonly LinearVar[]
      readonly extraConstraints?: readonly LinearConstraint[]
      readonly viewport?: { readonly minWidth: number; readonly maxWidth: number; readonly minHeight?: number; readonly maxHeight?: number }
    }>(ctx, /layout\.json$/i, out)
    for (const { path, data } of specs) {
      if (!Array.isArray(data.boxes) || data.boxes.length === 0) continue
      const boxes: LayoutBox[] = data.boxes.map((b) => ({
        ...b,
        x: toExpr(b.x),
        y: toExpr(b.y),
        width: toExpr(b.width),
        height: toExpr(b.height),
      }))
      const { result, receipt } = ctx.check.geometry({ ...data, name: path, boxes, viewport: data.viewport ?? { minWidth: 320, maxWidth: 1920 } })
      for (const d of result.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: path + ":" + d.location, receipt })
    }
    return out
  },
})

const viewSoundnessRule = defineRule({
  id: "core/view-soundness",
  title: "P3 ViewIR state-coverage and soundness",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "declarative ViewIR specifications",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /view(?:-ir)?\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<ViewSoundnessSpec>(ctx, /view(?:-ir)?\.json$/i, out)) {
      const { result, receipt } = ctx.check.view(data)
      for (const d of result.diagnostics) out.push({ ...d, receipt, ruleId: ctx.ruleId, location: `${path}:${d.location}` })
    }
    return out
  },
})

const focusTrapRule = defineRule({
  id: "core/focus-trap",
  title: "P4/P16a focus graph trap and Focus-Cliff freedom",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "explicit focus graphs and modal/tab flows",
  needs: ["model-checker"],
  analysis: compilerAnalysis({ phase: "extract", run: runFocusAnalysis }),
  explicitModels: true,
  appliesTo: (p) => hasAnyFile(p, (f) => /focus\.json$/i.test(f)) || hasAnyFile(p, isTsxFile),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<FocusGraph>(ctx, /focus\.json$/i, out)) {
      const { result: report, receipt } = ctx.check.focus(data)
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: `${path}:${f.nodeId ?? f.code}`,
            message: f.message,
            proofLevel: f.severity === "inconclusive" ? "unverified" : "model-checked",
            severity: modelSeverity(f.severity),
            counterexample: f.trace ? JSON.stringify(f.trace) : f.path || f.scc ? JSON.stringify({ path: f.path, scc: f.scc }) : undefined,
            receipt,
          })
        )
      }
    }
    return out
  },
})

const algebraLawsRule = defineRule({
  id: "core/algebra-laws",
  title: "P5 algebraic laws (idempotence, undo/redo, CRDT, collection, currency)",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "property-checked",
  trustBoundary: "declared algebraic law suites",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /algebra\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<AlgebraLawSuite>(ctx, /algebra\.json$/i, out)) {
      const { result: laws, receipt } = ctx.check.algebra(data)
      if (laws.checkedLaws === 0) out.push(makeDiag({ ctx, location: path, message: "No algebra law cases were supplied.", proofLevel: "unverified" }))
      for (const v of laws.violations) {
        out.push(makeDiag({ ctx, location: `${path}:${v.name}`, message: v.message, receipt, proofLevel: "property-checked", counterexample: v.counterexample }))
      }
    }
    return out
  },
})

const sessionTypesRule = defineRule({
  id: "core/session-types",
  title: "P6 session type duality and deadlock freedom",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "declared session protocol JSON specs",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /protocol\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly roleA: SessionRole; readonly roleB: SessionRole }>(ctx, /protocol\.json$/i, out)) {
      const { result: report, receipt } = ctx.check.protocol(data.roleA, data.roleB)
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: path + ":" + f.location,
            message: f.message,
            proofLevel: receipt.assertionCount < 1 || f.severity === "inconclusive" ? "unverified" : "model-checked",
            severity: modelSeverity(f.severity),
            receipt,
            counterexample: f.trace || f.steps ? JSON.stringify({ trace: f.trace, steps: f.steps }) : undefined,
          })
        )
      }
    }
    return out
  },
})

const routingRule = defineRule({
  id: "core/routing",
  title: "P7 route round-trip, uniqueness, and auth guard coverage",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "declared route tables",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /routes\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<RouteTable>(ctx, /routes\.json$/i, out)) {
      const { result, receipt } = ctx.check.routes(data)
      for (const f of result.findings) {
        out.push(
          makeDiag({
            ctx,
            location: `${path}:${f.routeId}`,
            message: f.message,
            receipt,
            proofLevel: f.severity === "inconclusive" ? "unverified" : "static-ir-proved",
            severity: f.severity === "warning" ? "warn" : f.severity,
            counterexample: f.witness,
          })
        )
      }
    }
    return out
  },
})

const isI18nModel = (path: string): boolean => /i18n\.json$/i.test(path) && !detectLocaleFromPath(path)

const i18nCldrRule = defineRule({
  id: I18N_RULE_ID,
  title: "Dynamic translation keys, CLDR plurals, placeholders, and BiDi safety",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary:
    "Detected locale catalogs and authored locale models. Source call coverage uses declared entry-point inputs, supported translation bindings, and the runtime Intl locale data.",
  needs: ["model-checker"],
  optionsSchema: {
    type: "object",
    properties: { sourceLocale: { type: "string" }, allowHtmlKeys: { type: "array" } },
    additionalProperties: false,
  },
  appliesTo: (p) => hasAnyFile(p, isI18nModel),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    const modelCtx = { ...ctx, project: { ...ctx.project, files: ctx.project.files.filter(isI18nModel) } }
    for (const { path, data } of await readMatchingJson<I18nVerifyInput>(modelCtx, /i18n\.json$/i, out)) {
      const { result: report, receipt } = ctx.check.locales({ ...data, maxChartConfigurations: data.maxChartConfigurations ?? ctx.engines.maxStates })
      for (const finding of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: finding.location ?? `${path}:${finding.locale}:${finding.key}`,
            message: finding.message,
            receipt,
            proofLevel: finding.severity === "inconclusive" ? "unverified" : "model-checked",
            severity: modelSeverity(finding.severity),
            ...(finding.counterexample === undefined ? {} : { counterexample: finding.counterexample }),
          })
        )
      }
      if (report.checkedObligations === 0 && report.findings.length === 0) {
        out.push(makeDiag({ ctx, location: path, message: "No locale model obligation was available to check.", proofLevel: "unverified", severity: "inconclusive", receipt }))
      }
    }
    return out
  },
})

const timingDbmRule = defineRule({
  id: "core/timing-dbm",
  title: "P9 DBM continuous-time automaton safety and deadlock freedom",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "declared timed automata with bounded zones",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /timing\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly automaton: TimedAutomaton; readonly properties?: readonly TimingProperty[] }>(ctx, /timing\.json$/i, out)) {
      const { result: report, receipt } = ctx.check.timed(data.automaton, data.properties ?? [])
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: path + ":" + (f.location || f.code),
            message: f.message,
            proofLevel: receipt.assertionCount < 1 || f.severity === "inconclusive" ? "unverified" : "model-checked",
            severity: modelSeverity(f.severity),
            receipt,
            counterexample: f.counterexample
              ? JSON.stringify({ path: f.counterexample, steps: f.counterexampleTransitions, clocks: f.clockWitness, cycle: f.cycle, cycleSteps: f.cycleTransitions })
              : undefined,
          })
        )
      }
    }
    return out
  },
})

const plasticityRule = defineRule({
  id: "core/plasticity",
  title: "P10 multi-surface behavioral plasticity equivalence",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "declared multi-surface statechart specifications",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /plasticity\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly surfaceA: Statechart; readonly surfaceB: Statechart }>(ctx, /plasticity\.json$/i, out)) {
      const { result: report, receipt } = ctx.check.equivalence(data.surfaceA, data.surfaceB)
      if (!report.ok) {
        out.push(
          makeDiag({
            ctx,
            location: path,
            message: report.reason ?? "The initial states are in different equivalence classes.",
            proofLevel: report.inconclusive ? "unverified" : "model-checked",
            severity: report.inconclusive ? "inconclusive" : "error",
            receipt,
            counterexample: report.witness ? JSON.stringify(report.witness) : undefined,
          })
        )
      }
    }
    return out
  },
})

/** Core correctness plugin pack enabled by `presets.recommended`. */
export const corePlugin = definePlugin({
  name: "@ontoapp/screenproof/core",
  version: "1.0.0",
  rules: [
    statechartRule,
    layoutOverlapRule,
    viewSoundnessRule,
    focusTrapRule,
    algebraLawsRule,
    sessionTypesRule,
    routingRule,
    i18nCldrRule,
    timingDbmRule,
    plasticityRule,
    ...corePlatformRules,
  ],
})

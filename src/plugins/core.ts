// lemmascript-exempt(io-adapter): Built-in corePlugin pack (category correctness, preset recommended) covering P1-P10 and platform rules.
import { checkAlgebraLaws, type AlgebraLawSuite } from "../check/algebra/index"
import { verifyFocusGraph, type FocusGraph } from "../check/focus/index"
import { verifyI18nCatalogs, type I18nVerifyInput } from "../check/i18n/index"
import { checkLayoutGeometry, emitLayoutSmt2, lConst, type LayoutBox, type LinearExpr } from "../check/layout/index"
import { checkPlasticityEquivalence } from "../check/plasticity/index"
import { verifySessionProtocol, type SessionRole } from "../check/protocol/index"
import { verifyRouteTable, type RouteTable } from "../check/routing/index"
import { verifyStatechart, verifyTemporalProperties, type Statechart, type TemporalProperty } from "../check/statechart/index"
import { verifyTimedAutomaton, type TimedAutomaton, type TimingProperty } from "../check/timing/index"
import { checkViewSoundness, type ViewSoundnessSpec } from "../check/view/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { corePlatformRules } from "./core-platform"
import { hasAnyFile, isTsxFile, makeDiag, maybeCheckSmt, readMatchingJson, readTextFiles, scanRegexDiagnostics } from "./shared"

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
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<Statechart & { readonly properties?: readonly TemporalProperty[] }>(ctx.project, /statechart\.json$/i)) {
      if (!Array.isArray(data.nodes) || !Array.isArray(data.transitions)) continue
      const report = verifyStatechart(data, { maxConfigurations: ctx.engines.maxStates })
      const receipt = ctx.modelChecker.record(`statechart:${path}`, Math.max(1, data.nodes.length + data.transitions.length), report.inconclusive ? "inconclusive" : "verified")
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: `${path}:${f.nodeId}`,
            message: f.message,
            proofLevel: "model-checked",
            severity: f.severity === "error" ? "error" : "warn",
            receipt: report.inconclusive ? undefined : receipt,
          })
        )
      }
      if (data.properties !== undefined && data.properties.length > 0) {
        const tempReport = verifyTemporalProperties(data, data.properties, { maxConfigurations: ctx.engines.maxStates })
        for (const tf of tempReport.findings) {
          out.push(
            makeDiag({
              ctx,
              location: `${path}:${tf.propertyId}`,
              message: tf.message,
              proofLevel: "model-checked",
              severity: "error",
              receipt: tempReport.inconclusive ? undefined : receipt,
            })
          )
        }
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
    const specs = readMatchingJson<{ readonly boxes?: readonly RawBox[]; readonly viewport?: { readonly minWidth: number; readonly maxWidth: number } }>(
      ctx.project,
      /layout\.json$/i
    )
    const out: RuleDiagnostic[] = []
    for (const { path, data } of specs) {
      if (!Array.isArray(data.boxes) || data.boxes.length === 0) continue
      const boxes: LayoutBox[] = data.boxes.map((b) => ({
        ...b,
        x: toExpr(b.x),
        y: toExpr(b.y),
        width: toExpr(b.width),
        height: toExpr(b.height),
      }))
      const res = checkLayoutGeometry({ name: path, boxes, viewport: data.viewport ?? { minWidth: 320, maxWidth: 1920 } })
      const receipt = ctx.interval.verify(`layout:${path}`, res.ok, Math.max(1, boxes.length))
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
      const smtDiag = await maybeCheckSmt(ctx, emitLayoutSmt2(res.spec), path, `SMT solver found overlapping or out-of-bounds layout in ${path}.`)
      if (smtDiag !== undefined) out.push(smtDiag)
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
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /view(?:-ir)?\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<ViewSoundnessSpec>(ctx.project, /view(?:-ir)?\.json$/i)) {
      if (!Array.isArray(data.states)) continue
      for (const d of checkViewSoundness(data).diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}` })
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
  appliesTo: (p) => hasAnyFile(p, (f) => /focus\.json$/i.test(f)) || hasAnyFile(p, isTsxFile),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<FocusGraph>(ctx.project, /focus\.json$/i)) {
      if (!Array.isArray(data.nodes) || !Array.isArray(data.edges)) continue
      const report = verifyFocusGraph(data)
      const receipt = ctx.modelChecker.record(`focus:${path}`, Math.max(1, data.nodes.length))
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: `${path}:${f.nodeId ?? f.code}`,
            message: f.message,
            proofLevel: "model-checked",
            severity: f.severity === "error" ? "error" : "warn",
            receipt,
          })
        )
      }
    }
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files: readTextFiles(ctx.project, isTsxFile),
        pattern: /\btabIndex\s*=\s*\{\s*([1-9]\d*)\s*\}/,
        message: (m) => `Positive tabIndex={${m[1]}} breaks natural keyboard focus order and creates focus traps.`,
        severity: "warn",
      })
    )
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
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /algebra\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<AlgebraLawSuite>(ctx.project, /algebra\.json$/i)) {
      if (data === null || typeof data !== "object") continue
      for (const v of checkAlgebraLaws(data).violations) {
        out.push(makeDiag({ ctx, location: `${path}:${v.name}`, message: v.message, proofLevel: "property-checked", counterexample: v.counterexample }))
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
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly roleA: SessionRole; readonly roleB: SessionRole }>(ctx.project, /protocol\.json$/i)) {
      const report = verifySessionProtocol(data.roleA, data.roleB)
      const receipt = ctx.modelChecker.record(`protocol:${path}`, Math.max(1, data.roleA.steps.length + data.roleB.steps.length))
      for (const f of report.findings) {
        out.push(
          makeDiag({ ctx, location: `${path}:${f.location}`, message: f.message, proofLevel: "model-checked", severity: f.severity === "error" ? "error" : "warn", receipt })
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
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /routes\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<RouteTable>(ctx.project, /routes\.json$/i)) {
      if (!Array.isArray(data.routes)) continue
      for (const f of verifyRouteTable(data).findings) {
        out.push(makeDiag({ ctx, location: `${path}:${f.routeId}`, message: f.message, proofLevel: "static-ir-proved", severity: f.severity === "error" ? "error" : "warn" }))
      }
    }
    return out
  },
})

const i18nCldrRule = defineRule({
  id: "core/i18n-cldr",
  title: "P8a dynamic i18n keys, CLDR plurals, placeholders, and BiDi safety",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "locale catalog JSON files",
  needs: [],
  appliesTo: (p) => p.capabilities?.i18n === true || hasAnyFile(p, (f) => /i18n\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<I18nVerifyInput>(ctx.project, /i18n\.json$/i)) {
      for (const f of verifyI18nCatalogs(data).findings) {
        out.push(
          makeDiag({ ctx, location: `${path}:${f.locale}:${f.key}`, message: f.message, proofLevel: "static-ir-proved", severity: f.severity === "error" ? "error" : "warn" })
        )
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
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly automaton: TimedAutomaton; readonly properties?: readonly TimingProperty[] }>(ctx.project, /timing\.json$/i)) {
      if (data.automaton === undefined) continue
      const report = verifyTimedAutomaton(data.automaton, data.properties ?? [], { maxZones: ctx.engines.maxZones })
      const receipt = ctx.modelChecker.record(
        `timing:${path}`,
        Math.max(1, data.automaton.locations.length + data.automaton.transitions.length),
        report.inconclusive ? "inconclusive" : "verified"
      )
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: `${path}:${f.location ?? f.code}`,
            message: f.message,
            proofLevel: "model-checked",
            severity: f.severity === "error" ? "error" : "warn",
            receipt: report.inconclusive ? undefined : receipt,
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
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly surfaceA: Statechart; readonly surfaceB: Statechart }>(ctx.project, /plasticity\.json$/i)) {
      if (data.surfaceA === undefined || data.surfaceB === undefined) continue
      const report = checkPlasticityEquivalence(data.surfaceA, data.surfaceB)
      if (!report.ok) {
        const receipt = ctx.modelChecker.record(`plasticity:${path}`, Math.max(1, data.surfaceA.nodes.length + data.surfaceB.nodes.length))
        for (const m of report.missingInB)
          out.push(makeDiag({ ctx, location: `${path}:missingInB`, message: `Surface B missing behavior: ${m}`, proofLevel: "model-checked", receipt }))
        for (const m of report.missingInA)
          out.push(makeDiag({ ctx, location: `${path}:missingInA`, message: `Surface A missing behavior: ${m}`, proofLevel: "model-checked", receipt }))
        for (const m of report.recoveryMismatch)
          out.push(makeDiag({ ctx, location: `${path}:recovery`, message: `Recovery mismatch across surfaces: ${m}`, proofLevel: "model-checked", receipt }))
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

import { liveAnalysis } from "../extract/aria-live"
import { visualOrderAnalysis, appliesToVisualOrder } from "./visual-order-analysis"
import { sourceHandler } from "../kernel/analysis"
import { appliesToReflow, reflowAnalysis } from "./reflow-analysis"
// Built-in a11yStrictPlugin pack (category policy, preset a11yStrict) covering P8b, P12, P13a, P14, P15, P16b, P18a, P18c.
import type { AriaLivePolicy, AriaLiveAutomaton, AriaLiveEvent } from "../check/aria-live/index"
import { type ColorInput, type CvdStatePair } from "../check/color/index"
import { type FocusNotObscuredSpec, type RtlMirrorPair, type VisualOrderItem } from "../check/layout/index"
import type { MotionAnimationSpec } from "../check/motion/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, isTsxFile, makeDiag, readMatchingJson } from "./shared"

import { appliesToCss, appliesToCssGeometry, cssSourceAnalysis } from "./style-analysis"

/** Extra Sass load paths, relative to the project root. */
const sassLoadPaths = { type: "array" } as const
const styleOptions = { type: "object", properties: { sassLoadPaths }, additionalProperties: false } as const

const textExpansionRule = defineRule<{ readonly expansionFactor?: number }>({
  id: "a11y/text-expansion",
  title: "P8b 40% text expansion non-clipping policy",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "Inline text advances and line breaks over the configured expansion and viewport ranges.",
  needs: ["interval"],
  optionsSchema: {
    type: "object",
    properties: { expansionFactor: { type: "number", min: 1.0, max: 2.5 }, sassLoadPaths },
    additionalProperties: false,
  },
  appliesTo: appliesToReflow,
  ...sourceHandler(reflowAnalysis),
})

const reflowRule = defineRule({
  id: "a11y/reflow",
  title: "P12 320px / 400% zoom reflow safety",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "Computed box and scroll inequalities for a 320 CSS-pixel content viewport.",
  needs: ["interval"],
  optionsSchema: styleOptions,
  appliesTo: appliesToReflow,
  ...sourceHandler(reflowAnalysis),
})

const focusNotObscuredRule = defineRule({
  id: "a11y/focus-not-obscured",
  title: "P13a Focus-Not-Obscured sticky/fixed overlay clearance",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "declarative stacking specs, authored CSS scroll alignment, and supported fixed overlay geometry in static documents",
  needs: ["interval"],
  analysis: cssSourceAnalysis,
  explicitModels: true,
  optionsSchema: styleOptions,
  appliesTo: (p) => appliesToCssGeometry(p) || hasAnyFile(p, (f) => /focus-obscured\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<FocusNotObscuredSpec>(ctx, /focus-obscured\.json$/i, out)) {
      const { result: res, receipt } = ctx.check.focusObscured(data)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    return out
  },
})

const contrastRule = defineRule<{ readonly mode?: "wcag21" | "apca"; readonly minRatio?: number; readonly minLc?: number; readonly checkCvd?: boolean }>({
  id: "a11y/contrast",
  title: "P14 WCAG 2.1/2.2 contrast (default), opt-in APCA, and CVD non-dependence",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "authored CSS text paint and palette color pairs declared in contrast.json",
  needs: ["interval"],
  optionsSchema: {
    type: "object",
    properties: {
      mode: { type: "string", enum: ["wcag21", "apca"] },
      minRatio: { type: "number", min: 1.0, max: 21.0 },
      minLc: { type: "number", min: 15, max: 108 },
      checkCvd: { type: "boolean" },
      sassLoadPaths,
    },
    additionalProperties: false,
  },
  analysis: cssSourceAnalysis,
  explicitModels: true,
  appliesTo: (p) => appliesToCss(p) || hasAnyFile(p, (f) => /contrast\.json$/i.test(f)),
  run: async (ctx, options) => {
    const out: RuleDiagnostic[] = []
    const includeApca = options.mode === "apca"
    for (const { path, data } of await readMatchingJson<{
      readonly pairs?: readonly { readonly id: string; readonly foreground: ColorInput; readonly background: ColorInput; readonly isLargeText?: boolean }[]
      readonly cvdPairs?: readonly CvdStatePair[]
    }>(ctx, /contrast\.json$/i, out)) {
      for (const pair of data.pairs ?? []) {
        const { result: res, receipt } = ctx.check.contrast({
          id: pair.id,
          foreground: pair.foreground,
          background: pair.background,
          ...(options.minRatio !== undefined ? { minRatio: options.minRatio } : {}),
          ...(pair.isLargeText !== undefined ? { isLargeText: pair.isLargeText } : {}),
          includeApca,
          ...(options.minLc !== undefined ? { minApcaLc: options.minLc } : {}),
        })
        for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
      }
      if (options.checkCvd !== false && data.cvdPairs !== undefined && data.cvdPairs.length > 0) {
        const { result: cvdRes, receipt: cvdReceipt } = ctx.check.cvd(data.cvdPairs)
        for (const d of cvdRes.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt: cvdReceipt })
      }
    }
    return out
  },
})

const readingFlowRule = defineRule<{ readonly readingFlowSupported?: boolean }>({
  id: "a11y/reading-flow",
  title: "P15 visual/DOM reading-flow and tab order alignment",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "Visual and reading order in rendered DOM states across 320–2560 CSS pixels, under the selected reading-flow support profile.",
  needs: ["interval", "model-checker"],
  analysis: visualOrderAnalysis,
  explicitModels: true,
  optionsSchema: { type: "object", properties: { readingFlowSupported: { type: "boolean" }, sassLoadPaths }, additionalProperties: false },
  appliesTo: (p) => appliesToVisualOrder(p) || hasAnyFile(p, (f) => /reading-flow\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly items: readonly VisualOrderItem[] }>(ctx, /reading-flow\.json$/i, out)) {
      if (!Array.isArray(data.items)) continue
      const { result: res, receipt } = ctx.check.focusOrder(data.items)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: path + ":" + d.location, receipt })
    }
    return out
  },
})

const ariaLiveAntiStormRule = defineRule<AriaLivePolicy>({
  id: "a11y/aria-live-anti-storm",
  title: "P16b aria-live pre-mount persistence and anti-storm throttling",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "Timed traces, reachable lifecycle automata and bounded React client update schedules.",
  analysis: liveAnalysis,
  explicitModels: true,
  optionsSchema: {
    type: "object",
    properties: {
      minPreMountLeadMs: { type: "number", min: 0 },
      minPostAnnouncePersistMs: { type: "number", min: 0 },
      windowMs: { type: "number", min: Number.MIN_VALUE },
      dedupeWindowMs: { type: "number", min: 0 },
      maxAnnouncementsPerWindow: { type: "number", min: 0 },
      maxAssertivePerWindow: { type: "number", min: 0 },
      disallowOffAnnounce: { type: "boolean" },
    },
    additionalProperties: false,
  },
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /aria-live\.json$/i.test(f) || isTsxFile(f)),
  run: async (ctx, options) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{
      readonly events?: readonly AriaLiveEvent[]
      readonly automaton?: AriaLiveAutomaton
      readonly regionId?: string
      readonly policy?: AriaLivePolicy
    }>(ctx, /aria-live\.json$/i, out)) {
      const policy = { ...options, ...data.policy }
      const reports = []
      if (data.events) reports.push(ctx.check.ariaLive(data.events, policy))
      if (data.automaton) reports.push(ctx.check.ariaLiveAutomaton(data.automaton, data.regionId, policy))
      if (!reports.length)
        out.push(makeDiag({ ctx, location: path, message: "Provide live region events or a lifecycle automaton.", proofLevel: "unverified", severity: "inconclusive" }))
      for (const { result, receipt } of reports) {
        if (result.reason) out.push(makeDiag({ ctx, location: path, message: result.reason, proofLevel: "unverified", severity: "inconclusive" }))
        for (const f of result.findings)
          out.push(
            makeDiag({
              ctx,
              location: path + ":" + f.regionId,
              message: f.message,
              proofLevel: "model-checked",
              severity: f.severity,
              receipt,
              ...(f.counterexample ? { counterexample: f.counterexample } : {}),
            })
          )
      }
    }
    return out
  },
})

const motionFlashRule = defineRule({
  id: "a11y/motion-flash",
  title: "P18a <= 3Hz photosensitivity flash limit and prefers-reduced-motion",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "Declared sample traces, motion preferences and bounded CSS animation timelines.",
  needs: ["interval"],
  analysis: cssSourceAnalysis,
  explicitModels: true,
  optionsSchema: styleOptions,
  appliesTo: (p) => appliesToCss(p) || hasAnyFile(p, (f) => /motion\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<MotionAnimationSpec>(ctx, /motion\.json$/i, out)) {
      const { result: res, receipt } = ctx.check.motion(data)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    return out
  },
})

const rtlBidiRule = defineRule({
  id: "a11y/rtl-bidi",
  title: 'P18c dir="rtl" mirroring and BiDi logical CSS properties',
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "Mirror geometry of matched boxes and text in horizontal writing mode under a root direction change.",
  needs: ["interval"],
  analysis: visualOrderAnalysis,
  explicitModels: true,
  optionsSchema: styleOptions,
  appliesTo: (p) => appliesToVisualOrder(p) || hasAnyFile(p, (f) => /rtl\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly pairs: readonly RtlMirrorPair[]; readonly viewportWidth?: number }>(ctx, /rtl\.json$/i, out)) {
      if (!Array.isArray(data.pairs)) continue
      const { result: res, receipt } = ctx.check.rtlMirror(data.pairs, data.viewportWidth ?? 1024)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    return out
  },
})

/** Opt-in strict accessibility policy plugin pack (`presets.a11yStrict`). */
export const a11yStrictPlugin = definePlugin({
  name: "@ontoapp/screenproof/a11y-strict",
  version: "1.0.0",
  rules: [textExpansionRule, reflowRule, focusNotObscuredRule, contrastRule, readingFlowRule, ariaLiveAntiStormRule, motionFlashRule, rtlBidiRule],
})

// lemmascript-exempt(io-adapter): Built-in a11yStrictPlugin pack (category policy, preset a11yStrict) covering P8b, P12, P13a, P14, P15, P16b, P18a, P18c.
import { verifyAriaLiveTrace, type AriaLiveEvent } from "../check/aria-live/index"
import { checkContrast, checkCvdNonDependence, type ColorInput, type CvdStatePair } from "../check/color/index"
import { checkFocusNotObscured, checkRtlMirror, checkVisualFocusOrder, type FocusNotObscuredSpec, type RtlMirrorPair, type VisualOrderItem } from "../check/layout/index"
import { analyzeMotionFlash, type MotionAnimationSpec } from "../check/motion/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, isCssFile, isTsxFile, makeDiag, readMatchingJson, readTextFiles, scanRegexDiagnostics } from "./shared"

const textExpansionRule = defineRule<{ readonly expansionFactor?: number }>({
  id: "a11y/text-expansion",
  title: "P8b 40% text expansion non-clipping policy",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static CSS fixed-width clipping heuristics",
  needs: [],
  optionsSchema: {
    type: "object",
    properties: { expansionFactor: { type: "number", min: 1.0, max: 2.5 } },
    additionalProperties: false,
  },
  appliesTo: (p) => hasAnyFile(p, isCssFile),
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isCssFile),
      precheck: "overflow",
      pattern: /\{[^}]*\bwidth\s*:\s*\d+(?:\.\d+)?px\b[^}]*\boverflow\s*:\s*hidden\b[^}]*\}/,
      message: () => "Fixed pixel width paired with overflow: hidden risks clipping text under 40% localization expansion.",
      severity: "warn",
    }),
})

const reflowRule = defineRule({
  id: "a11y/reflow",
  title: "P12 320px / 400% zoom reflow safety",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static CSS min-width and flex-wrap heuristics",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, isCssFile),
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isCssFile),
      pattern: /\bmin-width\s*:\s*([4-9]\d{2,}|\d{4,})px\b/,
      message: (m) => `min-width: ${m[1]}px exceeds 320px reflow viewport and forces horizontal scrolling at 400% zoom.`,
    }),
})

const focusNotObscuredRule = defineRule({
  id: "a11y/focus-not-obscured",
  title: "P13a Focus-Not-Obscured sticky/fixed overlay clearance",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "declarative stacking specs or static CSS header checks",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /focus-obscured\.json$/i.test(f) || isCssFile(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<FocusNotObscuredSpec>(ctx.project, /focus-obscured\.json$/i)) {
      const res = checkFocusNotObscured(data)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt: res.receipt })
    }
    const cssFiles = readTextFiles(ctx.project, isCssFile)
    const hasScrollPad = cssFiles.some((f) => /\bscroll-(?:padding|margin)-top\s*:/.test(f.content))
    if (!hasScrollPad) {
      out.push(
        ...scanRegexDiagnostics({
          ctx,
          files: cssFiles,
          pattern: /\bposition\s*:\s*(?:sticky|fixed)\b/,
          message: () => "Sticky/fixed positioning found without scroll-padding-top or scroll-margin-top; focused elements may be obscured.",
          severity: "warn",
        })
      )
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
  trustBoundary: "palette color pairs declared in contrast.json",
  needs: [],
  optionsSchema: {
    type: "object",
    properties: {
      mode: { type: "string", enum: ["wcag21", "apca"] },
      minRatio: { type: "number", min: 1.0, max: 21.0 },
      minLc: { type: "number", min: 15, max: 108 },
      checkCvd: { type: "boolean" },
    },
    additionalProperties: false,
  },
  appliesTo: (p) => hasAnyFile(p, (f) => /contrast\.json$/i.test(f)),
  run: (ctx, options) => {
    const out: RuleDiagnostic[] = []
    const includeApca = options.mode === "apca"
    for (const { path, data } of readMatchingJson<{
      readonly pairs?: readonly { readonly id: string; readonly foreground: ColorInput; readonly background: ColorInput; readonly isLargeText?: boolean }[]
      readonly cvdPairs?: readonly CvdStatePair[]
    }>(ctx.project, /contrast\.json$/i)) {
      for (const pair of data.pairs ?? []) {
        const res = checkContrast({
          id: pair.id,
          foreground: pair.foreground,
          background: pair.background,
          ...(options.minRatio !== undefined ? { minRatio: options.minRatio } : {}),
          ...(pair.isLargeText !== undefined ? { isLargeText: pair.isLargeText } : {}),
          includeApca,
          ...(options.minLc !== undefined ? { minApcaLc: options.minLc } : {}),
        })
        for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt: res.receipt })
      }
      if (options.checkCvd !== false && data.cvdPairs !== undefined && data.cvdPairs.length > 0) {
        const cvdRes = checkCvdNonDependence(data.cvdPairs)
        for (const d of cvdRes.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt: cvdRes.receipt })
      }
    }
    return out
  },
})

const readingFlowRule = defineRule({
  id: "a11y/reading-flow",
  title: "P15 visual/DOM reading-flow and tab order alignment",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "declared visual order specs and CSS flex-direction/order hazards",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /reading-flow\.json$/i.test(f) || isCssFile(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly items: readonly VisualOrderItem[] }>(ctx.project, /reading-flow\.json$/i)) {
      if (!Array.isArray(data.items)) continue
      const res = checkVisualFocusOrder(data.items)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}` })
    }
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files: readTextFiles(ctx.project, isCssFile),
        pattern: /\bflex-direction\s*:\s*(?:row|column)-reverse\b|\border\s*:\s*-?[1-9]\d*\b/,
        message: (m) => `CSS "${m[0]}" may diverge visual order from DOM tab/reading order unless paired with reading-flow.`,
        severity: "warn",
      })
    )
    return out
  },
})

const ariaLiveAntiStormRule = defineRule({
  id: "a11y/aria-live-anti-storm",
  title: "P16b aria-live pre-mount persistence and anti-storm throttling",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "aria-live event traces and static JSX live-region checks",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /aria-live\.json$/i.test(f) || isTsxFile(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly events: readonly AriaLiveEvent[] }>(ctx.project, /aria-live\.json$/i)) {
      if (!Array.isArray(data.events)) continue
      const report = verifyAriaLiveTrace(data.events)
      const receipt = ctx.modelChecker.record(`aria-live:${path}`, Math.max(1, data.events.length))
      for (const f of report.findings) {
        out.push(
          makeDiag({ ctx, location: `${path}:${f.regionId}`, message: f.message, proofLevel: "model-checked", severity: f.severity === "error" ? "error" : "warn", receipt })
        )
      }
    }
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files: readTextFiles(ctx.project, isTsxFile),
        pattern: /aria-live\s*=\s*["']assertive["']/,
        message: () => 'aria-live="assertive" interrupts screen reader speech; prefer "polite" unless urgent.',
        severity: "warn",
      })
    )
    return out
  },
})

const motionFlashRule = defineRule({
  id: "a11y/motion-flash",
  title: "P18a <= 3Hz photosensitivity flash limit and prefers-reduced-motion",
  category: "policy",
  preset: "a11yStrict",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "motion keyframe specs and CSS animation rules",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /motion\.json$/i.test(f) || isCssFile(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<MotionAnimationSpec>(ctx.project, /motion\.json$/i)) {
      const res = analyzeMotionFlash(data)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}` })
    }
    const cssFiles = readTextFiles(ctx.project, isCssFile)
    const hasReducedMotion = cssFiles.some((f) => f.content.includes("prefers-reduced-motion"))
    if (!hasReducedMotion) {
      out.push(
        ...scanRegexDiagnostics({
          ctx,
          files: cssFiles,
          pattern: /@keyframes\s+[\w-]+/,
          message: (m) => `Animation "${m[0]}" lacks a @media (prefers-reduced-motion: reduce) neutralization rule.`,
          severity: "warn",
        })
      )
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
  trustBoundary: "RTL mirror geometry specs and physical CSS property checks",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /rtl\.json$/i.test(f) || isCssFile(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly pairs: readonly RtlMirrorPair[]; readonly viewportWidth?: number }>(ctx.project, /rtl\.json$/i)) {
      if (!Array.isArray(data.pairs)) continue
      const res = checkRtlMirror(data.pairs, data.viewportWidth ?? 1024)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt: res.receipt })
    }
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files: readTextFiles(ctx.project, isCssFile),
        pattern: /\b(?:margin|padding)-(?:left|right)\s*:|\btext-align\s*:\s*(?:left|right)\b/,
        message: (m) => `Physical CSS property "${m[0]}" breaks RTL mirroring; use logical properties (inline-start/end).`,
        severity: "warn",
      })
    )
    return out
  },
})

/** Opt-in strict accessibility policy plugin pack (`presets.a11yStrict`). */
export const a11yStrictPlugin = definePlugin({
  name: "@ontoapp/screenproof/a11y-strict",
  version: "1.0.0",
  rules: [textExpansionRule, reflowRule, focusNotObscuredRule, contrastRule, readingFlowRule, ariaLiveAntiStormRule, motionFlashRule, rtlBidiRule],
})

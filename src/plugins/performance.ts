import { visualOrderAnalysis, appliesToVisualOrder } from "./visual-order-analysis"
import { makeRenderPlugin } from "./render-source"
import { verifyRenderCostSource } from "../verify/render-cost/portable"
// Built-in performancePlugin pack (category policy, preset performance) covering P17, P30b, and P32.
import { type ClsBoxPair } from "../check/layout/index"
import { type StreamRenderFrame } from "../check/stream/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, makeDiag, readMatchingJson } from "./shared"

const clsZeroRule = defineRule({
  id: "performance/cls-zero",
  title: "P17 zero Cumulative Layout Shift (CLS = 0) and explicit media dimensions",
  category: "policy",
  preset: "performance",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "Visible boxes and text across intrinsic media settlement without script, font or scroll changes.",
  needs: ["interval"],
  analysis: visualOrderAnalysis,
  explicitModels: true,
  appliesTo: (p) => appliesToVisualOrder(p) || hasAnyFile(p, (f) => /cls\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly pairs: readonly ClsBoxPair[] }>(ctx, /cls\.json$/i, out)) {
      if (!Array.isArray(data.pairs)) continue
      const { result: res, receipt } = ctx.check.cls(data.pairs)
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    return out
  },
})

const streamingMonotonicityRule = defineRule({
  id: "performance/streaming-monotonicity",
  title: "P30b zero-flicker monotonic streaming prefix refinement",
  category: "policy",
  preset: "performance",
  defaultSeverity: "error",
  proofLevel: "property-checked",
  trustBoundary: "declared streaming frame traces in stream-frames.json",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /stream-frames\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly frames: readonly StreamRenderFrame[] }>(ctx, /stream-frames\.json$/i, out)) {
      if (!Array.isArray(data.frames)) continue
      const { result: report, receipt } = ctx.check.frames(data.frames)
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: `${path}:${f.location}`,
            message: f.message,
            receipt,
            proofLevel: "property-checked",
            ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
          })
        )
      }
    }
    return out
  },
})

const domCardinalityRule = makeRenderPlugin("performance/dom-cardinality", verifyRenderCostSource, true).rules[0]!

/** Opt-in performance policy plugin pack (`presets.performance`). */
export const performancePlugin = definePlugin({
  name: "@ontoapp/screenproof/performance",
  version: "1.0.0",
  rules: [clsZeroRule, streamingMonotonicityRule, domCardinalityRule],
})

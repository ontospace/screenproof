// lemmascript-exempt(io-adapter): Built-in performancePlugin pack (category policy, preset performance) covering P17, P30b, and P32.
import { checkClsZero, type ClsBoxPair } from "../check/layout/index"
import { verifyMonotonicPrefixFrames, type StreamRenderFrame } from "../check/stream/index"
import { definePlugin, defineRule } from "../kernel/define"
import type { RuleDiagnostic } from "../kernel/types"
import { hasAnyFile, isTsxFile, makeDiag, readMatchingJson, readTextFiles, scanRegexDiagnostics } from "./shared"

const clsZeroRule = defineRule({
  id: "performance/cls-zero",
  title: "P17 zero Cumulative Layout Shift (CLS = 0) and explicit media dimensions",
  category: "policy",
  preset: "performance",
  defaultSeverity: "error",
  proofLevel: "interval-proved",
  trustBoundary: "declared layout box pairs and static JSX <img> dimension checks",
  needs: ["interval"],
  appliesTo: (p) => hasAnyFile(p, (f) => /cls\.json$/i.test(f) || isTsxFile(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly pairs: readonly ClsBoxPair[] }>(ctx.project, /cls\.json$/i)) {
      if (!Array.isArray(data.pairs)) continue
      const res = checkClsZero(data.pairs)
      const receipt = ctx.interval.verify(`cls:${path}`, res.ok, Math.max(1, data.pairs.length))
      for (const d of res.diagnostics) out.push({ ...d, ruleId: ctx.ruleId, location: `${path}:${d.location}`, receipt })
    }
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files: readTextFiles(ctx.project, isTsxFile),
        pattern: /<img\b(?![^>]*(?:\bwidth=|\baspectRatio\b|\baspect-))[^>]*>/,
        message: () => "<img> omits explicit width/height or aspect-ratio, risking Cumulative Layout Shift on load.",
        severity: "warn",
      })
    )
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
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /stream-frames\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly frames: readonly StreamRenderFrame[] }>(ctx.project, /stream-frames\.json$/i)) {
      if (!Array.isArray(data.frames)) continue
      const report = verifyMonotonicPrefixFrames(data.frames)
      for (const f of report.findings) {
        out.push(
          makeDiag({
            ctx,
            location: `${path}:${f.location}`,
            message: f.message,
            proofLevel: "property-checked",
            ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
          })
        )
      }
    }
    return out
  },
})

const domCardinalityRule = defineRule({
  id: "performance/dom-cardinality",
  title: "P32 DOM cardinality and O(N^2) nested render fan-out guard",
  category: "policy",
  preset: "performance",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static JSX nested .map() and inline Context.Provider value heuristics",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, isTsxFile),
  run: (ctx) => {
    const files = readTextFiles(ctx.project, isTsxFile)
    return [
      ...scanRegexDiagnostics({
        ctx,
        files,
        pattern: /\.map\([\s\S]{0,200}\.map\(/,
        message: () => "Nested unvirtualized .map() calls create O(N^2) DOM cardinality fan-out; flatten or virtualize.",
        severity: "warn",
      }),
      ...scanRegexDiagnostics({
        ctx,
        files,
        pattern: /\.Provider\s+value=\{\s*\{/,
        message: () => "Context.Provider passes a fresh inline object literal on every render, forcing all consumers to re-render.",
        severity: "warn",
      }),
    ]
  },
})

/** Opt-in performance policy plugin pack (`presets.performance`). */
export const performancePlugin = definePlugin({
  name: "@ontoapp/screenproof/performance",
  version: "1.0.0",
  rules: [clsZeroRule, streamingMonotonicityRule, domCardinalityRule],
})

// lemmascript-exempt(io-adapter): Platform/runtime core rules (P21, P23, P24a, P28, P29, P30a, P31) for corePlugin.
import { verifyEditLens, type EditLens } from "../check/lenses/index"
import { checkIframeSandbox, checkOutboundPostMessage, type IframeSpec, type OutboundPostMessageCall } from "../check/postmessage/index"
import { verifySanitizer, type SanitizerSpec } from "../check/sanitizer/index"
import { verifySignalGraph, type SignalGraph } from "../check/signals/index"
import { verifySseAbortFsm, type SseFsmSpec } from "../check/stream/index"
import { defineRule } from "../kernel/define"
import type { RuleDiagnostic, ScreenproofRule } from "../kernel/types"
import { hasAnyFile, isCodeFile, isHtmlFile, isTsxFile, makeDiag, readMatchingJson, readTextFiles, scanRegexDiagnostics } from "./shared"

const postMessageSandboxRule = defineRule({
  id: "core/postmessage-sandbox",
  title: "P21 postMessage origin checks, iframe sandbox, and OAuth safety",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static source patterns and declared postmessage/iframe specs",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => isCodeFile(f) || isHtmlFile(f) || /postmessage\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{ readonly outbound?: readonly OutboundPostMessageCall[]; readonly iframes?: readonly IframeSpec[] }>(
      ctx.project,
      /postmessage\.json$/i
    )) {
      if (data.outbound !== undefined) {
        for (const f of checkOutboundPostMessage(data.outbound).findings) {
          out.push(makeDiag({ ctx, location: `${path}:${f.location}`, message: f.message, proofLevel: "static-ir-proved" }))
        }
      }
      if (data.iframes !== undefined) {
        for (const f of checkIframeSandbox(data.iframes).findings) {
          out.push(makeDiag({ ctx, location: `${path}:${f.location}`, message: f.message, proofLevel: "static-ir-proved" }))
        }
      }
    }
    const files = readTextFiles(ctx.project, (f) => isCodeFile(f) || isHtmlFile(f))
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files,
        pattern: /\.postMessage\([^,]+,\s*["']\*["']\s*\)/,
        message: () => 'postMessage() uses wildcard targetOrigin "*". Specify an exact origin.',
      })
    )
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files,
        precheck: "sandbox",
        pattern: /sandbox\s*=\s*["'][^"']*allow-scripts[^"']*allow-same-origin[^"']*["']/,
        message: () => "iframe combines allow-scripts with allow-same-origin, defeating sandbox isolation.",
      })
    )
    return out
  },
})

const protoClobberRule = defineRule({
  id: "core/proto-clobber",
  title: "P23 prototype pollution and DOM clobbering hygiene",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static source pattern analysis",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, isCodeFile),
  run: (ctx) =>
    scanRegexDiagnostics({
      ctx,
      files: readTextFiles(ctx.project, isCodeFile),
      pattern: /\.__proto__\b|\[["']__proto__["']\]|\[["']constructor["']\]\s*\[["']prototype["']\]/,
      message: (m) => `Prototype mutation hazard "${m[0]}" may allow prototype pollution.`,
    }),
})

const sanitizerSafetyRule = defineRule({
  id: "core/sanitizer-safety",
  title: "P24a sanitizer transducer soundness and XSS sink guards",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static source sinks and sanitizer transducer specs",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => isCodeFile(f) || isHtmlFile(f) || /sanitizer\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<SanitizerSpec>(ctx.project, /sanitizer\.json$/i)) {
      for (const f of verifySanitizer(data).findings) {
        out.push(makeDiag({ ctx, location: `${path}:${f.code}`, message: f.message, proofLevel: "static-ir-proved" }))
      }
    }
    out.push(
      ...scanRegexDiagnostics({
        ctx,
        files: readTextFiles(ctx.project, (f) => isCodeFile(f) || isHtmlFile(f)),
        pattern: /\bdangerouslySetInnerHTML\b|\binnerHTML\s*=|\bouterHTML\s*=|\bdocument\.write\s*\(|\beval\s*\(|\bnew\s+Function\s*\(|javascript:/,
        message: (m) => `Unsafe HTML/code execution sink "${m[0].trim()}" bypasses sanitizer dominance.`,
      })
    )
    return out
  },
})

const hydrationProofRule = defineRule({
  id: "core/hydration-proof",
  title: "P28 HydrationProof SSR/CSR determinism and valid HTML nesting",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "static SSR/JSX render nondeterminism and nesting checks",
  needs: [],
  appliesTo: (p) => p.capabilities?.ssr === true || hasAnyFile(p, isTsxFile),
  run: (ctx) => {
    const files = readTextFiles(ctx.project, isTsxFile)
    return [
      ...scanRegexDiagnostics({
        ctx,
        files,
        pattern: /\b(?:Date\.now\(\)|new\s+Date\(\)|Math\.random\(\)|crypto\.randomUUID\(\))/,
        message: (m) => `Nondeterministic call "${m[0]}" during SSR/CSR render can cause hydration mismatch.`,
        severity: "warn",
        filter: (_, __, line) => !line.includes("suppressHydrationWarning"),
      }),
      ...scanRegexDiagnostics({
        ctx,
        files,
        pattern: /<p\b[^>]*>\s*<div\b|<button\b[^>]*>[\s\S]{0,80}<button\b|<a\b[^>]*>[\s\S]{0,80}<a\b/,
        message: () => "Invalid nested HTML element can cause browser auto-correction and hydration mismatch.",
      }),
    ]
  },
})

const signalProofRule = defineRule({
  id: "core/signal-proof",
  title: "P29 SignalProof acyclicity, glitch freedom, and pure computed signals",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "declared signal graphs and computed/signal source files",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /signals\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<SignalGraph>(ctx.project, /signals\.json$/i)) {
      const report = verifySignalGraph(data)
      for (const f of report.findings) {
        out.push(makeDiag({ ctx, location: `${path}:${f.nodeId ?? f.code}`, message: f.message, proofLevel: "static-ir-proved" }))
      }
    }
    return out
  },
})

const streamingCrashFreeRule = defineRule({
  id: "core/streaming-crash-free",
  title: "P30a streaming partial-schema safety and SSE abort FSM",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "model-checked",
  trustBoundary: "declared SSE abort FSMs and streaming consumers",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /stream\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<SseFsmSpec>(ctx.project, /stream\.json$/i)) {
      const report = verifySseAbortFsm(data)
      const receipt = ctx.modelChecker.record(`stream:${path}`, Math.max(1, data.transitions.length))
      for (const f of report.findings) {
        out.push(makeDiag({ ctx, location: `${path}:${f.location}`, message: f.message, proofLevel: "model-checked", receipt }))
      }
    }
    return out
  },
})

const storageLensesRule = defineRule({
  id: "core/storage-lenses",
  title: "P31 storage lens GetPut/PutGet/PutPut round-trip safety",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "property-checked",
  trustBoundary: "storage lens migration specs",
  needs: [],
  appliesTo: (p) => hasAnyFile(p, (f) => /lenses\.json$/i.test(f)),
  run: (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of readMatchingJson<{
      readonly get?: readonly string[]
      readonly sources?: readonly Record<string, unknown>[]
      readonly views?: readonly Record<string, unknown>[]
    }>(ctx.project, /lenses\.json$/i, ctx)) {
      if (data.sources === undefined || data.views === undefined || data.sources.length === 0) continue
      const keys = data.get
      if (keys === undefined || keys.length === 0) continue
      const projectLens: EditLens<Record<string, unknown>, Record<string, unknown>> = {
        name: path,
        get: (s) => {
          const outObj: Record<string, unknown> = {}
          for (const k of keys) if (k in s) outObj[k] = s[k]
          return outObj
        },
        put: (s, v) => ({ ...s, ...v }),
      }
      const report = verifyEditLens(projectLens, data.sources, data.views)
      ctx.markChecked?.(data.sources.length)
      for (const f of report.findings) {
        out.push(makeDiag({ ctx, location: `${path}:${f.subject}`, message: f.message, proofLevel: "property-checked" }))
      }
    }
    return out
  },
})

export const corePlatformRules: readonly ScreenproofRule[] = [
  postMessageSandboxRule,
  protoClobberRule,
  sanitizerSafetyRule,
  hydrationProofRule,
  signalProofRule,
  streamingCrashFreeRule,
  storageLensesRule,
]

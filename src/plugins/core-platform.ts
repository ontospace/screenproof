import { portableHost } from "./host-analysis"
import { sourceHandler } from "../kernel/analysis"
import { makeRenderPlugin } from "./render-source"
import { verifyHydration } from "../verify/hydration/portable"
import { signalSourcePlugin } from "./signal-source"
import { jsonRuntimePlugin } from "./json-runtime"
// Platform/runtime core rules (P21, P23, P24a, P28, P29, P30a, P31) for corePlugin.
import { type EditLens } from "../check/lenses/index"
import { type IframeSpec, type OutboundPostMessageCall } from "../check/postmessage/index"
import type { SanitizerSpec } from "../check/sanitizer/index"
import { type SignalGraph } from "../check/signals/index"
import { type SseFsmSpec } from "../check/stream/index"
import { defineRule } from "../kernel/define"
import type { RuleDiagnostic, ScreenproofRule } from "../kernel/types"
import { hasAnyFile, isCodeFile, isHtmlFile, makeDiag, readMatchingJson } from "./shared"

const postMessageSandboxRule = defineRule({
  id: "core/postmessage-sandbox",
  title: "P21 postMessage origin checks, iframe sandbox, and OAuth safety",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "Lowered messaging calls, finite origin languages, explicit sandbox tokens and declared iframe models.",
  needs: ["ast", "dfa", "model-checker"],
  analysis: portableHost.origins,
  explicitModels: true,
  optionsSchema: { type: "object", properties: { allowedOrigins: { type: "array" } }, additionalProperties: false },
  appliesTo: (p) => hasAnyFile(p, (f) => isCodeFile(f) || isHtmlFile(f) || /postmessage\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{ readonly outbound?: readonly OutboundPostMessageCall[]; readonly iframes?: readonly IframeSpec[] }>(
      ctx,
      /postmessage\.json$/i,
      out
    )) {
      if (data.outbound !== undefined) {
        const { result, receipt } = ctx.check.messages(data.outbound)
        for (const f of result.findings) {
          out.push(makeDiag({ ctx, receipt, location: `${path}:${f.location}`, message: f.message, proofLevel: "static-ir-proved" }))
        }
      }
      if (data.iframes !== undefined) {
        const { result, receipt } = ctx.check.iframes(data.iframes)
        for (const f of result.findings) {
          out.push(makeDiag({ ctx, receipt, location: `${path}:${f.location}`, message: f.message, proofLevel: "static-ir-proved" }))
        }
      }
    }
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
  trustBoundary: "Property writes and reads under the modeled control flow and key constraints.",
  needs: ["ast", "smt"],
  appliesTo: (p) => hasAnyFile(p, isCodeFile),
  ...sourceHandler(portableHost.objects),
})

const sanitizerSafetyRule = defineRule({
  id: "core/sanitizer-safety",
  title: "P24a sanitizer transducer soundness and XSS sink guards",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "HTML-state data flow and supplied rewrite transducers under their declared output constraints.",
  needs: ["ast", "model-checker"],
  analysis: portableHost.sinks,
  explicitModels: true,
  appliesTo: (p) => hasAnyFile(p, (f) => isCodeFile(f) || isHtmlFile(f) || /sanitizer\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<SanitizerSpec>(ctx, /sanitizer\.json$/i, out)) {
      const { result, receipt } = ctx.check.transducer(data)
      for (const f of result.findings) {
        out.push({
          ...makeDiag({ ctx, receipt, location: `${path}:${f.code}`, message: f.message, proofLevel: result.proofLevel }),
          counterexample: JSON.stringify({ input: f.witness, output: f.output, twice: f.secondOutput }),
        })
      }
      if (result.inconclusive)
        out.push(makeDiag({ ctx, location: path, severity: "inconclusive", message: result.reason ?? "Incomplete transducer check.", proofLevel: "unverified" }))
    }
    return out
  },
})

const hydrationProofRule = makeRenderPlugin("core/hydration-proof", verifyHydration, true).rules[0]!

const signalGraphRule = defineRule({
  id: "core/signal-proof",
  title: "P29 SignalProof acyclicity, glitch freedom, and pure computed signals",
  category: "correctness",
  preset: "recommended",
  defaultSeverity: "error",
  proofLevel: "static-ir-proved",
  trustBoundary: "declared signal graphs and computed/signal source files",
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /signals\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<SignalGraph>(ctx, /signals\.json$/i, out)) {
      const { result: report, receipt } = await ctx.check.signals(data)
      for (const f of report.findings) {
        out.push(makeDiag({ ctx, receipt, location: `${path}:${f.nodeId ?? f.code}`, message: f.message, proofLevel: report.proofLevel }))
      }
    }
    return out
  },
})

const signalRule = signalSourcePlugin.rules[0]!
const signalProofRule: ScreenproofRule = {
  ...signalRule,
  explicitModels: true,
  run: signalGraphRule.run,
  appliesTo: (p) => signalRule.appliesTo(p) || signalGraphRule.appliesTo(p),
}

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
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<SseFsmSpec>(ctx, /stream\.json$/i, out)) {
      const { result: report, receipt } = ctx.check.stream(data)
      for (const f of report.findings) {
        out.push(makeDiag({ ctx, receipt, location: `${path}:${f.location}`, message: f.message, proofLevel: "model-checked" }))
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
  needs: ["model-checker"],
  appliesTo: (p) => hasAnyFile(p, (f) => /lenses\.json$/i.test(f)),
  run: async (ctx) => {
    const out: RuleDiagnostic[] = []
    for (const { path, data } of await readMatchingJson<{
      readonly get?: readonly string[]
      readonly sources?: readonly Record<string, unknown>[]
      readonly views?: readonly Record<string, unknown>[]
    }>(ctx, /lenses\.json$/i, out)) {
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
      const { result: report, receipt } = ctx.check.lens(projectLens, data.sources, data.views)
      for (const f of report.findings) {
        out.push(makeDiag({ ctx, receipt, location: `${path}:${f.subject}`, message: f.message, proofLevel: "property-checked" }))
      }
    }
    return out
  },
})

export const corePlatformRules: readonly ScreenproofRule[] = [
  jsonRuntimePlugin.rules[0]!,
  postMessageSandboxRule,
  protoClobberRule,
  sanitizerSafetyRule,
  hydrationProofRule,
  signalProofRule,
  streamingCrashFreeRule,
  storageLensesRule,
]

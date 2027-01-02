// Built-in Svelte 5 framework plugin wrapping SFC extraction, rune AST analysis, and batched Bayleaf kernel verification.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import { readSvelteSfc } from "../../lang/svelte/parse"
import { pickFrameworkCounterexample } from "../ce-clean"
import { formatFailureMessage, optCounterexample } from "../compose-helpers"
import { emptyVerifyOutput, inScope, makePluginComposeOpts } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { SVELTE_KERNEL_ID, SVELTE_KERNEL_MODULE, verifySvelteObligationsWithBayleaf, type SvelteVerifiedObligation } from "./compose"
import { extractSvelteObligations, type SvelteObligation } from "./extract"
import { hasSvelteRuneCue, isSvelteRuneModulePath, isSvelteSfcPath } from "./sfc"
import { svelteTypeContext } from "./type-context"

const isSveltePath = (rel: string): boolean => isSvelteSfcPath(rel) || isSvelteRuneModulePath(rel)
const isRelevantCodeFile = (path: string, code: string): boolean => isSveltePath(path) || hasSvelteRuneCue(code)

const SVELTE_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "svelte/effect-state-cycle",
    pack: "deep/svelte",
    category: "correctness",
    severity: "error",
    proofLevel: "model-checked",
    needs: ["ast"],
    title: "$effect reads and writes $state in an unguarded cycle",
    remediation: "Add a converging guard or read the previous value inside untrack(() => ...).",
  },
  {
    id: "svelte/derived-impure-write",
    pack: "deep/svelte",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "$derived.by mutates $state during evaluation",
    remediation: "Keep $derived.by pure and move state writes into event handlers or $effect.",
  },
  {
    id: "svelte/effect-async-tracking-loss",
    pack: "deep/svelte",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "$effect reads reactive state or registers cleanup after await",
    remediation: "Read reactive dependencies and return cleanup functions synchronously before await.",
  },
  {
    id: "svelte/state-raw-inplace-mutation",
    pack: "deep/svelte",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "$state.raw value is mutated in place without reassignment",
    remediation: "Replace the $state.raw value with a new object or array reference to trigger updates.",
  },
  {
    id: "svelte/effect-missing-cleanup",
    pack: "deep/svelte",
    category: "correctness",
    severity: "warning",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "$effect acquires a timer, listener, or subscription without cleanup",
    remediation: "Return a synchronous teardown function from $effect to release the acquired resource.",
  },
]

const hasSvelteCue = async (ctx: FrameworkVerifyContext): Promise<boolean> =>
  ctx.allProjectPaths.some((rel) => inScope(rel, ctx.onlyFiles) && isSveltePath(rel)) || ctx.codeFiles.some((f) => inScope(f.path, ctx.onlyFiles) && hasSvelteRuneCue(f.code))

const addSfcFiles = (ctx: FrameworkVerifyContext, byPath: Map<string, string>): void => {
  for (const rel of ctx.allProjectPaths.filter((p) => inScope(p, ctx.onlyFiles) && isSvelteSfcPath(p))) {
    const text = ctx.project?.readFile(rel)
    if (text !== undefined) byPath.set(rel, text)
  }
}

const addCodeFiles = (ctx: FrameworkVerifyContext, byPath: Map<string, string>): void => {
  for (const f of ctx.codeFiles.filter((file) => inScope(file.path, ctx.onlyFiles) && isRelevantCodeFile(file.path, file.code))) {
    if (!byPath.has(f.path)) byPath.set(f.path, f.code)
  }
}

const collectSvelteSources = (ctx: FrameworkVerifyContext): readonly { readonly path: string; readonly code: string }[] => {
  const byPath = new Map<string, string>()
  addSfcFiles(ctx, byPath)
  addCodeFiles(ctx, byPath)
  return [...byPath.entries()].map(([path, code]) => ({ path, code }))
}

const severityFor = (ob: SvelteObligation): ReceiptFinding["severity"] => (ob.ruleId === "svelte/effect-missing-cleanup" ? "warning" : "error")

const recordVerified = (entry: SvelteVerifiedObligation, findings: ReceiptFinding[], proved: ReceiptClaim[], covered: Set<string>): void => {
  const { obligation, outcome, proofLevel } = entry
  covered.add(obligation.ruleId)
  if (outcome === "proved") {
    proved.push({
      ruleId: obligation.ruleId,
      subject: SVELTE_KERNEL_ID,
      property:
        `${obligation.ruleId} (${obligation.file}:${obligation.line})` +
        (obligation.stores?.length ? ` through stores at ${obligation.stores.map((line) => obligation.file + ":" + line).join(", ")}` : ""),
      level: proofLevel,
      detail: entry.verifiedDetail ?? obligation.message,
    })
    return
  }
  {
    const ce = outcome === "refuted" ? pickFrameworkCounterexample(entry.counterexample, obligation.counterexample) : entry.counterexample
    findings.push({
      severity: outcome === "unknown" ? "inconclusive" : severityFor(obligation),
      code: obligation.ruleId,
      location: `${obligation.file}:${obligation.line}`,
      message: formatFailureMessage(entry.verifiedDetail ?? obligation.message, ce),
      level: proofLevel,
      ...optCounterexample(ce),
    })
  }
}

const collectAllObligations = async (ts: typeof import("../../lang/ts"), ctx: FrameworkVerifyContext): Promise<readonly SvelteObligation[]> => {
  const types = await svelteTypeContext(ts, ctx)
  const obligations = await Promise.all(
    collectSvelteSources(ctx).map(async ({ path, code }) => {
      const component = isSvelteSfcPath(path) ? await readSvelteSfc(code, path, ctx.project?.rootDir) : undefined
      return await extractSvelteObligations(ts, path, code, types, component)
    })
  )
  return obligations.flat()
}

const verifySvelte = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyVerifyOutput()
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const obligations = await collectAllObligations(ts, ctx)
  const batch = await verifySvelteObligationsWithBayleaf(
    obligations.filter((ob) => ctx.enabledRuleIds?.has(ob.ruleId) ?? true),
    { ...makePluginComposeOpts(ctx, ctx.cache ?? createVcCache()), ...(ctx.skipSmt !== undefined ? { skipSmt: ctx.skipSmt } : {}) }
  )
  for (const entry of batch.verified) recordVerified(entry, findings, proved, coveredRuleIds)
  return { findings, proved, coveredRuleIds, trustBoundary: [] }
}

export const svelteFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "svelte",
  displayName: "Svelte 5",
  phase: "extract",
  packages: ["svelte"],
  kernels: [{ id: SVELTE_KERNEL_ID, moduleName: SVELTE_KERNEL_MODULE, specPath: "specs/frameworks/svelte/RunesKernel.dfy" }],
  rules: SVELTE_RULES,
  cue: hasSvelteCue,
  verify: verifySvelte,
}

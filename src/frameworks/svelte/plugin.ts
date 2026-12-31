// lemmascript-exempt(io-adapter): Built-in Svelte 5 framework plugin wrapping SFC extraction, rune AST analysis, and batched Bayleaf kernel verification.
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { SVELTE_KERNEL_ID, SVELTE_KERNEL_MODULE, verifySvelteObligationsWithBayleaf, type SvelteComposeOptions, type SvelteVerifiedObligation } from "./compose"
import { extractSvelteObligations, type SvelteObligation } from "./extract"
import { hasSvelteRuneCue, isSvelteRuneModulePath, isSvelteSfcPath } from "./sfc"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const isSveltePath = (rel: string): boolean => isSvelteSfcPath(rel) || isSvelteRuneModulePath(rel)
const isRelevantCodeFile = (path: string, code: string): boolean => isSveltePath(path) || hasSvelteRuneCue(code)

const SVELTE_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "svelte/effect-state-cycle",
    pack: "deep/svelte",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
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

const hasSvelteCue = (ctx: FrameworkVerifyContext): boolean =>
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

const optTimeout = (ctx: FrameworkVerifyContext): Partial<Pick<SvelteComposeOptions, "timeoutMs">> => (ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {})
const optSignal = (ctx: FrameworkVerifyContext): Partial<Pick<SvelteComposeOptions, "signal">> => (ctx.signal !== undefined ? { signal: ctx.signal } : {})
const optBackend = (ctx: FrameworkVerifyContext): Partial<Pick<SvelteComposeOptions, "backend">> => (ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {})

const makeComposeOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): SvelteComposeOptions => ({
  cache,
  ...optTimeout(ctx),
  ...optSignal(ctx),
  ...optBackend(ctx),
})

const levelFor = (outcome: SvelteVerifiedObligation["outcome"]): ProofLevel => (outcome === "unknown" ? "bounded-model-checked" : "smt-proved")
const severityFor = (ob: SvelteObligation): ReceiptFinding["severity"] => (ob.ruleId === "svelte/effect-missing-cleanup" ? "warning" : "error")
const formatFindingMessage = (ob: SvelteObligation): string => (ob.counterexample !== undefined ? `${ob.message} Counterexample: ${ob.counterexample}` : ob.message)

const recordVerified = (entry: SvelteVerifiedObligation, findings: ReceiptFinding[], proved: ReceiptClaim[], covered: Set<string>): void => {
  const { obligation, outcome } = entry
  covered.add(obligation.ruleId)
  if (obligation.status === "safe" && outcome === "proved") {
    proved.push({ subject: SVELTE_KERNEL_ID, property: `${obligation.ruleId} (${obligation.file}:${obligation.line})`, level: "smt-proved", detail: obligation.message })
    return
  }
  if (obligation.status === "violation") {
    findings.push({
      severity: severityFor(obligation),
      code: obligation.ruleId,
      location: `${obligation.file}:${obligation.line}`,
      message: formatFindingMessage(obligation),
      level: levelFor(outcome),
    })
  }
}

const collectAllObligations = (ts: typeof import("typescript"), ctx: FrameworkVerifyContext): readonly SvelteObligation[] =>
  collectSvelteSources(ctx).flatMap((src) => extractSvelteObligations(ts, src.path, src.code))

const verifySvelte = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  if (ts === undefined) return { findings, proved, coveredRuleIds, trustBoundary: [] }
  const obligations = collectAllObligations(ts, ctx)
  const batch = await verifySvelteObligationsWithBayleaf(obligations, makeComposeOpts(ctx, ctx.cache ?? createVcCache()))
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

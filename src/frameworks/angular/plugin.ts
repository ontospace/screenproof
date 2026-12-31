// lemmascript-exempt(io-adapter): Built-in Angular framework plugin wrapping Signals/OnPush/RxJS AST extraction and batched Bayleaf kernel verification.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import type { AngularVerifiedObligation } from "./compose"
import { hasAngularImportCue, type AngularObligation } from "./extract"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const isAngularFileInScope = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean => inScope(f.path, onlyFiles) && hasAngularImportCue(f.code)

const ANGULAR_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "angular/subscription-lifecycle-leak",
    pack: "angular",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "RxJS subscription missing destroy cleanup",
    remediation: "Pipe through takeUntilDestroyed() / takeUntil(destroy$), register with DestroyRef.onDestroy, or unsubscribe in ngOnDestroy().",
  },
  {
    id: "angular/computed-impure-write",
    pack: "angular",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Signal mutated inside computed() (NG0600)",
    remediation: "Keep computed() pure; move signal writes into event handlers or guarded effects.",
  },
  {
    id: "angular/effect-signal-cycle",
    pack: "angular",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "effect() forms an unguarded signal read/write cycle",
    remediation: "Wrap reads or writes in untracked() or guard the write with a converging condition.",
  },
  {
    id: "angular/onpush-inplace-mutation-bailout",
    pack: "angular",
    category: "correctness",
    severity: "warning",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "In-place mutation under ChangeDetectionStrategy.OnPush",
    remediation: "Emit a new array/object reference (spread, slice, map, or immutable signal.update) so OnPush detects the change.",
  },
  {
    id: "angular/unbounded-mergemap-state-race",
    pack: "angular",
    category: "correctness",
    severity: "warning",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "mergeMap writes shared component state with stale-overwrite race",
    remediation: "Replace mergeMap with switchMap (cancel prior request) or exhaustMap (ignore overlapping triggers).",
  },
]

const findingSeverity = (ruleId: string): ReceiptFinding["severity"] => {
  const match = ANGULAR_RULES.find((r) => r.id === ruleId)
  return match?.severity === "warning" ? "warning" : "error"
}
const hasAngularCue = (ctx: FrameworkVerifyContext): boolean => ctx.codeFiles.some((f) => hasAngularImportCue(f.code))

const makeComposeOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./compose").AngularComposeOptions => ({
  cache,
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
})

const pushVerified = (entry: AngularVerifiedObligation, findings: ReceiptFinding[], proved: ReceiptClaim[], covered: Set<string>): void => {
  const ob = entry.obligation
  covered.add(ob.ruleId)
  if (ob.safe) {
    proved.push({ subject: ob.ruleId, property: ob.detail, level: entry.proofLevel, detail: `Checked ${entry.memberName} against angular/SignalsRxKernel.` })
    return
  }
  findings.push({
    severity: findingSeverity(ob.ruleId),
    code: ob.ruleId,
    location: `${ob.file}:${ob.line}`,
    message: ob.detail,
    level: entry.proofLevel,
    ...(ob.counterexample !== undefined ? { counterexample: ob.counterexample } : {}),
  })
}

const extractFile = (
  ts: typeof import("typescript"),
  f: FrameworkSourceFile,
  ctx: FrameworkVerifyContext,
  getCachedAst: typeof import("../../verify/ast-utils").getCachedAst,
  extractAngularObligationsFromAst: typeof import("./extract").extractAngularObligationsFromAst
): readonly AngularObligation[] => extractAngularObligationsFromAst(ts, f.sourceFile ?? getCachedAst(ts, ctx.astCache, f.path, f.code), f.path).obligations

const collectVerifiedOutput = (verified: readonly AngularVerifiedObligation[]): FrameworkVerifyOutput => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  for (const entry of verified) pushVerified(entry, findings, proved, coveredRuleIds)
  return { findings, proved, coveredRuleIds, trustBoundary: [] }
}

const EMPTY_OUTPUT = (): FrameworkVerifyOutput => ({ findings: [], proved: [], coveredRuleIds: new Set<string>(), trustBoundary: [] })

const verifyAngular = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const [{ loadTypeScript, getCachedAst }, { createVcCache }, { extractAngularObligationsFromAst }, { verifyAngularBatchWithBayleaf }] = await Promise.all([
    import("../../verify/ast-utils"),
    import("../../verify/cache"),
    import("./extract"),
    import("./compose"),
  ])
  const ts = await loadTypeScript()
  if (ts === undefined) return EMPTY_OUTPUT()
  const obligations = ctx.codeFiles.filter((f) => isAngularFileInScope(f, ctx.onlyFiles)).flatMap((f) => extractFile(ts, f, ctx, getCachedAst, extractAngularObligationsFromAst))
  if (obligations.length === 0) return EMPTY_OUTPUT()
  const batch = await verifyAngularBatchWithBayleaf(obligations, makeComposeOpts(ctx, ctx.cache ?? createVcCache()))
  return collectVerifiedOutput(batch.verified)
}

export const angularFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "angular",
  displayName: "Angular",
  phase: "extract",
  packages: ["@angular/core"],
  kernels: [{ id: "angular/SignalsRxKernel", moduleName: "AngularSignalsRxKernel", specPath: "specs/frameworks/angular/SignalsRxKernel.dfy" }],
  rules: ANGULAR_RULES,
  cue: hasAngularCue,
  verify: verifyAngular,
}

// lemmascript-exempt(io-adapter): Built-in SolidJS framework plugin wrapping reactive AST extraction and batched Bayleaf kernel verification.
import type { FrameworkPlugin, FrameworkRuleSpec, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import type { SolidComposeOptions } from "./compose"
import { hasSolidImportCue, type SolidObligation } from "./extract"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

const isSolidFile = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean => inScope(f.path, onlyFiles) && hasSolidImportCue(f.code)

const SOLID_RULES: readonly FrameworkRuleSpec[] = [
  {
    id: "solid/props-destructure-reactivity-loss",
    pack: "solid",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Destructuring props or reading signals at top level breaks SolidJS reactivity",
    remediation: "Access props.foo and call signal getters inside JSX, createMemo, or createEffect instead of destructuring or reading once at component mount.",
  },
  {
    id: "solid/effect-signal-cycle",
    pack: "solid",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "createEffect forms an unguarded signal read/write cycle",
    remediation: "Wrap non-tracking reads in untrack() or add a converging guard before calling the signal setter inside createEffect.",
  },
  {
    id: "solid/memo-impure-write",
    pack: "solid",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "createMemo calls a signal setter during derivation",
    remediation: "Keep createMemo pure and move state writes into createEffect or an event handler.",
  },
  {
    id: "solid/async-owner-loss",
    pack: "solid",
    category: "correctness",
    severity: "error",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "Signal read or onCleanup after await executes with null SolidJS Owner",
    remediation: "Read signals and register onCleanup synchronously before the first await inside createEffect or createMemo.",
  },
  {
    id: "solid/effect-missing-cleanup",
    pack: "solid",
    category: "correctness",
    severity: "warning",
    proofLevel: "smt-proved",
    needs: ["ast", "bayleaf"],
    title: "createEffect acquires a timer, listener, or subscription without onCleanup",
    remediation: "Register teardown with onCleanup() inside createEffect whenever starting timers, listeners, or subscriptions.",
  },
]

const hasSolidCue = (ctx: FrameworkVerifyContext): boolean => ctx.codeFiles.some((f) => isSolidFile(f, ctx.onlyFiles))

const makeSolidOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): SolidComposeOptions => ({
  cache,
  ...(ctx.timeoutMs !== undefined ? { timeoutMs: ctx.timeoutMs } : {}),
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
})

const collectObligations = async (ctx: FrameworkVerifyContext, ts: typeof import("typescript")): Promise<readonly SolidObligation[]> => {
  const { getCachedAst } = await import("../../verify/ast-utils")
  const { extractSolidFromSourceFile } = await import("./extract")
  const files = ctx.codeFiles.filter((file) => isSolidFile(file, ctx.onlyFiles))
  return files.flatMap((f) => extractSolidFromSourceFile(ts, f.path, f.sourceFile ?? getCachedAst(ts, ctx.astCache, f.path, f.code)).obligations)
}

const verifySolid = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const { verifySolidObligationsWithBayleaf } = await import("./compose")
  const ts = await loadTypeScript()
  const coveredRuleIds = new Set<string>()
  if (ts === undefined) return { findings: [], proved: [], coveredRuleIds, trustBoundary: [] }
  const obligations = await collectObligations(ctx, ts)
  const report = await verifySolidObligationsWithBayleaf(obligations, makeSolidOpts(ctx, ctx.cache ?? createVcCache()))
  for (const ob of obligations) coveredRuleIds.add(ob.ruleId)
  return { findings: report.findings, proved: report.proved, coveredRuleIds, trustBoundary: [] }
}

export const solidFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "solid",
  displayName: "SolidJS",
  phase: "extract",
  packages: ["solid-js"],
  kernels: [{ id: "solid/SignalsKernel", moduleName: "SolidSignalsKernel", specPath: "specs/frameworks/solid/SignalsKernel.dfy" }],
  rules: SOLID_RULES,
  cue: hasSolidCue,
  verify: verifySolid,
}

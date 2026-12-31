// lemmascript-exempt(io-adapter): Built-in SolidJS framework plugin wrapping reactive AST extraction and batched Bayleaf kernel verification.
import type { FrameworkCatalogRule, FrameworkPlugin, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import type { SolidComposeOptions } from "./compose"
import { hasSolidImportCue, type SolidObligation } from "./extract"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)

const isSolidFile = (f: FrameworkSourceFile, onlyFiles: ReadonlySet<string> | undefined): boolean => inScope(f.path, onlyFiles) && hasSolidImportCue(f.code)

const SOLID_RULES: readonly FrameworkCatalogRule[] = [
  [
    "solid/props-destructure-reactivity-loss",
    "solid",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Destructuring props or reading signals at top level breaks SolidJS reactivity",
    "Access props.foo and call signal getters inside JSX, createMemo, or createEffect instead of destructuring or reading once at component mount.",
  ],
  [
    "solid/effect-signal-cycle",
    "solid",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "createEffect forms an unguarded signal read/write cycle",
    "Wrap non-tracking reads in untrack() or add a converging guard before calling the signal setter inside createEffect.",
  ],
  [
    "solid/memo-impure-write",
    "solid",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "createMemo calls a signal setter during derivation",
    "Keep createMemo pure and move state writes into createEffect or an event handler.",
  ],
  [
    "solid/async-owner-loss",
    "solid",
    "correctness",
    "error",
    "smt-proved",
    ["ast", "bayleaf"],
    "Signal read or onCleanup after await executes with null SolidJS Owner",
    "Read signals and register onCleanup synchronously before the first await inside createEffect or createMemo.",
  ],
  [
    "solid/effect-missing-cleanup",
    "solid",
    "correctness",
    "warning",
    "smt-proved",
    ["ast", "bayleaf"],
    "createEffect acquires a timer, listener, or subscription without onCleanup",
    "Register teardown with onCleanup() inside createEffect whenever starting timers, listeners, or subscriptions.",
  ],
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
  id: "solid",
  displayName: "SolidJS",
  phase: "extract",
  packages: ["solid-js"],
  kernels: [{ id: "solid/SignalsKernel", moduleName: "SolidSignalsKernel", specPath: "specs/frameworks/solid/SignalsKernel.dfy" }],
  rules: SOLID_RULES,
  cue: hasSolidCue,
  verify: verifySolid,
}

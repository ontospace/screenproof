// lemmascript-exempt(io-adapter): Built-in Effect UI framework plugin wrapping Effect extraction and Bayleaf kernel verification.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const isEffectImport = (code: string): boolean => code.includes('"effect') || code.includes("'effect") || code.includes("@effect/")
const toSev = (sev: string): ReceiptFinding["severity"] => (sev === "error" ? "error" : "warning")

const pushOutcome = (
  ok: boolean,
  kernelId: string,
  property: string,
  diagnostic: import("../../kernel/types").RuleDiagnostic | undefined,
  filePath: string,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[]
): void => {
  if (ok) {
    proved.push({ subject: kernelId, property, level: "smt-proved", detail: `Verified against ${kernelId}.` })
    return
  }
  if (diagnostic === undefined) return
  findings.push({
    severity: toSev(diagnostic.severity),
    code: diagnostic.ruleId,
    location: `${filePath}:${diagnostic.location}`,
    message: diagnostic.message,
    level: diagnostic.proofLevel,
  })
}

const hasEffectCue = (ctx: FrameworkVerifyContext): boolean => ctx.project?.frameworks?.includes("effect") === true || ctx.codeFiles.some((f) => isEffectImport(f.code))

const runEffectSpec = async (
  spec: import("../../effect/ui-types").EffectUiSpec,
  filePath: string,
  composeOpts: import("./compose").EffectComposeOptions,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[]
): Promise<void> => {
  const { verifyEffectUi } = await import("../../effect/ui-verifier")
  const { verifyEffectSpecWithBayleaf } = await import("./compose")
  for (const ef of verifyEffectUi(spec).diagnostics) {
    findings.push({ severity: toSev(ef.severity), code: ef.ruleId, location: `${filePath}:${ef.location}`, message: ef.message, level: ef.proofLevel })
  }
  const bl = await verifyEffectSpecWithBayleaf(spec, composeOpts)
  for (const ob of bl.obligations) pushOutcome(ob.result.ok, ob.kernelId, ob.property, ob.diagnostic, filePath, findings, proved)
}

const verifyEffectFile = async (
  f: import("../types").FrameworkSourceFile,
  ts: typeof import("typescript"),
  ctx: FrameworkVerifyContext,
  composeOpts: import("./compose").EffectComposeOptions,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[]
): Promise<boolean> => {
  const { extractEffectUi } = await import("../../extract/index")
  const { getCachedAst } = await import("../../verify/ast-utils")
  const extracted = await extractEffectUi({ source: f.code, filePath: f.path, ts, sourceFile: f.sourceFile ?? getCachedAst(ts, ctx.astCache, f.path, f.code) })
  for (const h of extracted.hazards) {
    findings.push({ severity: "warning", code: `effect/${h.code}`, location: `${h.file}:${h.line}`, message: h.message, level: "static-ir-proved" })
  }
  if (extracted.spec !== undefined) await runEffectSpec(extracted.spec, f.path, composeOpts, findings, proved)
  return extracted.spec !== undefined || extracted.hazards.length > 0
}

const recordEffectSummary = (effCount: number, findings: readonly ReceiptFinding[], proved: ReceiptClaim[], coveredRuleIds: Set<string>): void => {
  if (effCount === 0) return
  coveredRuleIds.add("effect/ui")
  if (!findings.some((d) => d.code.startsWith("effect/") && d.severity === "error")) {
    proved.push({ subject: "effect/ui", property: `Effect UI verification (${effCount} file(s))`, level: "model-checked", detail: "Extracted via src/extract/effect-ui." })
  }
}

const makeEffectOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./compose").EffectComposeOptions => ({
  cache,
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
})

const verifyEffect = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  if (ts === undefined) return { findings, proved, coveredRuleIds, trustBoundary: [] }
  const composeOpts = makeEffectOpts(ctx, ctx.cache ?? createVcCache())
  let effCount = 0
  for (const f of ctx.codeFiles.filter((file) => inScope(file.path, ctx.onlyFiles) && isEffectImport(file.code))) {
    if (await verifyEffectFile(f, ts, ctx, composeOpts, findings, proved)) effCount += 1
  }
  recordEffectSummary(effCount, findings, proved, coveredRuleIds)
  return { findings, proved, coveredRuleIds, trustBoundary: [] }
}

export const effectFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "effect",
  displayName: "Effect UI",
  phase: "extract",
  packages: ["effect"],
  kernels: [
    { id: "effect/CommandConcurrency", moduleName: "EffectCommandConcurrency" },
    { id: "effect/StreamAndQuery", moduleName: "EffectStreamAndQuery" },
  ],
  rules: [],
  cue: hasEffectCue,
  verify: verifyEffect,
}

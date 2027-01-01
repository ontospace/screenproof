// Built-in Effect UI framework plugin wrapping Effect extraction and Bayleaf kernel verification.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import { inScope, makePluginComposeOpts, pushKernelOutcome, toFindingSeverity } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"

const EFFECT_IMPORT_RE = /\bfrom\s+["'](?:effect(?:\/[^"']*)?|@effect\/[^"']+)["']|\bimport\s+["'](?:effect(?:\/[^"']*)?|@effect\/[^"']+)["']/
const isEffectImport = (code: string): boolean => EFFECT_IMPORT_RE.test(code)

const resolveSubjectLine = (subject: string, subjectLines: Readonly<Record<string, number>>): number => {
  const direct = subjectLines[subject]
  if (direct !== undefined) return direct
  const colonIdx = subject.indexOf(":")
  if (colonIdx >= 0) {
    const prefix = subject.slice(0, colonIdx)
    const fromPrefix = subjectLines[prefix]
    if (fromPrefix !== undefined) return fromPrefix
  }
  const lineSuffix = /:(\d+)$/.exec(subject)
  if (lineSuffix?.[1] !== undefined) return Number(lineSuffix[1])
  const first = Object.values(subjectLines)[0]
  return first ?? 1
}

const pushOutcome = (
  ob: import("./compose").EffectKernelObligation,
  filePath: string,
  subjectLines: Readonly<Record<string, number>>,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[]
): void => {
  const line = resolveSubjectLine(ob.subject, subjectLines)
  pushKernelOutcome(
    {
      ok: ob.result.ok,
      kernelId: ob.kernelId,
      property: ob.property,
      result: ob.result,
      ...(ob.diagnostic !== undefined ? { diagnostic: ob.diagnostic } : {}),
      locationOverride: `${filePath}:${line}`,
      provedDetail: `Verified extracted Effect model against ${ob.kernelId} via Bayleaf.`,
      checkedDetail: `Checked extracted Effect metadata against ${ob.kernelId} specification.`,
    },
    findings,
    proved
  )
}

const hasEffectCue = (ctx: FrameworkVerifyContext): boolean => ctx.project?.frameworks?.includes("effect") === true || ctx.codeFiles.some((f) => isEffectImport(f.code))

const runEffectSpec = async (
  spec: import("../../effect/ui-types").EffectUiSpec,
  filePath: string,
  subjectLines: Readonly<Record<string, number>>,
  composeOpts: import("./compose").EffectComposeOptions,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[]
): Promise<void> => {
  const { verifyEffectUi } = await import("../../effect/ui-verifier")
  const { verifyEffectSpecWithBayleaf } = await import("./compose")
  const rawDiags = verifyEffectUi(spec).diagnostics
  const nonTerminalStreams = new Set(rawDiags.filter((d) => d.ruleId === "screenproof/effect-stream-revocation-not-terminal").map((d) => d.location))
  for (const ef of rawDiags) {
    if (
      ef.ruleId === "screenproof/effect-stream-statechart" &&
      nonTerminalStreams.has(ef.location) &&
      ef.message.includes('Atomic state "revoked" has no direct or inherited outgoing transition')
    ) {
      continue
    }
    const line = resolveSubjectLine(ef.location, subjectLines)
    findings.push({ severity: toFindingSeverity(ef.severity), code: ef.ruleId, location: `${filePath}:${line}`, message: ef.message, level: ef.proofLevel })
  }
  const bl = await verifyEffectSpecWithBayleaf(spec, composeOpts)
  for (const ob of bl.obligations) pushOutcome(ob, filePath, subjectLines, findings, proved)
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
  if (extracted.spec !== undefined) await runEffectSpec(extracted.spec, f.path, extracted.subjectLines ?? {}, composeOpts, findings, proved)
  return extracted.importsEffect && extracted.spec !== undefined
}

const recordEffectSummary = (effCount: number, findings: readonly ReceiptFinding[], proved: ReceiptClaim[], coveredRuleIds: Set<string>): void => {
  if (effCount === 0) return
  coveredRuleIds.add("effect/ui")
  if (!findings.some((d) => d.code.startsWith("effect/") && d.severity === "error")) {
    proved.push({ subject: "effect/ui", property: `Effect UI verification (${effCount} file(s))`, level: "model-checked", detail: "Extracted via src/extract/effect-ui." })
  }
}

const verifyEffect = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createVcCache } = await import("../../verify/cache")
  const ts = await loadTypeScript()
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  if (ts === undefined) return { findings, proved, coveredRuleIds, trustBoundary: [] }
  const composeOpts = makePluginComposeOpts(ctx, ctx.cache ?? createVcCache())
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

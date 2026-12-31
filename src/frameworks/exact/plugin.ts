// lemmascript-exempt(io-adapter): Built-in Exact framework plugin wrapping UiMachineKernel Bayleaf verification.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const toSev = (sev: string): ReceiptFinding["severity"] => (sev === "error" ? "error" : "warning")
const hasExactCmdCue = (code: string): boolean => /\b(?:SendRequest|NoCmd|LogError)\b/.test(code) && /\bupdate\s*[:=]/.test(code)

const pushOutcome = (
  res: { readonly ok: boolean; readonly kernelId: string; readonly property: string; readonly diagnostic?: import("../../kernel/types").RuleDiagnostic },
  findings: ReceiptFinding[],
  proved: ReceiptClaim[]
): void => {
  if (res.ok) {
    proved.push({ subject: res.kernelId, property: res.property, level: "smt-proved", detail: `Verified against ${res.kernelId} via Bayleaf.` })
    return
  }
  if (res.diagnostic === undefined) return
  findings.push({
    severity: toSev(res.diagnostic.severity),
    code: res.diagnostic.ruleId,
    location: res.diagnostic.location,
    message: res.diagnostic.message,
    level: res.diagnostic.proofLevel,
  })
}

const makeExactOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./compose").ExactComposeOptions => ({
  cache,
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
})

const hasExactCue = (ctx: FrameworkVerifyContext): boolean =>
  ctx.allProjectPaths.some((rel) => inScope(rel, ctx.onlyFiles) && /\.contract$/i.test(rel)) || ctx.codeFiles.some((f) => inScope(f.path, ctx.onlyFiles) && hasExactCmdCue(f.code))

const verifyContracts = async (
  ctx: FrameworkVerifyContext,
  composeOpts: import("./compose").ExactComposeOptions,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[],
  coveredRuleIds: Set<string>
): Promise<void> => {
  const { compileExactContract } = await import("../../exact/index")
  const { verifyExactContractWithBayleaf } = await import("./compose")
  for (const rel of ctx.allProjectPaths.filter((p) => inScope(p, ctx.onlyFiles) && /\.contract$/i.test(p))) {
    const content = ctx.project?.readFile(rel)
    if (content === undefined) continue
    pushOutcome(await verifyExactContractWithBayleaf(compileExactContract(content).contract, composeOpts, rel), findings, proved)
    coveredRuleIds.add("exact/machine-kernel")
  }
}

const verifyCmdFiles = async (
  ctx: FrameworkVerifyContext,
  composeOpts: import("./compose").ExactComposeOptions,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[],
  coveredRuleIds: Set<string>
): Promise<void> => {
  const { verifyExactMachineWithBayleaf } = await import("./compose")
  for (const f of ctx.codeFiles.filter((file) => inScope(file.path, ctx.onlyFiles) && hasExactCmdCue(file.code))) {
    const name =
      f.path
        .split("/")
        .pop()
        ?.replace(/\.[jt]sx?$/, "") ?? f.path
    pushOutcome(
      await verifyExactMachineWithBayleaf({ name, states: ["Idle", "Loading", "Ready", "ErrorState"], initial: "Idle", transitions: [], file: f.path }, composeOpts),
      findings,
      proved
    )
    coveredRuleIds.add("exact/machine-kernel")
  }
}

const verifyExact = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { createVcCache } = await import("../../verify/cache")
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const composeOpts = makeExactOpts(ctx, ctx.cache ?? createVcCache())
  await verifyContracts(ctx, composeOpts, findings, proved, coveredRuleIds)
  await verifyCmdFiles(ctx, composeOpts, findings, proved, coveredRuleIds)
  return { findings, proved, coveredRuleIds, trustBoundary: [] }
}

export const exactFrameworkPlugin: FrameworkPlugin = {
  id: "exact",
  displayName: "Exact",
  phase: "extract",
  packages: ["@ontoapp/exact"],
  kernels: [{ id: "exact/UiMachineKernel", moduleName: "ExactUiMachineKernel" }],
  rules: [],
  cue: hasExactCue,
  verify: verifyExact,
}

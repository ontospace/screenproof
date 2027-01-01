// Built-in Exact framework plugin wrapping UiMachineKernel Bayleaf verification.
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import { inScope, makePluginComposeOpts, pushKernelOutcome } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"

const hasExactCmdCue = (code: string): boolean => /\b(?:SendRequest|NoCmd|LogError)\b/.test(code) && /\bupdate\s*[:=]/.test(code)

const pushOutcome = (res: import("./compose").ExactKernelComposeResult, findings: ReceiptFinding[], proved: ReceiptClaim[]): void => {
  pushKernelOutcome(
    {
      ...res,
      provedDetail: `Verified extracted Exact transition machine against ${res.kernelId} via Bayleaf.`,
      checkedDetail: `Checked extracted Exact descriptor against ${res.kernelId} specification.`,
    },
    findings,
    proved
  )
}

const hasExactCue = (ctx: FrameworkVerifyContext): boolean =>
  ctx.allProjectPaths.some((rel) => inScope(rel, ctx.onlyFiles) && /\.contract$/i.test(rel)) || ctx.codeFiles.some((f) => inScope(f.path, ctx.onlyFiles) && hasExactCmdCue(f.code))

const verifyContracts = async (
  ctx: FrameworkVerifyContext,
  composeOpts: import("./compose").ExactComposeOptions,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[],
  coveredRuleIds: Set<string>,
  trustBoundary: TrustBoundaryItem[]
): Promise<void> => {
  const { compileExactContract } = await import("../../exact/index")
  const { verifyExactContractWithBayleaf } = await import("./compose")
  for (const rel of ctx.allProjectPaths.filter((p) => inScope(p, ctx.onlyFiles) && /\.contract$/i.test(p))) {
    const content = ctx.project?.readFile(rel)
    if (content === undefined) continue
    const compiled = compileExactContract(content)
    const hasBody = compiled.contract.nodes.length > 0 || compiled.contract.transitions.length > 0
    if (!compiled.ok || compiled.contract.hasContractHeader !== true || compiled.diagnostics.length > 0 || !hasBody) {
      const reason =
        compiled.contract.hasContractHeader !== true
          ? `Skipped Exact verification for "${rel}": missing valid Exact 0.x \`contract <Name> 0.x\` header.`
          : compiled.diagnostics.length > 0
            ? `Skipped Exact verification for "${rel}": contract emitted ${compiled.diagnostics.length} parse diagnostic(s).`
            : `Skipped Exact verification for "${rel}": contract declares no states or transitions.`
      trustBoundary.push({
        surface: rel,
        reason,
        mitigation: "Use Exact 0.x syntax with a `contract <Name> 0.x` header and no unmodeled directives to enable UiMachineKernel verification.",
      })
      continue
    }
    pushOutcome(await verifyExactContractWithBayleaf(compiled.contract, composeOpts, rel), findings, proved)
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
  const { extractExactMachinesFromSource, verifyExactMachineWithBayleaf } = await import("./compose")
  for (const f of ctx.codeFiles.filter((file) => inScope(file.path, ctx.onlyFiles) && hasExactCmdCue(file.code))) {
    const machines = await extractExactMachinesFromSource(f.path, f.code)
    for (const machine of machines) {
      pushOutcome(await verifyExactMachineWithBayleaf(machine, composeOpts), findings, proved)
      coveredRuleIds.add("exact/machine-kernel")
    }
  }
}

const verifyExact = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { createVcCache } = await import("../../verify/cache")
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const trustBoundary: TrustBoundaryItem[] = []
  const composeOpts = makePluginComposeOpts(ctx, ctx.cache ?? createVcCache())
  await verifyContracts(ctx, composeOpts, findings, proved, coveredRuleIds, trustBoundary)
  await verifyCmdFiles(ctx, composeOpts, findings, proved, coveredRuleIds)
  return { findings, proved, coveredRuleIds, trustBoundary }
}

export const exactFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "exact",
  displayName: "Exact",
  phase: "extract",
  packages: ["@ontoapp/exact"],
  kernels: [{ id: "exact/UiMachineKernel", moduleName: "ExactUiMachineKernel" }],
  rules: [],
  cue: hasExactCue,
  verify: verifyExact,
}

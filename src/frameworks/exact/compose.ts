// Compose Exact contract or TypeScript reducer dispatch with the Exact UI kernel.
import type { ExactContract } from "../../exact/index"
import { safeDafnyIdent, type FrameworkComposeOptions } from "../compose-helpers"
import { composeProof, exactRule, missingProof, type ExpoKernelComposeResult } from "../expo/proof"
import { lowerExactSource } from "./lower"
import type { ExactMachineKernelInput } from "./model"
import { termInput } from "./terms"

export { extractExactMachinesFromSource } from "./extract"
export type { ExactCmdKind, ExactMachineKernelInput, ExactTransitionInput } from "./model"
export type ExactComposeOptions = FrameworkComposeOptions
export type ExactKernelComposeResult = ExpoKernelComposeResult
export type ExactPhaseRole = "Idle" | "Loading" | "Ready" | "ErrorState"

/** An Exact contract declares the state domain, transitions, actions and guards independently. */
export const exactContractToKernelInput = (contract: ExactContract, file?: string): ExactMachineKernelInput => {
  const effects = new Set(contract.responseTransitions ?? [])
  const extractionIssues = [
    ...(contract.proofIssues ?? []),
    ...(contract.hasContractHeader === false ? ["The Exact contract is missing a valid 0.x header."] : []),
    ...(contract.explicitInitial === false ? ["The Exact contract is missing its initial state declaration."] : []),
    ...(contract.nodes.some((node) => node.kind === "compound" || node.kind === "parallel") ? ["Exact compound and parallel states need a hierarchical dispatch model."] : []),
  ]
  return {
    name: contract.name,
    states: contract.nodes.map((state) => state.id),
    initial: contract.initial,
    semantics: "contract",
    errorStates: contract.errorStates,
    terminalStates: contract.nodes.filter((n) => n.isTerminal === true).map((n) => n.id),
    transitions: contract.transitions.map((tx) => ({
      id: tx.id,
      from: tx.from,
      to: tx.to,
      event: tx.event,
      ...(tx.guard === undefined ? {} : { guard: tx.guard }),
      ...(tx.actionKey === undefined ? {} : { action: tx.actionKey, emitsCmd: true }),
      ...(effects.has(tx.id) ? { response: { request: termInput("reqId"), pending: termInput("pendingReq") } } : {}),
    })),
    ...(extractionIssues.length === 0 ? {} : { extractionIssues }),
    ...(file === undefined ? {} : { file }),
  }
}

export const lowerExactMachineToDafny = (input: ExactMachineKernelInput): string => {
  const module = `ExactMachine_${safeDafnyIdent(input.name, "machine")}`
  const lowered = lowerExactSource(module, input)
  return "source" in lowered ? lowered.source : ""
}

const verifyModel = async (left: ExactMachineKernelInput, opts: ExactComposeOptions, right?: ExactMachineKernelInput): Promise<ExactKernelComposeResult> => {
  const name = right === undefined ? left.name : `${left.name}_${right.name}`
  const module = `Exact${right === undefined ? "Machine" : "Product"}_${safeDafnyIdent(name, "machine")}`
  const ruleId = right === undefined ? exactRule : "screenproof/exact-kernel-product"
  const subject = right === undefined ? (left.file ?? left.name) : `${left.file ?? left.name} × ${right.file ?? right.name}`
  const property =
    right !== undefined
      ? "Exact product dispatch preserves the declared state domains and frame isolation"
      : left.transitions.length === 0
        ? "Exact initialization selects a declared state"
        : "Exact initialization and dispatch remain in the declared state model, with guarded commands and declared responses"
  const id = { kernelId: "exact/UiMachineKernel", subject, property, ruleId }
  const lowered = lowerExactSource(module, left, right)
  if ("reason" in lowered) return missingProof(id, "ExactUiMachineKernel", lowered.reason)
  const result = await composeProof(id, module, lowered.source, lowered.obligations, opts)
  if (result.result.status === "refuted" && result.witness === undefined) {
    return missingProof(id, "ExactUiMachineKernel", "Bayleaf reported a failure, but no replayable state and event were found in the extracted Exact model.")
  }
  return result
}

export const verifyExactMachineWithBayleaf = (input: ExactMachineKernelInput, opts: ExactComposeOptions = {}): Promise<ExactKernelComposeResult> => verifyModel(input, opts)

export const verifyExactContractWithBayleaf = (contract: ExactContract, opts: ExactComposeOptions = {}, file?: string): Promise<ExactKernelComposeResult> =>
  verifyModel(exactContractToKernelInput(contract, file), opts)

export const verifyExactProductWithBayleaf = (left: ExactMachineKernelInput, right: ExactMachineKernelInput, opts: ExactComposeOptions = {}): Promise<ExactKernelComposeResult> =>
  verifyModel(left, opts, right)

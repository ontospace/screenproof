// Composes user Dafny check modules with Screenproof's verified framework kernels via Bayleaf symbol filtering.
import { existsSync, readFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"
import { fileURLToPath } from "node:url"
import { getAllFrameworkKernelSpecs } from "../frameworks/registry"
import type { EngineReceipt, ProofLevel } from "../receipt"
import { proveDafnyWithBayleaf, type BayleafBackend, type BayleafMemberOutcome } from "./bayleaf"
import type { VcCache } from "./cache"
import { sanitizeSolverCounterexample } from "./counterexample-human"
import { checkDafnyVacuity } from "./vacuity"

export type BuiltinKernelId =
  | "react/UpdateQueue"
  | "react/RenderCommit"
  | "react/ExternalStore"
  | "react/TransitionsSuspense"
  | "react/ReconcileHydration"
  | "expo/NavigationLifecycle"
  | "expo/OfflineSync"
  | "effect/CommandConcurrency"
  | "effect/StreamAndQuery"
  | "exact/UiMachineKernel"
  | "vue/ReactivityKernel"
  | "svelte/RunesKernel"
  | "solid/SignalsKernel"
  | "angular/SignalsRxKernel"
  | "nextjs/ServerKernel"
  | "http/MiddlewareAuthKernel"
  | "db/TransactionKernel"
  | "prisma/PrismaKernel"
  | "web/DomLayoutFocusKernel"
  | "web/SecurityActivationPolicyKernel"
  | "web/EventLoopCausalityKernel"
  | "web/FetchStreamsAbortKernel"
  | "web/StorageWorkerMemoryKernel"
  | "web/NavigationHistoryFormsKernel"
  | "node/NodeHostStreamsKernel"
  | "web/JsRuntimeSemanticsKernel"

export type KernelId = BuiltinKernelId | (string & {})

export const KERNEL_MODULE_NAMES: Readonly<Record<BuiltinKernelId, string>> = {
  "react/UpdateQueue": "ReactUpdateQueue",
  "react/RenderCommit": "ReactRenderCommit",
  "react/ExternalStore": "ReactExternalStore",
  "react/TransitionsSuspense": "ReactTransitionsSuspense",
  "react/ReconcileHydration": "ReactReconcileHydration",
  "expo/NavigationLifecycle": "ExpoNavigationLifecycle",
  "expo/OfflineSync": "ExpoOfflineSync",
  "effect/CommandConcurrency": "EffectCommandConcurrency",
  "effect/StreamAndQuery": "EffectStreamAndQuery",
  "exact/UiMachineKernel": "ExactUiMachineKernel",
  "vue/ReactivityKernel": "VueReactivityKernel",
  "svelte/RunesKernel": "SvelteRunesKernel",
  "solid/SignalsKernel": "SolidSignalsKernel",
  "angular/SignalsRxKernel": "AngularSignalsRxKernel",
  "nextjs/ServerKernel": "NextjsServerKernel",
  "http/MiddlewareAuthKernel": "HttpMiddlewareAuthKernel",
  "db/TransactionKernel": "DbTransactionKernel",
  "prisma/PrismaKernel": "PrismaKernel",
  "web/DomLayoutFocusKernel": "WebDomLayoutFocusKernel",
  "web/SecurityActivationPolicyKernel": "WebSecurityActivationPolicyKernel",
  "web/EventLoopCausalityKernel": "WebEventLoopCausalityKernel",
  "web/FetchStreamsAbortKernel": "WebFetchStreamsAbortKernel",
  "web/StorageWorkerMemoryKernel": "WebStorageWorkerMemoryKernel",
  "web/NavigationHistoryFormsKernel": "WebNavigationHistoryFormsKernel",
  "node/NodeHostStreamsKernel": "NodeHostStreamsKernel",
  "web/JsRuntimeSemanticsKernel": "WebJsRuntimeSemanticsKernel",
}

export interface ComposeKernelOptions {
  readonly kernelId: KernelId
  readonly userModuleName: string
  readonly userModuleSource: string
  readonly fileName?: string
  readonly ruleId?: string
  readonly timeoutMs?: number
  readonly seed?: number
  readonly backend?: BayleafBackend
  readonly bayleafPath?: string
  readonly z3Path?: string
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface ComposeKernelResult {
  readonly ok: boolean
  readonly status: "proved" | "refuted" | "vacuous" | "timeout" | "unknown" | "unavailable"
  readonly level: ProofLevel | "unverified"
  readonly kernelId: KernelId
  readonly kernelModule: string
  readonly members: readonly BayleafMemberOutcome[]
  readonly failedMembers: readonly BayleafMemberOutcome[]
  readonly counterexample?: string
  readonly reason?: string
  readonly receipt?: EngineReceipt
  readonly backendUsed?: "native" | "wasm"
  readonly cached?: boolean
  readonly durationMs: number
}

const kernelCache = new Map<KernelId, string>()

export const resolveKernelModuleName = (kernelId: KernelId): string => {
  const registered = getAllFrameworkKernelSpecs().find((k) => k.id === kernelId)
  if (registered !== undefined) return registered.moduleName
  const builtin = (KERNEL_MODULE_NAMES as Readonly<Record<string, string>>)[kernelId]
  if (builtin !== undefined) return builtin
  throw new Error(`Unknown framework kernel "${kernelId}"`)
}

const walkUpForRel = (rel: string): string | undefined => {
  let dir = dirname(fileURLToPath(import.meta.url))
  for (let i = 0; i < 6; i += 1) {
    const candidate = join(dir, rel)
    if (existsSync(candidate)) return candidate
    const parent = resolve(dir, "..")
    if (parent === dir) break
    dir = parent
  }
  return undefined
}

const findKernelFile = (kernelId: KernelId): string | undefined => {
  const specPath = getAllFrameworkKernelSpecs().find((k) => k.id === kernelId)?.specPath
  if (specPath !== undefined && existsSync(specPath)) return specPath
  return walkUpForRel(specPath ?? join("specs", "frameworks", `${kernelId}.dfy`))
}

/** Load and cache one of Screenproof's verified Dafny framework kernel files. */
export const loadFrameworkKernel = (kernelId: KernelId): string => {
  const cached = kernelCache.get(kernelId)
  if (cached !== undefined) return cached
  const filePath = findKernelFile(kernelId)
  if (filePath === undefined) throw new Error(`Framework kernel not found for "${kernelId}"`)
  const text = readFileSync(filePath, "utf8")
  kernelCache.set(kernelId, text)
  return text
}

const mapStatus = (status: "verified" | "sat" | "unknown" | "timeout" | "unavailable"): ComposeKernelResult["status"] => {
  if (status === "verified") return "proved"
  if (status === "sat") return "refuted"
  return status
}

/**
 * Verify a user-extracted Dafny module composed against one of Screenproof's verified framework kernels.
 * Rejects vacuous user modules before calling Bayleaf, then filters verification to `${userModuleName}.`
 * so Bayleaf checks only the user obligations against the kernel definitions.
 */
export const proveAgainstFrameworkKernel = async (opts: ComposeKernelOptions): Promise<ComposeKernelResult> => {
  const startedAt = Date.now()
  const kernelModule = resolveKernelModuleName(opts.kernelId)
  const vacuity = checkDafnyVacuity(opts.userModuleSource)
  if (vacuity.vacuous) {
    return {
      ok: false,
      status: "vacuous",
      level: "unverified",
      kernelId: opts.kernelId,
      kernelModule,
      members: [],
      failedMembers: [],
      reason: `vacuous user proof obligation rejected: ${vacuity.reasons.join("; ")}`,
      durationMs: Date.now() - startedAt,
    }
  }
  const kernelSource = loadFrameworkKernel(opts.kernelId)
  const combined = `${kernelSource}\n\n${opts.userModuleSource}`
  const prefix = `${opts.userModuleName}.`
  const fileName = opts.fileName ?? `${opts.userModuleName}.dfy`
  const ruleId = opts.ruleId ?? `screenproof/kernel/${opts.kernelId}/${opts.userModuleName}`
  const proof = await proveDafnyWithBayleaf(combined, {
    fileName,
    ruleId,
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    seed: opts.seed ?? 0,
    backend: opts.backend ?? "auto",
    memberPrefixes: [prefix],
    skipVacuityCheck: true,
    ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
  })
  const failedMembers = proof.members.filter((m) => m.outcome !== "Correct")
  const status = mapStatus(proof.status)
  const fallbackForStatus =
    status === "timeout"
      ? "Proof solver timed out before verifying machine."
      : status === "unavailable"
        ? "Proof solver unavailable."
        : status === "unknown"
          ? "Proof solver returned unknown without a legible explanation."
          : undefined
  const rawSanitizedCe = status === "refuted" ? sanitizeSolverCounterexample(proof.counterexample) : undefined
  const cleanCe = rawSanitizedCe
  const rawSanitizedReason = proof.status === "verified" ? undefined : sanitizeSolverCounterexample(proof.reason)
  const refutationDefault = "Bayleaf found a state/message transition that violates the invariant."
  const cleanReason =
    proof.status === "verified"
      ? undefined
      : status !== "refuted" && (rawSanitizedReason === undefined || rawSanitizedReason === refutationDefault)
        ? (fallbackForStatus ?? proof.reason)
        : (rawSanitizedReason ?? fallbackForStatus ?? proof.reason)
  return {
    ok: status === "proved",
    status,
    level: status === "proved" ? "smt-proved" : "unverified",
    kernelId: opts.kernelId,
    kernelModule,
    members: proof.members,
    failedMembers,
    ...(cleanCe !== undefined ? { counterexample: cleanCe } : {}),
    ...(cleanReason !== undefined ? { reason: cleanReason } : {}),
    ...(proof.receipt !== undefined ? { receipt: proof.receipt } : {}),
    ...(proof.backendUsed !== undefined ? { backendUsed: proof.backendUsed } : {}),
    cached: proof.cached ?? false,
    durationMs: Date.now() - startedAt,
  }
}

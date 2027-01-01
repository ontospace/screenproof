// Built-in Expo framework plugin wrapping NavigationLifecycle and OfflineSync Bayleaf kernel checks.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import { inScope, makePluginComposeOpts, pushKernelOutcome } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"

const pushOutcome = (res: import("./compose").ExpoKernelComposeResult, findings: ReceiptFinding[], proved: ReceiptClaim[]): void => {
  pushKernelOutcome(
    {
      ...res,
      provedDetail: `Verified extracted Expo model against ${res.kernelId} via Bayleaf.`,
      checkedDetail: `Checked extracted Expo metadata against ${res.kernelId} specification.`,
    },
    findings,
    proved
  )
}

const EXPO_SYNC_CUE_RE = /\buseMutation\b|\bonMutate\b|\bofflineQueue\b|\bmutationQueue\b/i
const EXPO_RUNTIME_CUE_RE = /["'](?:expo(?:\/|-)|react-native)|\b(?:AsyncStorage|MMKV|persistQueryClient)\b/

const hasExpoProjectCue = (ctx: FrameworkVerifyContext): boolean =>
  ctx.extractedRoutes?.some((r) => r.source === "expo-router") === true || ctx.codeFiles.some((f) => EXPO_RUNTIME_CUE_RE.test(f.code))

const hasExpoCue = (ctx: FrameworkVerifyContext): boolean => {
  if (ctx.extractedRoutes?.some((r) => r.source === "expo-router") === true) return true
  if (!hasExpoProjectCue(ctx)) return false
  return ctx.codeFiles.some((f) => inScope(f.path, ctx.onlyFiles) && EXPO_SYNC_CUE_RE.test(f.code))
}

const runExpoNav = async (
  expoRoutes: readonly string[],
  scoped: readonly import("../types").FrameworkSourceFile[],
  composeOpts: import("./compose").ExpoComposeOptions,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[],
  coveredRuleIds: Set<string>
): Promise<void> => {
  if (expoRoutes.length === 0) return
  const { extractExpoDeepLinks, extractExpoNavActions, verifyExpoNavigationWithBayleaf } = await import("./compose")
  const deepLinks = scoped.flatMap((f) => extractExpoDeepLinks(f.code, 1))
  const actions = scoped.flatMap((f) => extractExpoNavActions(f.code))
  pushOutcome(await verifyExpoNavigationWithBayleaf({ name: "expo-router", knownRoutes: expoRoutes, tabCount: 1, deepLinks, actions }, composeOpts), findings, proved)
  coveredRuleIds.add("expo/navigation")
}

const verifyExpo = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { detectExpoOfflineSyncInput, verifyExpoOfflineSyncWithBayleaf } = await import("./compose")
  const { createVcCache } = await import("../../verify/cache")
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const composeOpts = makePluginComposeOpts(ctx, ctx.cache ?? createVcCache())
  const scoped = ctx.codeFiles.filter((f) => inScope(f.path, ctx.onlyFiles))
  const expoRoutes = (ctx.extractedRoutes ?? []).filter((r) => r.source === "expo-router").map((r) => r.pattern)
  await runExpoNav(expoRoutes, scoped, composeOpts, findings, proved, coveredRuleIds)
  for (const input of scoped.flatMap((f) => detectExpoOfflineSyncInput(f.path, f.code) ?? [])) {
    pushOutcome(await verifyExpoOfflineSyncWithBayleaf(input, composeOpts), findings, proved)
    coveredRuleIds.add("expo/offline-sync")
  }
  return { findings, proved, coveredRuleIds, trustBoundary: [] }
}

export const expoFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "expo",
  displayName: "Expo / React Native",
  phase: "extract",
  packages: ["expo", "react-native"],
  kernels: [
    { id: "expo/NavigationLifecycle", moduleName: "ExpoNavigationLifecycle" },
    { id: "expo/OfflineSync", moduleName: "ExpoOfflineSync" },
  ],
  rules: [],
  cue: hasExpoCue,
  verify: verifyExpo,
}

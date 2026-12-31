// lemmascript-exempt(io-adapter): Built-in Expo framework plugin wrapping NavigationLifecycle and OfflineSync Bayleaf kernel checks.
import type { ReceiptClaim, ReceiptFinding } from "../../receipt"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"

const inScope = (rel: string, onlyFiles: ReadonlySet<string> | undefined): boolean => onlyFiles === undefined || onlyFiles.has(rel)
const toSev = (sev: string): ReceiptFinding["severity"] => (sev === "error" ? "error" : "warning")

const pushOutcome = (
  res: { readonly ok: boolean; readonly kernelId: string; readonly property: string; readonly diagnostic?: import("../../kernel/types").RuleDiagnostic },
  findings: ReceiptFinding[],
  proved: ReceiptClaim[]
): void => {
  if (res.ok) {
    proved.push({ subject: res.kernelId, property: res.property, level: "smt-proved", detail: `Verified against ${res.kernelId}.` })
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

const EXPO_SYNC_CUE_RE = /\buseMutation\b|\bonMutate\b|\bofflineQueue\b|\bmutationQueue\b/i
const EXPO_RUNTIME_CUE_RE = /["'](?:expo(?:\/|-)|react-native)|\b(?:AsyncStorage|MMKV|persistQueryClient)\b/

const hasExpoProjectCue = (ctx: FrameworkVerifyContext): boolean =>
  ctx.extractedRoutes?.some((r) => r.source === "expo-router") === true || ctx.codeFiles.some((f) => EXPO_RUNTIME_CUE_RE.test(f.code))

const hasExpoCue = (ctx: FrameworkVerifyContext): boolean => {
  if (ctx.extractedRoutes?.some((r) => r.source === "expo-router") === true) return true
  if (!hasExpoProjectCue(ctx)) return false
  return ctx.codeFiles.some((f) => inScope(f.path, ctx.onlyFiles) && EXPO_SYNC_CUE_RE.test(f.code))
}

const makeExpoOpts = (ctx: FrameworkVerifyContext, cache: import("../../verify/cache").VcCache): import("./compose").ExpoComposeOptions => ({
  cache,
  ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
  ...(ctx.bayleafBackend !== undefined ? { backend: ctx.bayleafBackend } : {}),
})

const runExpoNav = async (
  expoRoutes: readonly string[],
  scoped: readonly import("../types").FrameworkSourceFile[],
  composeOpts: import("./compose").ExpoComposeOptions,
  findings: ReceiptFinding[],
  proved: ReceiptClaim[],
  coveredRuleIds: Set<string>
): Promise<void> => {
  if (expoRoutes.length === 0) return
  const { extractExpoDeepLinks, verifyExpoNavigationWithBayleaf } = await import("./compose")
  const deepLinks = scoped.flatMap((f) => extractExpoDeepLinks(f.code, 1))
  pushOutcome(await verifyExpoNavigationWithBayleaf({ name: "expo-router", knownRoutes: expoRoutes, tabCount: 1, deepLinks }, composeOpts), findings, proved)
  coveredRuleIds.add("expo/navigation")
}

const verifyExpo = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { detectExpoOfflineSyncInput, verifyExpoOfflineSyncWithBayleaf } = await import("./compose")
  const { createVcCache } = await import("../../verify/cache")
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const composeOpts = makeExpoOpts(ctx, ctx.cache ?? createVcCache())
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

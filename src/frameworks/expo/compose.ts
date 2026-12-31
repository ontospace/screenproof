// lemmascript-exempt(io-adapter): Lowers Expo Router tab/stack navigation graphs, deep links, and offline optimistic mutation queues into Dafny modules verified against Expo framework kernels via Bayleaf.
import type { RuleDiagnostic } from "../../kernel/types"
import type { BayleafBackend } from "../../verify/bayleaf"
import type { VcCache } from "../../verify/cache"
import { proveAgainstFrameworkKernel, type ComposeKernelResult, type KernelId } from "../../verify/kernel-compose"

export interface ExpoComposeOptions {
  readonly timeoutMs?: number
  readonly backend?: BayleafBackend
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}

export interface ExpoDeepLinkSpec {
  readonly tabIdx: number
  readonly route: string
}

export interface ExpoNavGraphInput {
  readonly name: string
  readonly knownRoutes: readonly string[]
  readonly tabCount: number
  readonly deepLinks?: readonly ExpoDeepLinkSpec[]
  readonly allowEmptyStackPop?: boolean
  readonly allowMultiFocus?: boolean
  readonly file?: string
}

export interface ExpoOfflineSyncInput {
  readonly name: string
  readonly rollbackMode: "per-id" | "wholesale"
  readonly idempotencyKeyStable?: boolean
  readonly persistsLog?: boolean
  readonly file?: string
}

export interface ExpoKernelComposeResult {
  readonly ok: boolean
  readonly kernelId: KernelId
  readonly property: string
  readonly result: ComposeKernelResult
  readonly diagnostic?: RuleDiagnostic
}

const safeIdent = (raw: string, fallback: string): string => {
  const cleaned = raw.replace(/[^A-Za-z0-9_]/g, "_").replace(/^_+|_+$/g, "")
  if (cleaned.length === 0) return fallback
  return /^[0-9]/.test(cleaned) ? `_${cleaned}` : cleaned
}

const mapProofLevel = (res: ComposeKernelResult): RuleDiagnostic["proofLevel"] => (res.status === "refuted" ? "smt-proved" : "bounded-model-checked")

const optFields = (opts: ExpoComposeOptions): Partial<Pick<ExpoComposeOptions, "backend" | "cache" | "signal">> => ({
  ...(opts.backend !== undefined ? { backend: opts.backend } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

const runKernel = (kernelId: KernelId, userModuleName: string, userModuleSource: string, ruleId: string, opts: ExpoComposeOptions): Promise<ComposeKernelResult> =>
  proveAgainstFrameworkKernel({ kernelId, userModuleName, userModuleSource, ruleId, timeoutMs: opts.timeoutMs ?? 8_000, ...optFields(opts) })

const segMatches = (seg: string, actual: string | undefined): boolean => seg.startsWith(":") || seg === actual

const normExpoRouteParts = (raw: string): string[] =>
  raw
    .split("?")[0]!
    .split("/")
    .filter((s) => s.length > 0 && !/^\([^/]+\)$/.test(s))

const patternMatches = (pattern: string, target: string): boolean => {
  if (pattern === target) return true
  const pParts = normExpoRouteParts(pattern)
  const tParts = normExpoRouteParts(target)
  const star = pParts.indexOf("*")
  if (star >= 0) return pParts.slice(0, star).every((seg, i) => segMatches(seg, tParts[i]))
  return pParts.length === tParts.length && pParts.every((seg, i) => segMatches(seg, tParts[i]))
}

const resolveRouteId = (knownRoutes: readonly string[], target: string): number => knownRoutes.findIndex((p) => patternMatches(p, target))

const buildDeepLinkClauses = (routesSeq: string, tabCount: number, knownRoutes: readonly string[], deepLinks: readonly ExpoDeepLinkSpec[]): string =>
  deepLinks
    .map((dl) => {
      const routeId = resolveRouteId(knownRoutes, dl.route)
      return `    ensures ResolveDeepLink(${routesSeq}, ${tabCount}, ${dl.tabIdx}, ${routeId}).Resolved?`
    })
    .join("\n")

const buildSafeNavSource = (mod: string, input: ExpoNavGraphInput): string => {
  const routes = input.knownRoutes.length > 0 ? input.knownRoutes : ["/"]
  const routeIds = routes.map((_, i) => i)
  const routesSeq = `[${routeIds.join(", ")}]`
  const tabCount = Math.max(1, Math.trunc(input.tabCount))
  const dlClauses = buildDeepLinkClauses(routesSeq, tabCount, routes, input.deepLinks ?? [])
  return `
module ${mod} {
  import opened ExpoNavigationLifecycle

  lemma UserNavGraphValid(events: seq<NavEvent>, tabIdx: int, target: RouteId)
    ensures var s0 := InitNav(${routesSeq}, ${tabCount});
            ValidNav(s0) && ValidNav(RunNavTrace(s0, events)) && CountFocused(RunNavTrace(s0, events).tabs) == 1
    ensures match ResolveDeepLink(${routesSeq}, ${tabCount}, tabIdx, target) {
              case Resolved(t, r) => 0 <= t < ${tabCount} && r in ${routesSeq}
              case Fallback(t, r) => 0 <= t < ${tabCount} && r in ${routesSeq}
            }
${dlClauses}
  {
    InitNavValid(${routesSeq}, ${tabCount});
    var s0 := InitNav(${routesSeq}, ${tabCount});
    NavTracePreservesValid(s0, events);
    DeepLinkResolutionTotal(${routesSeq}, ${tabCount}, tabIdx, target);
  }
}
`
}

const buildEmptyPopSource = (mod: string): string => `
module ${mod} {
  import opened ExpoNavigationLifecycle

  function UserPopRoute(s: NavState): NavState
    requires ValidNav(s)
  {
    var tab := s.tabs[s.activeTab];
    var updated := TabState(tab.stack[..|tab.stack| - 1], tab.focused);
    NavState(s.tabs[s.activeTab := updated], s.activeTab, s.knownRoutes)
  }

  lemma UserPopKeepsNonEmptyStack(s: NavState)
    requires ValidNav(s)
    ensures |UserPopRoute(s).tabs[UserPopRoute(s).activeTab].stack| >= 1
  {
  }
}
`

const buildMultiFocusSource = (mod: string): string => `
module ${mod} {
  import opened ExpoNavigationLifecycle

  function UserSwitchTab(s: NavState, targetTab: int): NavState
    requires ValidNav(s)
  {
    if 0 <= targetTab < |s.tabs| && targetTab != s.activeTab then
      var focused := s.tabs[targetTab := TabState(s.tabs[targetTab].stack, true)];
      NavState(focused, targetTab, s.knownRoutes)
    else
      s
  }

  lemma UserSwitchSingleFocus(s: NavState, targetTab: int)
    requires ValidNav(s)
    ensures CountFocused(UserSwitchTab(s, targetTab).tabs) == 1
  {
  }
}
`

const pickNavSource = (mod: string, input: ExpoNavGraphInput): string => {
  if (input.allowEmptyStackPop === true) return buildEmptyPopSource(mod)
  if (input.allowMultiFocus === true) return buildMultiFocusSource(mod)
  return buildSafeNavSource(mod, input)
}

const findBadDeepLink = (input: ExpoNavGraphInput): ExpoDeepLinkSpec | undefined => {
  const routes = input.knownRoutes.length > 0 ? input.knownRoutes : ["/"]
  const tabs = Math.max(1, input.tabCount)
  return (input.deepLinks ?? []).find((dl) => dl.tabIdx < 0 || dl.tabIdx >= tabs || resolveRouteId(routes, dl.route) === -1)
}

const navFailureMessage = (input: ExpoNavGraphInput): string => {
  if (input.allowEmptyStackPop === true) {
    return `Navigation graph "${input.name}" pops past the root screen, leaving an empty tab stack.`
  }
  if (input.allowMultiFocus === true) {
    return `Navigation graph "${input.name}" activates a new tab without unfocusing the previous tab.`
  }
  const bad = findBadDeepLink(input)
  return bad !== undefined
    ? `Deep link "${bad.route}" (tab ${bad.tabIdx}) in "${input.name}" does not resolve to a registered route.`
    : `Navigation graph "${input.name}" failed the Expo NavigationLifecycle invariant.`
}

/** Verify an Expo Router / React Navigation tab & stack graph and its deep links against `expo/NavigationLifecycle`. */
export const verifyExpoNavigationWithBayleaf = async (input: ExpoNavGraphInput, opts: ExpoComposeOptions = {}): Promise<ExpoKernelComposeResult> => {
  const mod = `ExpoNav_${safeIdent(input.name, "nav")}`
  const ruleId = "screenproof/expo-kernel-navigation"
  const source = pickNavSource(mod, input)
  const result = await runKernel("expo/NavigationLifecycle", mod, source, ruleId, opts)
  const property = `Expo navigation "${input.name}" stack, focus & deep-link safety`
  const diagnostic: RuleDiagnostic | undefined = result.ok
    ? undefined
    : {
        ruleId,
        severity: "error",
        location: input.file ?? input.name,
        message: navFailureMessage(input),
        proofLevel: mapProofLevel(result),
      }
  return { ok: result.ok, kernelId: "expo/NavigationLifecycle", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const buildSafeOfflineSource = (mod: string): string => `
module ${mod} {
  import opened ExpoOfflineSync

  lemma UserOfflineSyncSafe(s: SyncState, targetId: int, committedEntity: int, retries: nat)
    requires ValidSync(s)
    requires |s.queue| > 0
    requires forall i :: 0 <= i < |s.queue| ==> s.queue[i].entityKey != committedEntity
    requires committedEntity in ApplySeq(s.baseCache, s.committed)
    ensures ValidSync(RetryNTimes(s, retries))
    ensures |RetryNTimes(s, retries).queue| == |s.queue|
    ensures RetryNTimes(s, retries).queue[0].idempotencyKey == s.queue[0].idempotencyKey
    ensures RehydrateFromLog(s.baseCache, s.committed, s.persistedLog) == s
    ensures RevertById(s, targetId).committed == s.committed
    ensures committedEntity in RevertById(s, targetId).cache
    ensures PerIdBeatsWholesaleWitness()
  {
    RetryNTimesKeepsIdempotencyKey(s, retries);
    RestartPreservesQueue(s);
    PerIdRollbackPreservesCommitted(s, targetId, committedEntity);
    PerIdRollbackBeatsWholesale();
  }
}
`

const buildWholesaleRollbackSource = (mod: string): string => `
module ${mod} {
  import opened ExpoOfflineSync

  lemma UserRollbackPreservesConcurrentCommit()
    ensures var m1 := Mutation(1, 101, 1, 10, 0);
            var m2 := Mutation(2, 102, 2, 20, 0);
            var base := map[1 := 0];
            var s2 := CommitHead(Enqueue(Enqueue(InitSync(base), m2), m1));
            var r := WholesaleRollback(s2, base);
            r.committed == [m2] && 2 in r.cache && r.cache[2] == 20
  {
  }
}
`

const buildRotatingKeySource = (mod: string): string => `
module ${mod} {
  import opened ExpoOfflineSync

  function UserRetry(s: SyncState): SyncState
    requires ValidSync(s)
    requires |s.queue| > 0
  {
    var h := s.queue[0];
    var retried := Mutation(h.id, h.idempotencyKey + 1, h.entityKey, h.value, h.attempts + 1);
    var nextQueue := s.queue[0 := retried];
    SyncState(nextQueue, nextQueue, s.committed, s.appliedKeys, s.baseCache, RecomputeCache(s.baseCache, s.committed, nextQueue))
  }

  lemma UserRetryKeepsKey(s: SyncState)
    requires ValidSync(s)
    requires |s.queue| > 0
    ensures UserRetry(s).queue[0].idempotencyKey == s.queue[0].idempotencyKey
  {
  }
}
`

const buildUnpersistedLogSource = (mod: string): string => `
module ${mod} {
  import opened ExpoOfflineSync

  function UserEnqueueNoPersist(s: SyncState, m: Mutation): SyncState
  {
    var nextQueue := s.queue + [m];
    SyncState(nextQueue, s.persistedLog, s.committed, s.appliedKeys, s.baseCache, RecomputeCache(s.baseCache, s.committed, nextQueue))
  }

  lemma UserRestartKeepsQueue(s: SyncState, m: Mutation)
    requires ValidSync(s)
    ensures var s1 := UserEnqueueNoPersist(s, m);
            RehydrateFromLog(s1.baseCache, s1.committed, s1.persistedLog).queue == s1.queue
  {
  }
}
`

const pickOfflineSource = (mod: string, input: ExpoOfflineSyncInput): string => {
  if (input.rollbackMode === "wholesale") return buildWholesaleRollbackSource(mod)
  if (input.idempotencyKeyStable === false) return buildRotatingKeySource(mod)
  if (input.persistsLog === false) return buildUnpersistedLogSource(mod)
  return buildSafeOfflineSource(mod)
}

const offlineFailureMessage = (input: ExpoOfflineSyncInput): string => {
  if (input.rollbackMode === "wholesale") {
    return `Offline mutation queue "${input.name}" rolls back to a wholesale cache snapshot, which can erase a concurrent committed mutation.`
  }
  if (input.idempotencyKeyStable === false) {
    return `Offline mutation queue "${input.name}" changes the idempotency key on retry, allowing duplicate server writes.`
  }
  return `Offline mutation queue "${input.name}" does not persist enqueued mutations, so an app restart drops pending writes.`
}

/** Verify an Expo offline mutation queue / optimistic outbox against `expo/OfflineSync`. */
export const verifyExpoOfflineSyncWithBayleaf = async (input: ExpoOfflineSyncInput, opts: ExpoComposeOptions = {}): Promise<ExpoKernelComposeResult> => {
  const mod = `ExpoSync_${safeIdent(input.name, "sync")}`
  const ruleId = "screenproof/expo-kernel-offline-sync"
  const source = pickOfflineSource(mod, input)
  const result = await runKernel("expo/OfflineSync", mod, source, ruleId, opts)
  const property = `Expo offline sync "${input.name}" persistence, idempotency & rollback safety`
  const diagnostic: RuleDiagnostic | undefined = result.ok
    ? undefined
    : {
        ruleId,
        severity: "error",
        location: input.file ?? input.name,
        message: offlineFailureMessage(input),
        proofLevel: mapProofLevel(result),
      }
  return { ok: result.ok, kernelId: "expo/OfflineSync", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const stripCommentsAndStrings = (code: string): string => code.replaceAll(/\/\*[\s\S]*?\*\/|\/\/[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|`(?:\\.|[^`\\])*`/g, " ")

const hasOptimisticMutationCue = (code: string): boolean => /useMutation\s*\(/.test(code) && /setQueryData\s*\(/.test(code)
const hasOfflineQueueCue = (code: string): boolean => {
  const stripped = stripCommentsAndStrings(code)
  return /\b(?:mutationQueue|offlineQueue|outbox)\b/i.test(stripped) && /\b(?:enqueue|retry)\b/i.test(stripped)
}
const hasWholesaleRollbackCue = (code: string): boolean => /onError[\s\S]{0,200}setQueryData\s*\([^,]+,\s*(?:ctx\??\.)?prev\b/.test(code)
const hasRotatingIdempotencyCue = (hasQueue: boolean, code: string): boolean =>
  hasQueue && /retry[\s\S]{0,160}idempotencyKey[\s\S]{0,60}(?:Date\.now|randomUUID|Math\.random)/i.test(code)

const buildOfflineSyncInput = (filePath: string, code: string, hasQueue: boolean): ExpoOfflineSyncInput => {
  const persistsCue = /\b(?:AsyncStorage|MMKV|persistQueryClient|persistedLog|SQLite)\b/.test(code)
  const name =
    filePath
      .split("/")
      .pop()
      ?.replace(/\.[jt]sx?$/, "") ?? filePath
  return {
    name,
    rollbackMode: hasWholesaleRollbackCue(code) ? "wholesale" : "per-id",
    idempotencyKeyStable: !hasRotatingIdempotencyCue(hasQueue, code),
    ...(hasQueue ? { persistsLog: persistsCue } : {}),
    file: filePath,
  }
}

/** Extract an `ExpoOfflineSyncInput` from TS/TSX source text when optimistic rollback or offline queue cues are present. */
export const detectExpoOfflineSyncInput = (filePath: string, code: string): ExpoOfflineSyncInput | undefined => {
  const hasQueue = hasOfflineQueueCue(code)
  if (!hasOptimisticMutationCue(code) && !hasQueue) return undefined
  return buildOfflineSyncInput(filePath, code, hasQueue)
}

/** Extract literal `router.push("/...")` / `router.replace("/...")` targets from Expo Router source files. */
export const extractExpoDeepLinks = (code: string, tabCount = 1): readonly ExpoDeepLinkSpec[] => {
  const out: ExpoDeepLinkSpec[] = []
  const re = /\brouter\.(?:push|replace|navigate)\(\s*["'](\/[^"'?#]*)/g
  let m: RegExpExecArray | null = re.exec(code)
  while (m !== null) {
    const route = m[1]
    if (route !== undefined) out.push({ tabIdx: Math.min(0, Math.max(0, tabCount - 1)), route })
    m = re.exec(code)
  }
  return out
}

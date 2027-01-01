// Lowers Expo Router tab/stack navigation graphs, deep links, and offline optimistic mutation queues into Dafny modules verified against Expo framework kernels via Bayleaf.
import { createRequire } from "node:module"
import type { RuleDiagnostic } from "../../kernel/types"
import type { ComposeKernelResult, KernelId } from "../../verify/kernel-compose"
import { mapComposeProofLevel, runFrameworkKernel, safeDafnyIdent, type FrameworkComposeOptions } from "../compose-helpers"

export type ExpoComposeOptions = FrameworkComposeOptions

export interface ExpoDeepLinkSpec {
  readonly tabIdx: number
  readonly route: string
}

export interface ExpoNavActionSpec {
  readonly kind: "push" | "pop" | "replace" | "reset"
  readonly route?: string
  readonly tabIdx?: number
}

export interface ExpoNavGraphInput {
  readonly name: string
  readonly knownRoutes: readonly string[]
  readonly tabCount: number
  readonly deepLinks?: readonly ExpoDeepLinkSpec[]
  readonly actions?: readonly ExpoNavActionSpec[]
  readonly allowEmptyStackPop?: boolean
  readonly allowMultiFocus?: boolean
  readonly file?: string
}

export type ExpoOfflineQueueOp = "enqueue" | "retry" | "commit" | "rollback"

export interface ExpoOfflineSyncInput {
  readonly name: string
  readonly rollbackMode: "per-id" | "wholesale"
  readonly idempotencyKeyStable?: boolean
  readonly persistsLog?: boolean
  readonly queueOps?: readonly ExpoOfflineQueueOp[]
  readonly storageBackend?: string
  readonly file?: string
}

export interface ExpoKernelComposeResult {
  readonly ok: boolean
  readonly kernelId: KernelId
  readonly property: string
  readonly result: ComposeKernelResult
  readonly diagnostic?: RuleDiagnostic
}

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

const buildNavSource = (mod: string, input: ExpoNavGraphInput): string => {
  const routes = input.knownRoutes.length > 0 ? input.knownRoutes : ["/"]
  const routesSeq = `[${routes.map((_, i) => i).join(", ")}]`
  const tabCount = Math.max(1, Math.trunc(input.tabCount))
  const dlClauses = buildDeepLinkClauses(routesSeq, tabCount, routes, input.deepLinks ?? [])
  const popBody =
    input.allowEmptyStackPop === true
      ? `    var tab := s.tabs[s.activeTab];
    var updated := TabState(tab.stack[..|tab.stack| - 1], tab.focused);
    NavState(s.tabs[s.activeTab := updated], s.activeTab, s.knownRoutes)`
      : `    PopRoute(s)`
  const switchBody =
    input.allowMultiFocus === true
      ? `    if 0 <= targetTab < |s.tabs| && targetTab != s.activeTab then
      var focused := s.tabs[targetTab := TabState(s.tabs[targetTab].stack, true)];
      NavState(focused, targetTab, s.knownRoutes)
    else s`
      : `    SwitchTab(s, targetTab)`
  const dlLine = dlClauses.length > 0 ? `\n${dlClauses}` : ""
  const actionRoutes = (input.actions ?? []).filter((a) => a.route !== undefined).slice(0, 16)
  const actRouteChecks = actionRoutes
    .map((a) => `    ensures ${resolveRouteId(routes, a.route!)} in ${routesSeq}`)
    .filter((v, i, arr) => arr.indexOf(v) === i)
    .join("\n")
  const actDeclaredLemma = actRouteChecks.length > 0 ? `\n  lemma UserNavActionsDeclared()\n${actRouteChecks}\n  {}\n` : ""
  const popCheck =
    input.allowEmptyStackPop === true
      ? `  lemma UserPopSafety()\n    ensures |UserPopRoute(InitNav(${routesSeq}, ${tabCount})).tabs[0].stack| >= 1\n  { InitNavValid(${routesSeq}, ${tabCount}); }`
      : `  lemma UserPopSafety(s: NavState)\n    requires ValidNav(s)\n    ensures |UserPopRoute(s).tabs[UserPopRoute(s).activeTab].stack| >= 1\n  { PopPreservesValidAndNonEmpty(s); }`
  const switchCheck =
    input.allowMultiFocus === true
      ? `  lemma UserSwitchSafety()\n    ensures CountFocused(UserSwitchTab(InitNav(${routesSeq}, ${Math.max(2, tabCount)}), 1).tabs) == 1\n  { InitNavValid(${routesSeq}, ${Math.max(2, tabCount)}); }`
      : `  lemma UserSwitchSafety(s: NavState, tabIdx: int)\n    requires ValidNav(s)\n    ensures CountFocused(UserSwitchTab(s, tabIdx).tabs) == 1\n  { SwitchTabPreservesValid(s, tabIdx); }`
  return `module ${mod} {
  import opened ExpoNavigationLifecycle

  function UserPushRoute(s: NavState, route: RouteId): NavState
    requires ValidNav(s)
  { PushRoute(s, route) }

  function UserPopRoute(s: NavState): NavState
    requires ValidNav(s)
  {
${popBody}
  }

  function UserReplaceRoute(s: NavState, route: RouteId): NavState
    requires ValidNav(s)
  {
    if route in s.knownRoutes then
      var tab := s.tabs[s.activeTab];
      var updated := TabState(tab.stack[..|tab.stack| - 1] + [route], tab.focused);
      NavState(s.tabs[s.activeTab := updated], s.activeTab, s.knownRoutes)
    else s
  }

  function UserResetRoute(s: NavState, route: RouteId): NavState
    requires ValidNav(s)
  {
    if route in s.knownRoutes then
      var tab := s.tabs[s.activeTab];
      var updated := TabState([route], tab.focused);
      NavState(s.tabs[s.activeTab := updated], s.activeTab, s.knownRoutes)
    else s
  }

  function UserSwitchTab(s: NavState, targetTab: int): NavState
    requires ValidNav(s)
  {
${switchBody}
  }

  lemma UserNavGraphValid(events: seq<NavEvent>, tabIdx: int, target: RouteId)
    ensures var s0 := InitNav(${routesSeq}, ${tabCount});
            ValidNav(s0) && ValidNav(RunNavTrace(s0, events)) && CountFocused(RunNavTrace(s0, events).tabs) == 1
    ensures match ResolveDeepLink(${routesSeq}, ${tabCount}, tabIdx, target) {
              case Resolved(t, r) => 0 <= t < ${tabCount} && r in ${routesSeq}
              case Fallback(t, r) => 0 <= t < ${tabCount} && r in ${routesSeq}
            }${dlLine}
  {
    InitNavValid(${routesSeq}, ${tabCount});
    var s0 := InitNav(${routesSeq}, ${tabCount});
    NavTracePreservesValid(s0, events);
    DeepLinkResolutionTotal(${routesSeq}, ${tabCount}, tabIdx, target);
  }

  ${popCheck}

  ${switchCheck}

  lemma UserReplaceResetSafe(s: NavState, target: RouteId)
    requires ValidNav(s)
    ensures ValidNav(UserReplaceRoute(s, target)) && ValidNav(UserResetRoute(s, target))
  {
    var tab := s.tabs[s.activeTab];
    if target in s.knownRoutes {
      CountFocusedUpdate(s.tabs, s.activeTab, TabState(tab.stack[..|tab.stack| - 1] + [target], tab.focused));
      CountFocusedUpdate(s.tabs, s.activeTab, TabState([target], tab.focused));
    }
  }${actDeclaredLemma}
}`
}

const findBadDeepLink = (input: ExpoNavGraphInput): ExpoDeepLinkSpec | undefined => {
  const routes = input.knownRoutes.length > 0 ? input.knownRoutes : ["/"]
  const tabs = Math.max(1, input.tabCount)
  return (input.deepLinks ?? []).find((dl) => dl.tabIdx < 0 || dl.tabIdx >= tabs || resolveRouteId(routes, dl.route) === -1)
}

const findBadNavAction = (input: ExpoNavGraphInput): ExpoNavActionSpec | undefined => {
  const routes = input.knownRoutes.length > 0 ? input.knownRoutes : ["/"]
  return (input.actions ?? []).find((a) => a.route !== undefined && resolveRouteId(routes, a.route) === -1)
}

const navFailureMessage = (input: ExpoNavGraphInput): string => {
  if (input.allowEmptyStackPop === true) {
    return `Navigation graph "${input.name}" pops past the root screen, leaving an empty tab stack.`
  }
  if (input.allowMultiFocus === true) {
    return `Navigation graph "${input.name}" activates a new tab without unfocusing the previous tab.`
  }
  const bad = findBadDeepLink(input)
  if (bad !== undefined) {
    return `Deep link "${bad.route}" (tab ${bad.tabIdx}) in "${input.name}" does not resolve to a registered route.`
  }
  const badAction = findBadNavAction(input)
  if (badAction !== undefined) {
    return `Navigation action "${badAction.kind}" targets unregistered route "${badAction.route}" in "${input.name}".`
  }
  return `Navigation graph "${input.name}" failed the Expo NavigationLifecycle invariant.`
}

/** Verify an Expo Router / React Navigation tab & stack graph and its deep links against `expo/NavigationLifecycle`. */
export const verifyExpoNavigationWithBayleaf = async (input: ExpoNavGraphInput, opts: ExpoComposeOptions = {}): Promise<ExpoKernelComposeResult> => {
  const mod = `ExpoNav_${safeDafnyIdent(input.name, "nav")}`
  const ruleId = "screenproof/expo-kernel-navigation"
  const result = await runFrameworkKernel("expo/NavigationLifecycle", mod, buildNavSource(mod, input), ruleId, opts)
  const property = `Expo navigation "${input.name}" stack, focus & deep-link safety`
  const diagnostic: RuleDiagnostic | undefined = result.ok
    ? undefined
    : {
        ruleId,
        severity: "error",
        location: input.file ?? input.name,
        message: navFailureMessage(input),
        proofLevel: mapComposeProofLevel(result),
      }
  return { ok: result.ok, kernelId: "expo/NavigationLifecycle", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const buildOfflineSource = (mod: string, input: ExpoOfflineSyncInput): string => {
  const ops = [...new Set(input.queueOps ?? ["enqueue", "retry", "commit", "rollback"])]
  const opsDecl = `  datatype UserQueueOp = ${ops.map((o) => `QO_${safeDafnyIdent(o, "op")}`).join(" | ")}`
  const enqueueBody =
    input.persistsLog === false
      ? `    var nextQueue := s.queue + [m];
    SyncState(nextQueue, s.persistedLog, s.committed, s.appliedKeys, s.baseCache, RecomputeCache(s.baseCache, s.committed, nextQueue))`
      : `    Enqueue(s, m)`
  const retryBody =
    input.idempotencyKeyStable === false
      ? `    var h := s.queue[0];
    var retried := Mutation(h.id, h.idempotencyKey + 1, h.entityKey, h.value, h.attempts + 1);
    var nextQueue := s.queue[0 := retried];
    SyncState(nextQueue, nextQueue, s.committed, s.appliedKeys, s.baseCache, RecomputeCache(s.baseCache, s.committed, nextQueue))`
      : `    RetryHead(s)`
  const rollbackBody = input.rollbackMode === "wholesale" ? "    WholesaleRollback(s, snapshot)" : "    RevertById(s, targetId)"
  return `module ${mod} {
  import opened ExpoOfflineSync

${opsDecl}

  function UserEnqueue(s: SyncState, m: Mutation): SyncState
  {
${enqueueBody}
  }

  function UserRetry(s: SyncState): SyncState
    requires ValidSync(s) && |s.queue| > 0
    ensures |UserRetry(s).queue| == |s.queue|
  {
${retryBody}
  }

  function UserRollback(s: SyncState, targetId: int, snapshot: map<int, int>): SyncState
  {
${rollbackBody}
  }

  lemma UserQueueAndRetrySafe(s: SyncState, m: Mutation, retries: nat)
    requires ValidSync(s) && |s.queue| > 0
    requires m.attempts >= 0 && (forall i :: 0 <= i < |s.queue| ==> s.queue[i].id != m.id)
    ensures RehydrateFromLog(UserEnqueue(s, m).baseCache, UserEnqueue(s, m).committed, UserEnqueue(s, m).persistedLog).queue == UserEnqueue(s, m).queue
    ensures UserRetry(s).queue[0].idempotencyKey == s.queue[0].idempotencyKey
    ensures ValidSync(RetryNTimes(s, retries)) && |RetryNTimes(s, retries).queue| == |s.queue| && RetryNTimes(s, retries).queue[0].idempotencyKey == s.queue[0].idempotencyKey
  {
    EnqueuePreservesFifoAndPersistence(s, m);
    RetryNTimesKeepsIdempotencyKey(s, retries);
    RestartPreservesQueue(s);
  }

  lemma UserRollbackSafe(s: SyncState, targetId: int, committedEntity: int)
    requires ValidSync(s)
    requires forall i :: 0 <= i < |s.queue| ==> s.queue[i].entityKey != committedEntity
    requires committedEntity in ApplySeq(s.baseCache, s.committed)
    ensures UserRollback(s, targetId, s.baseCache).committed == s.committed
    ensures committedEntity in UserRollback(s, targetId, s.baseCache).cache
  {
    PerIdRollbackPreservesCommitted(s, targetId, committedEntity);
  }
}`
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
  const mod = `ExpoSync_${safeDafnyIdent(input.name, "sync")}`
  const ruleId = "screenproof/expo-kernel-offline-sync"
  const result = await runFrameworkKernel("expo/OfflineSync", mod, buildOfflineSource(mod, input), ruleId, opts)
  const property = `Expo offline sync "${input.name}" persistence, idempotency & rollback safety`
  const diagnostic: RuleDiagnostic | undefined = result.ok
    ? undefined
    : {
        ruleId,
        severity: "error",
        location: input.file ?? input.name,
        message: offlineFailureMessage(input),
        proofLevel: mapComposeProofLevel(result),
      }
  return { ok: result.ok, kernelId: "expo/OfflineSync", property, result, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

const stripCommentsAndStrings = (code: string): string => code.replaceAll(/\/\*[\s\S]*?\*\/|\/\/[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|`(?:\\.|[^`\\])*`/g, " ")

const hasOptimisticMutationCue = (code: string): boolean => /useMutation\s*\(/.test(code) && /setQueryData\s*\(/.test(code)
const hasOfflineQueueCue = (code: string): boolean => {
  const stripped = stripCommentsAndStrings(code)
  return /\b(?:mutationQueue|offlineQueue|outbox)\b/i.test(stripped) && /\b(?:enqueue|retry)\b/i.test(stripped)
}
type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsExpression = import("typescript").Expression
type TsFnLike = import("typescript").ArrowFunction | import("typescript").FunctionExpression | import("typescript").MethodDeclaration | import("typescript").FunctionDeclaration

let cachedSyncTs: TsModule | null | undefined
const loadSyncTs = (): TsModule | undefined => {
  if (cachedSyncTs !== undefined) return cachedSyncTs ?? undefined
  try {
    const mod = createRequire(import.meta.url)("typescript") as TsModule & { readonly default?: TsModule }
    cachedSyncTs = mod.default ?? mod
  } catch {
    cachedSyncTs = null
  }
  return cachedSyncTs ?? undefined
}
const isFnLikeNode = (ts: TsModule, n: TsNode): n is TsFnLike => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n) || ts.isFunctionDeclaration(n)
const unwrapNode = (ts: TsModule, expr: TsExpression): TsExpression => {
  let cur = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isNonNullExpression(cur) || ts.isSatisfiesExpression(cur)) cur = cur.expression
  return cur
}
const rootIdentOf = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapNode(ts, expr)
  return ts.isIdentifier(u) ? u.text : ts.isPropertyAccessExpression(u) || ts.isElementAccessExpression(u) ? rootIdentOf(ts, u.expression) : undefined
}
const isSetQueryDataCall = (ts: TsModule, n: TsNode): n is import("typescript").CallExpression =>
  ts.isCallExpression(n) &&
  (ts.isIdentifier(n.expression) ? n.expression.text === "setQueryData" : ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "setQueryData")
const SNAPSHOT_NAME_RE = /^(?:prev|previous|snapshot|rollback|backup|prior|saved|initial)/i
const collectBindingIdents = (ts: TsModule, name: import("typescript").BindingName, out: Set<string>): void => {
  if (ts.isIdentifier(name)) out.add(name.text)
  else if (ts.isObjectBindingPattern(name)) name.elements.forEach((el) => collectBindingIdents(ts, el.name, out))
  else if (ts.isArrayBindingPattern(name)) name.elements.forEach((el) => (ts.isBindingElement(el) ? collectBindingIdents(ts, el.name, out) : undefined))
}
const isSnapshotExpr = (ts: TsModule, expr: TsExpression, snapshotVars: ReadonlySet<string>): boolean => {
  const u = unwrapNode(ts, expr)
  if (isFnLikeNode(ts, u)) return false
  const root = rootIdentOf(ts, u)
  return root !== undefined && (snapshotVars.has(root) || SNAPSHOT_NAME_RE.test(root))
}
const onErrorBodyHasWholesaleRollback = (ts: TsModule, fn: TsFnLike): boolean => {
  if (fn.body === undefined) return false
  const snapshotVars = new Set<string>()
  if (fn.parameters[2] !== undefined) collectBindingIdents(ts, fn.parameters[2].name, snapshotVars)
  const scanDecls = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && n.initializer !== undefined && isSnapshotExpr(ts, n.initializer, snapshotVars)) collectBindingIdents(ts, n.name, snapshotVars)
    ts.forEachChild(n, scanDecls)
  }
  scanDecls(fn.body)
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (isSetQueryDataCall(ts, n) && n.arguments[1] !== undefined && isSnapshotExpr(ts, n.arguments[1], snapshotVars)) found = true
    else ts.forEachChild(n, visit)
  }
  visit(fn.body)
  return found
}
const hasWholesaleRollbackCue = (filePath: string, code: string): boolean => {
  if (!/\bonError\b/.test(code) || !/\bsetQueryData\b/.test(code)) return false
  const ts = loadSyncTs()
  if (ts === undefined) return false
  const sf = ts.createSourceFile(filePath, code, ts.ScriptTarget.ES2024, true, filePath.toLowerCase().endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
  const topFns = new Map<string, TsFnLike>()
  const collectFns = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name !== undefined) topFns.set(n.name.text, n)
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const u = unwrapNode(ts, n.initializer)
      if (isFnLikeNode(ts, u)) topFns.set(n.name.text, u)
    }
    ts.forEachChild(n, collectFns)
  }
  collectFns(sf)
  let found = false
  const check = (fn: TsFnLike | undefined): void => {
    if (fn !== undefined && onErrorBodyHasWholesaleRollback(ts, fn)) found = true
  }
  const visit = (n: TsNode): void => {
    if (found) return
    if (ts.isMethodDeclaration(n) && ts.isIdentifier(n.name) && n.name.text === "onError") check(n)
    else if (ts.isPropertyAssignment(n) && ts.isIdentifier(n.name) && n.name.text === "onError") {
      const u = unwrapNode(ts, n.initializer)
      check(isFnLikeNode(ts, u) ? u : ts.isIdentifier(u) ? topFns.get(u.text) : undefined)
    } else if (ts.isShorthandPropertyAssignment(n) && n.name.text === "onError") check(topFns.get("onError"))
    if (!found) ts.forEachChild(n, visit)
  }
  visit(sf)
  return found
}
const hasRotatingIdempotencyCue = (hasQueue: boolean, code: string): boolean =>
  hasQueue && /retry[\s\S]{0,160}idempotencyKey[\s\S]{0,60}(?:Date\.now|randomUUID|Math\.random)/i.test(code)

const detectStorageBackend = (code: string): string | undefined => {
  const m = /\b(AsyncStorage|MMKV|persistQueryClient|persistedLog|SQLite)\b/.exec(code)
  return m?.[1]
}

const detectQueueOps = (code: string): readonly ExpoOfflineQueueOp[] => {
  const ops: ExpoOfflineQueueOp[] = []
  if (/\benqueue\b/i.test(code)) ops.push("enqueue")
  if (/\bretry\b/i.test(code)) ops.push("retry")
  if (/\bcommit\b/i.test(code)) ops.push("commit")
  if (/\bonError\b|\brollback\b|\brevert\b/i.test(code)) ops.push("rollback")
  return ops.length > 0 ? ops : ["enqueue", "rollback"]
}

const buildOfflineSyncInput = (filePath: string, code: string, hasQueue: boolean): ExpoOfflineSyncInput => {
  const storageBackend = detectStorageBackend(code)
  const name =
    filePath
      .split("/")
      .pop()
      ?.replace(/\.[jt]sx?$/, "") ?? filePath
  return {
    name,
    rollbackMode: hasWholesaleRollbackCue(filePath, code) ? "wholesale" : "per-id",
    idempotencyKeyStable: !hasRotatingIdempotencyCue(hasQueue, code),
    ...(hasQueue ? { persistsLog: storageBackend !== undefined } : {}),
    queueOps: detectQueueOps(code),
    ...(storageBackend !== undefined ? { storageBackend } : {}),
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

/** Extract literal navigation actions (`router.push`, `router.replace`, `router.back`, `router.reset`) from Expo Router code. */
export const extractExpoNavActions = (code: string): readonly ExpoNavActionSpec[] => {
  const out: ExpoNavActionSpec[] = []
  const re = /\brouter\.(push|replace|navigate|back|dismissAll)\(\s*(?:["'](\/[^"'?#]*)["'])?/g
  let m: RegExpExecArray | null = re.exec(code)
  while (m !== null) {
    const method = m[1]
    const route = m[2]
    if (method === "back") out.push({ kind: "pop" })
    else if (method === "dismissAll") out.push({ kind: "reset" })
    else if (method === "replace" && route !== undefined) out.push({ kind: "replace", route })
    else if (route !== undefined) out.push({ kind: "push", route })
    m = re.exec(code)
  }
  return out
}

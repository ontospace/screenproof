import { always, searchCondition, type RouteCondition } from "../../check/routing/condition"
import { optionalVariants, splitPattern } from "../../check/routing/segments"
import type { RouteSegment } from "../../check/routing/types"
import { safeDafnyIdent, type FrameworkComposeOptions } from "../compose-helpers"
import { routeGuardDafny } from "./guard-dafny"
import { composeProof, dafnyString, missingProof, navigationRule, type ExpoKernelComposeResult, type FrameworkObligation } from "./proof"

export interface ExpoDeepLinkSpec {
  readonly tabIdx: number
  readonly route: string
}

export interface ExpoNavActionSpec {
  readonly kind: "push" | "pop" | "replace" | "reset" | "dismissTo" | "switch"
  readonly route?: string
  readonly tabIdx?: number
  readonly guard?: RouteCondition
  readonly location?: string
  readonly tabOperation?:
    | { readonly kind: "jump"; readonly target: string; readonly declared: readonly string[] }
    | { readonly kind: "reset"; readonly index: number; readonly targets: readonly string[]; readonly declared: readonly string[] }
}

/** A route pattern, or the segments that an extractor read from file names. */
export type ExpoKnownRoute = string | { readonly pattern: string; readonly segments: readonly RouteSegment[] }

export interface ExpoNavGraphInput {
  readonly name: string
  readonly knownRoutes: readonly ExpoKnownRoute[]
  readonly tabCount?: number
  readonly deepLinks?: readonly ExpoDeepLinkSpec[]
  readonly actions?: readonly ExpoNavActionSpec[]
  /** Use the explicitly supplied custom pop transition, which can pop the root. */
  readonly allowEmptyStackPop?: boolean
  /** Use the explicitly supplied custom switch transition, which keeps the previous tab focused. */
  readonly allowMultiFocus?: boolean
  readonly file?: string
}

type PatternPart = { readonly kind: "group" | "literal"; readonly value: string } | { readonly kind: "rest"; readonly optional: boolean } | { readonly kind: "parameter" }
type HrefPart = Extract<PatternPart, { kind: "group" | "literal" }>
const splitParts = (path: string): string[] =>
  path
    .split(/[?#]/, 1)[0]!
    .split("/")
    .filter((part) => part !== "")
const isGroup = (part: string): boolean => part.startsWith("(") && part.endsWith(")")
const patternPart = (segment: RouteSegment): PatternPart => {
  if (segment.kind === "group") return { kind: "group", value: segment.value }
  if (segment.kind === "wildcard") return { kind: "rest", optional: segment.required !== true }
  if (segment.kind === "param") return { kind: "parameter" }
  return { kind: "literal", value: decodeURIComponent(segment.value) }
}
const routeText = (route: ExpoKnownRoute): string => (typeof route === "string" ? route : route.pattern)
const parseHref = (path: string): HrefPart[] => splitParts(path).map((part) => ({ kind: isGroup(part) ? "group" : "literal", value: decodeURIComponent(part) }))
const strSeq = (parts: readonly PatternPart[]): string =>
  `[${parts
    .map((part) => {
      if (part.kind === "group") return `RouteGroup(${dafnyString(part.value)})`
      if (part.kind === "literal") return `RouteLiteral(${dafnyString(part.value)})`
      if (part.kind === "rest") return `RouteRest(${part.optional})`
      return "RouteParameter"
    })
    .join(", ")}]`
const hrefSeq = (parts: readonly HrefPart[]): string => `[${parts.map((part) => `${part.kind === "group" ? "HrefGroup" : "HrefLiteral"}(${dafnyString(part.value)})`).join(", ")}]`

const hasHref = (pattern: readonly PatternPart[], href: readonly HrefPart[]): boolean => {
  const part = pattern[0]
  if (part === undefined) return href.length === 0
  const next = href[0]
  if (part.kind === "group") return next?.kind === "group" ? next.value === part.value && hasHref(pattern.slice(1), href.slice(1)) : hasHref(pattern.slice(1), href)
  if (part.kind === "rest") return pattern.length === 1 && (part.optional || href.length > 0) && href.every((segment) => segment.kind === "literal")
  return next?.kind === "literal" && (part.kind === "parameter" || part.value === next.value) && hasHref(pattern.slice(1), href.slice(1))
}

const declarations = (input: ExpoNavGraphInput, patterns: readonly PatternPart[][]): string => {
  const routes = patterns.map((_, index) => index)
  const alternatives = patterns.map((pattern, index) => `if MatchesExpoHref(${strSeq(pattern)}, href) then ${index} else `).join("")
  const numTabs = input.tabCount
  const hasTabProof = numTabs !== undefined && numTabs > 0
  return `  function FindRoute(href: seq<HrefPart>): int { ${alternatives}-1 }
  function KnownRoutes(): seq<int> { [${routes.join(", ")}] }${
    hasTabProof
      ? `
  function TabCount(): int { ${numTabs} }`
      : ""
  }`
}

export const verifyExpoNavigationWithBayleaf = async (input: ExpoNavGraphInput, options: FrameworkComposeOptions = {}): Promise<ExpoKernelComposeResult> => {
  const module = `ExpoNav_${safeDafnyIdent(input.name, "nav")}`
  const subject = input.file ?? input.name
  const id = { kernelId: "expo/NavigationLifecycle", property: "Reachable Expo Router actions resolve to declared routes and tab indices", subject, ruleId: navigationRule }
  const absent = (reason: string) => missingProof(id, "ExpoNavigationLifecycle", reason)
  const allActions: readonly ExpoNavActionSpec[] = [...(input.actions ?? []), ...(input.deepLinks ?? []).map((item) => ({ kind: "push" as const, ...item }))]
  const tabs = input.tabCount
  if (tabs !== undefined && (!Number.isSafeInteger(tabs) || tabs <= 0)) return absent("The Expo tab count must be a positive safe integer.")
  if (input.knownRoutes.length === 0) return absent("No screen route catalogue is available for these Expo navigation actions.")
  if (allActions.length > 200 || input.knownRoutes.length > 600) return absent("The route catalogue or action set exceeds the navigation solver budget.")
  const routes = input.knownRoutes.map((route) => (typeof route === "string" ? splitPattern(route) : route.segments))
  if (routes.some((segments) => segments.length > 24)) return absent("A registered Expo path exceeds the supported 24 segments.")
  const variants = (segments: readonly RouteSegment[]): number => 2 ** segments.filter((segment) => "optional" in segment && segment.optional === true).length
  if (routes.reduce((total, segments) => total + variants(segments), 0) > 600) return absent("The optional route segments exceed the navigation solver budget.")
  let patterns: PatternPart[][]
  try {
    patterns = routes.flatMap(optionalVariants).map((segments) => segments.map(patternPart))
  } catch {
    return absent("A registered Expo path has an invalid percent escape.")
  }
  const obligations: FrameworkObligation[] = []
  const lemmas: string[] = []
  for (const action of allActions) {
    const when = action.guard ?? always
    const reach = searchCondition(when)
    if (reach.status !== "sat") {
      if (reach.status === "unsat") continue
      return absent(`Could not establish feasibility at ${action.location ?? subject} within the route branch budget.`)
    }
    if (action.route === undefined && action.kind !== "pop" && action.kind !== "reset" && action.kind !== "switch" && action.tabOperation === undefined) {
      return absent(`Could not resolve a target for Expo action "${action.kind}".`)
    }
    if (action.tabIdx !== undefined && (!Number.isSafeInteger(action.tabIdx) || tabs === undefined))
      return absent("The tab action needs a declared finite tab count and integer index.")
    const guard = routeGuardDafny(when)
    const ensures: string[] = []
    const args = guard.parameters.length > 0 ? [guard.parameters] : []
    const requires: string[] = []
    const body: string[] = []
    const safeGuard = guard.consistency === "true" ? guard.expression : `(${guard.consistency}) && (${guard.expression})`
    const condition = (value: string) => `    ensures (${safeGuard}) ==> (${value})`
    let replayable = true
    if (action.tabOperation !== undefined) {
      const operation = action.tabOperation
      const declared = `[${operation.declared.map(dafnyString).join(", ")}]`
      if (operation.kind === "jump") {
        ensures.push(condition(`ExpoTabDeclared(${declared}, ${dafnyString(operation.target)})`))
        replayable = !operation.declared.includes(operation.target)
      } else {
        if (!Number.isSafeInteger(operation.index)) return absent("The reset tab index is not an exact integer.")
        ensures.push(condition(`ExpoTabResetValid(${declared}, [${operation.targets.map(dafnyString).join(", ")}], ${operation.index})`))
        replayable = operation.index < 0 || operation.index >= operation.targets.length || !operation.targets.every((name) => operation.declared.includes(name))
      }
    } else if (action.route !== undefined) {
      let target: HrefPart[]
      try {
        target = parseHref(action.route)
      } catch {
        return absent(`Expo href "${action.route}" has an invalid percent escape.`)
      }
      if (target.length > 24) return absent(`Expo href "${action.route}" exceeds the supported 24 segments.`)
      const route = `FindRoute(${hrefSeq(target)})`
      ensures.push(condition(`${route} in KnownRoutes()`))
      if (action.tabIdx !== undefined) ensures.push(condition(`ResolveDeepLink(KnownRoutes(), TabCount(), ${action.tabIdx}, ${route}).Resolved?`))
      replayable = !patterns.some((p) => hasHref(p, target)) || (action.tabIdx !== undefined && (action.tabIdx < 0 || action.tabIdx >= tabs!))
    } else if (action.kind === "switch" && action.tabIdx !== undefined) {
      ensures.push(condition(`0 <= ${action.tabIdx} < TabCount()`))
      replayable = action.tabIdx < 0 || action.tabIdx >= tabs!
    } else if (action.kind === "pop" || action.kind === "reset") {
      const operation = action.kind === "pop" ? "PopRoute" : "ExpoRootOnly"
      args.unshift("s: NavState")
      requires.push("    requires ValidNav(s)")
      ensures.push(condition(`ValidNav(${operation}(s))`))
      body.push(action.kind === "pop" ? "PopPreservesValidAndNonEmpty(s);" : "ExpoRootOnlyPreservesValid(s);")
      replayable = false
    } else return absent("A switch action needs the target tab index.")
    const member = `NavAction_${obligations.length}`
    const message =
      action.tabOperation !== undefined
        ? `Navigation action "${action.kind}" targets a tab or reset index outside the declared tabs.`
        : action.route !== undefined
          ? `Navigation action "${action.kind}" cannot resolve "${action.route}" to a declared route and tab.`
          : `Navigation action "${action.kind}" violates the Expo route or tab invariant.`
    const witness = replayable
      ? JSON.stringify({
          action: action.kind,
          route: action.route,
          tabIdx: action.tabIdx,
          tabOperation: action.tabOperation,
          guard: [...reach.assignment],
          knownRoutes: input.knownRoutes.map(routeText),
        })
      : undefined
    obligations.push({ member, location: action.location ?? subject, message, ...(witness === undefined ? {} : { witness }) })
    lemmas.push(`  lemma ${member}(${args.join(", ")})\n${[...requires, ...ensures].join("\n")}\n  { ${body.join(" ")} }`)
  }
  if (input.allowEmptyStackPop || input.allowMultiFocus) {
    if (tabs === undefined) return absent("The custom Expo pop/switch transition needs a finite tab model.")
    if (input.allowEmptyStackPop) {
      const member = "CustomPopPreservesNavigation"
      const witness = JSON.stringify({ actions: ["initialize", "pop"], stackBefore: [routeText(input.knownRoutes[0]!)], stackAfter: [] })
      obligations.push({ member, location: subject, message: "The custom Expo pop removes the root screen.", witness })
      lemmas.push(`  function CustomPop(s: NavState): NavState requires ValidNav(s) {
    var tab := s.tabs[s.activeTab];
    NavState(s.tabs[s.activeTab := TabState(tab.stack[..|tab.stack|-1], tab.focused)], s.activeTab, s.knownRoutes)
  }
  lemma ${member}()
    ensures ValidNav(CustomPop(InitNav(KnownRoutes(), TabCount())))
  { InitNavValid(KnownRoutes(), TabCount()); }`)
    }
    if (input.allowMultiFocus && tabs > 1) {
      const member = "CustomSwitchPreservesFocus"
      obligations.push({
        member,
        location: subject,
        message: "The custom Expo switch keeps the previous tab focused.",
        witness: JSON.stringify({ actions: ["initialize", "switch tab 1"], focusedBefore: [0], focusedAfter: [0, 1] }),
      })
      lemmas.push(`  function CustomSwitch(s: NavState, target: int): NavState requires ValidNav(s) {
    if 0 <= target < |s.tabs| && target != s.activeTab then
      NavState(s.tabs[target := TabState(s.tabs[target].stack, true)], target, s.knownRoutes)
    else s
  }
  lemma ${member}()
    ensures ValidNav(CustomSwitch(InitNav(KnownRoutes(), TabCount()), 1))
  { InitNavValid(KnownRoutes(), TabCount()); }`)
    }
  }
  if (obligations.length === 0) return absent("No reachable Expo action supplied a navigation obligation.")
  const result = await composeProof(
    id,
    module,
    `module ${module} {
  import opened ExpoNavigationLifecycle
${declarations(input, patterns)}
${lemmas.join("\n")}
}`,
    obligations,
    options
  )
  if (result.result.status === "refuted" && result.witness === undefined) {
    return absent("The solver reported a navigation failure without a counterexample in the extracted model.")
  }
  return result
}

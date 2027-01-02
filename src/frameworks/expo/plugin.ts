import { extractRoutes, type ExtractedRouteMeta } from "../../extract/routes"
import { routeProject } from "../../extract/routes-root"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import { createVcCache } from "../../verify/cache"
import { getOrCreateDataflowProgram } from "../../verify/ts-dataflow"
import { inScope, makePluginComposeOpts } from "../plugin-helpers"
import { expoRules } from "../rule-definitions"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { verifyExpoNavigationWithBayleaf, verifyExpoOfflineSyncWithBayleaf } from "./compose"
import type { ExpoKnownRoute } from "./navigation-compose"
import type { ParsedSegment } from "../../check/routing/segments"
import { extractSourceNavigation } from "./navigation-extract"
import { extractOfflineModel } from "./offline-extract"
import { missingProof, navigationRule, offlineRule, recordProof, type ExpoKernelComposeResult } from "./proof"
import { loadTypeScript } from "../../verify/ast-utils"
import { at } from "./source-values"

const hasExpoCue = async (ctx: FrameworkVerifyContext): Promise<boolean> =>
  ctx.extractedRoutes?.some((route) => route.source === "expo-router") === true ||
  ctx.codeFiles.some((file) => /["'](?:expo-router|expo(?:\/|-)|react-native|@react-native-async-storage)/.test(file.code))

const unavailable = (subject: string, ruleId: string, reason: string): ExpoKernelComposeResult => {
  const nav = ruleId === navigationRule
  const kernelId = nav ? "expo/NavigationLifecycle" : "expo/OfflineSync"
  const property = nav ? "Expo Router actions target declared routes and tab indices" : "Expo offline queue replay and conflict behavior"
  return missingProof({ kernelId, property, ruleId, subject }, nav ? "ExpoNavigationLifecycle" : "ExpoOfflineSync", reason)
}

const expoSegment = (part: string, disk: string | undefined): ParsedSegment => {
  if (part === "*" || part === "*+") return { kind: "wildcard", required: part === "*+" || disk?.startsWith("[...") === true }
  if (part.startsWith("(") && part.endsWith(")")) return { kind: "group", value: part }
  if (part.startsWith(":")) return { kind: "param", name: part.slice(1).replace(/\?$/, ""), optional: part.endsWith("?") }
  return { kind: "static", value: part, optional: false, sensitive: true }
}

const catalogueFor = (path: string, routes: readonly ExtractedRouteMeta[]): ExpoKnownRoute[] | undefined => {
  const groups = new Map<string, ExpoKnownRoute[]>()
  for (const route of routes) {
    if (route.source !== "expo-router" || route.expo?.api === true) continue
    const root = route.expo?.root ?? ""
    const catalogue = groups.get(root) ?? []
    if (route.expo === undefined) {
      catalogue.push(route.pattern)
    } else {
      const segments = route.expo.qualified.map((part, index) => expoSegment(part, route.expo?.segments[index]))
      const pattern = `/${route.expo.qualified.map((part, index) => (part === "*" && route.expo?.segments[index]?.startsWith("[...") ? "*+" : part)).join("/")}`
      catalogue.push({ pattern, segments })
    }
    groups.set(root, catalogue)
  }
  if (groups.size === 0) return []
  const file = path.replaceAll("\\", "/").replace(/^\.\//, "")
  const enclosing = [...groups.keys()]
    .filter((root) => {
      const project = routeProject(root)
      return project === "." || file.startsWith(project + "/")
    })
    .sort((a, b) => routeProject(b).length - routeProject(a).length)
  return enclosing[0] === undefined ? undefined : groups.get(enclosing[0])
}

const verifyExpo = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const coveredRuleIds = new Set<string>()
  const trustBoundary: TrustBoundaryItem[] = []
  const output = { findings, proved, coveredRuleIds, trustBoundary }
  const enabled = (id: string) => ctx.enabledRuleIds === undefined || ctx.enabledRuleIds.has(id)
  if (!enabled(navigationRule) && !enabled(offlineRule)) return output
  const compiler = await loadTypeScript()
  if (compiler === undefined) {
    for (const id of [navigationRule, offlineRule].filter(enabled)) recordProof(unavailable("Expo", id, "TypeScript is unavailable for Expo source lowering."), findings, proved)
    return output
  }
  const program = await getOrCreateDataflowProgram(compiler, ctx.codeFiles)
  const opts = makePluginComposeOpts(ctx, ctx.cache ?? createVcCache())
  const scoped = ctx.codeFiles.filter((file) => inScope(file.path, ctx.onlyFiles))
  const outcomes: ExpoKernelComposeResult[] = []
  if (enabled(navigationRule)) {
    const routes =
      ctx.extractedRoutes ??
      (
        await extractRoutes({
          filePaths: ctx.allProjectPaths,
          files: ctx.codeFiles.map((file) => ({ filePath: file.path, source: file.code })),
          ts: compiler,
        })
      ).entries
    for (const file of scoped) {
      const input = await extractSourceNavigation(program, file.path, routes)
      if (input.actions.length === 0 && input.issues.length === 0) continue
      for (const issue of input.issues) outcomes.push(unavailable(at(issue.node), navigationRule, issue.reason))
      if (input.actions.length === 0 || input.issues.length > 0) continue
      const catalogue = catalogueFor(file.path, routes)
      if (catalogue === undefined || ctx.skipSmt === true) {
        outcomes.push(
          unavailable(file.path, navigationRule, catalogue === undefined ? "Could not choose the file's Expo Router application root." : "SMT verification is disabled.")
        )
        continue
      }
      outcomes.push(await verifyExpoNavigationWithBayleaf({ name: file.path, file: file.path, knownRoutes: catalogue, actions: input.actions }, opts))
    }
  }
  if (enabled(offlineRule)) {
    for (const file of scoped) {
      const model = await extractOfflineModel(program, file.path)
      if (model === undefined) continue
      outcomes.push(ctx.skipSmt === true ? unavailable(file.path, offlineRule, "SMT verification is disabled.") : await verifyExpoOfflineSyncWithBayleaf(model, opts))
    }
  }
  for (const result of outcomes) recordProof(result, findings, proved)
  for (const id of [navigationRule, offlineRule]) {
    const matches = outcomes.filter((outcome) => outcome.ruleId === id)
    if (matches.length > 0 && matches.every((outcome) => outcome.result.status === "proved" || outcome.result.status === "refuted")) coveredRuleIds.add(id)
  }
  return output
}

export const expoFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "expo",
  displayName: "Expo / React Native",
  phase: "extract",
  packages: ["expo", "react-native", "expo-router"],
  kernels: [
    { id: "expo/NavigationLifecycle", moduleName: "ExpoNavigationLifecycle" },
    { id: "expo/OfflineSync", moduleName: "ExpoOfflineSync" },
  ],
  rules: expoRules,
  cue: hasExpoCue,
  verify: verifyExpo,
}

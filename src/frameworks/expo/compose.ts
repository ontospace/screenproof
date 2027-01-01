import { getOrCreateDataflowProgram } from "../../verify/ts-dataflow"
import type { FrameworkComposeOptions } from "../compose-helpers"
import type { ExpoDeepLinkSpec, ExpoNavActionSpec } from "./navigation-compose"
import { extractSourceNavigation } from "./navigation-extract"
import { loadSourceCompiler } from "./source-bindings"

export { verifyExpoNavigationWithBayleaf } from "./navigation-compose"
export { verifyExpoOfflineSyncWithBayleaf } from "./offline-compose"
export { detectExpoOfflineSyncInput } from "./offline-extract"
export type { ExpoDeepLinkSpec, ExpoNavActionSpec, ExpoNavGraphInput } from "./navigation-compose"
export type { ExpoOfflineQueueOp, ExpoOfflineSyncInput } from "./offline-model"
export type { ExpoKernelComposeResult } from "./proof"
export type ExpoComposeOptions = FrameworkComposeOptions

/** Extract callable Expo Router actions with their source paths. */
export const extractExpoNavActions = (code: string): readonly ExpoNavActionSpec[] => {
  const ts = loadSourceCompiler()
  if (ts === undefined) return []
  const path = "navigation.tsx"
  const program = getOrCreateDataflowProgram(ts, [{ path, code }])
  return extractSourceNavigation(program, path, []).actions
}

/** A deep link needs an explicit tab selector. Router hrefs alone do not specify one. */
export const extractExpoDeepLinks = (code: string, tabCount?: number): readonly ExpoDeepLinkSpec[] =>
  extractExpoNavActions(code).flatMap((item) =>
    item.route === undefined || item.tabIdx === undefined || tabCount === undefined ? [] : [{ route: item.route, tabIdx: item.tabIdx }]
  )

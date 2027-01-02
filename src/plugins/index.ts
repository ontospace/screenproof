// Barrel exporting all 9 first-party declarative Screenproof plugin packs.
import type { ScreenproofPlugin, ScreenproofRule } from "../kernel/types"
import { a11yStrictPlugin } from "./a11y-strict"
import { agenticPlugin } from "./agentic"
import { compliancePlugin } from "./compliance"
import { corePlugin } from "./core"
import { cssPlugin } from "./css"
import { cssMarkupPlugin } from "./css-markup"
import { performancePlugin } from "./performance"
import { reactPlugin } from "./react"
import { securityStrictPlugin } from "./security-strict"

export { a11yStrictPlugin } from "./a11y-strict"
export { agenticPlugin } from "./agentic"
export { createPluginAst, createPluginAstSync } from "./ast"
export type { PluginAstCall, PluginAstExport, PluginAstFile, PluginAstFunction, PluginAstImport, PluginAstJsxElement, PluginAstOptions } from "./ast"
export { compliancePlugin } from "./compliance"
export { corePlugin } from "./core"
export { cssPlugin, makeCssPlugin } from "./css"
export { cssMarkupPlugin, makeCssMarkupPlugin } from "./css-markup"
export { performancePlugin } from "./performance"
export { reactPlugin } from "./react"
export { securityStrictPlugin } from "./security-strict"

/** All nine built-in Screenproof plugin packs in canonical order. */
export const ALL_BUILTIN_PLUGINS: readonly ScreenproofPlugin[] = [
  corePlugin,
  reactPlugin,
  a11yStrictPlugin,
  securityStrictPlugin,
  compliancePlugin,
  agenticPlugin,
  performancePlugin,
  cssPlugin,
  cssMarkupPlugin,
]

/** Return a flat list of every rule across all built-in plugin packs. */
export const listAllRules = (): readonly ScreenproofRule[] => ALL_BUILTIN_PLUGINS.flatMap((plugin) => plugin.rules)

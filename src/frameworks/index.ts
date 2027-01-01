import { nodeFrameworkPlugin } from "./node/plugin"
// Built-in framework plugin registry barrel registering frontend, server, platform, and data-layer plugins.
import { webFrameworkPlugin } from "./web/plugin"
import { angularFrameworkPlugin } from "./angular/plugin"
import { dbFrameworkPlugin } from "./db/plugin"
import { effectFrameworkPlugin } from "./effect/plugin"
import { exactFrameworkPlugin } from "./exact/plugin"
import { expoFrameworkPlugin } from "./expo/plugin"
import { httpFrameworkPlugin } from "./http/plugin"
import { nextjsFrameworkPlugin } from "./nextjs/plugin"
import { prismaFrameworkPlugin } from "./prisma/plugin"
import { reactFrameworkPlugin } from "./react/plugin"
import { installFramework } from "./registry"
import { solidFrameworkPlugin } from "./solid/plugin"
import { svelteFrameworkPlugin } from "./svelte/plugin"
import type { FrameworkPlugin } from "./types"
import { vueFrameworkPlugin } from "./vue/plugin"

export const BUILTIN_FRAMEWORK_PLUGINS: readonly FrameworkPlugin[] = [
  reactFrameworkPlugin,
  effectFrameworkPlugin,
  expoFrameworkPlugin,
  exactFrameworkPlugin,
  vueFrameworkPlugin,
  svelteFrameworkPlugin,
  solidFrameworkPlugin,
  angularFrameworkPlugin,
  nextjsFrameworkPlugin,
  httpFrameworkPlugin,
  dbFrameworkPlugin,
  prismaFrameworkPlugin,
  webFrameworkPlugin,
  nodeFrameworkPlugin,
]

for (const plugin of BUILTIN_FRAMEWORK_PLUGINS) installFramework(plugin)

export { defineSourceFramework, type SourceGroup, type SourceFrameworkDefinition } from "./source"
export {
  webFrameworkPlugin,
  nodeFrameworkPlugin,
  angularFrameworkPlugin,
  dbFrameworkPlugin,
  effectFrameworkPlugin,
  exactFrameworkPlugin,
  expoFrameworkPlugin,
  httpFrameworkPlugin,
  nextjsFrameworkPlugin,
  prismaFrameworkPlugin,
  reactFrameworkPlugin,
  solidFrameworkPlugin,
  svelteFrameworkPlugin,
  vueFrameworkPlugin,
}
export {
  getAllFrameworkCatalogRules,
  getAllFrameworkKernelSpecs,
  getFrameworkPlugin,
  getFrameworkPlugins,
  registerFrameworkPlugin,
  runFrameworkPlugins,
  unregisterFrameworkPlugin,
} from "./registry"
export type {
  FrameworkKernelSpec,
  FrameworkPhase,
  FrameworkPlugin,
  FrameworkPluginInput,
  FrameworkRuleSpec,
  FrameworkSourceFile,
  FrameworkVerifyContext,
  FrameworkVerifyOutput,
  FrameworkVerifyPartialOutput,
  InternalFrameworkVerifyContext,
} from "./types"

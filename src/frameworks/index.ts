// lemmascript-exempt(io-adapter): Built-in framework plugin registry barrel registering React, Effect, Expo, and Exact plugins.
import { effectFrameworkPlugin } from "./effect/plugin"
import { exactFrameworkPlugin } from "./exact/plugin"
import { expoFrameworkPlugin } from "./expo/plugin"
import { reactFrameworkPlugin } from "./react/plugin"
import { registerFrameworkPlugin } from "./registry"
import type { FrameworkPlugin } from "./types"

export const BUILTIN_FRAMEWORK_PLUGINS: readonly FrameworkPlugin[] = [reactFrameworkPlugin, effectFrameworkPlugin, expoFrameworkPlugin, exactFrameworkPlugin]

for (const plugin of BUILTIN_FRAMEWORK_PLUGINS) registerFrameworkPlugin(plugin)

export { effectFrameworkPlugin, exactFrameworkPlugin, expoFrameworkPlugin, reactFrameworkPlugin }
export {
  getAllFrameworkCatalogRules,
  getAllFrameworkKernelSpecs,
  getFrameworkPlugin,
  getFrameworkPlugins,
  registerFrameworkPlugin,
  runFrameworkPlugins,
  unregisterFrameworkPlugin,
} from "./registry"
export type { FrameworkCatalogRule, FrameworkKernelSpec, FrameworkPhase, FrameworkPlugin, FrameworkSourceFile, FrameworkVerifyContext, FrameworkVerifyOutput } from "./types"

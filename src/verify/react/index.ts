// Node entry point supplies the optional Z3 procedure to the browser-safe React model.
import { runZ3Smt2 } from "../smt"
import { verifyReactComponent as portableComponent, verifyReactTree as portableTree, type ReactComponentAnalysisOptions, type ReactTreeAnalysisOptions } from "./portable"

export type {
  EffectTerminationLattice,
  HookSummary,
  ReactComponentAnalysisOptions,
  ReactEffectKind,
  ReactFinding,
  ReactFindingCode,
  ReactRuleCheck,
  ReactTreeAnalysisOptions,
  ReactTreeComponentSource,
  ReactTreeOptions,
  ReactTreeReport,
  ReactVerificationReport,
  ReactVerifyOptions,
} from "./portable"

export const verifyReactComponent = async (source: string, opts: ReactComponentAnalysisOptions = {}) => portableComponent(source, opts, runZ3Smt2)

export const verifyReactTree = async (opts: ReactTreeAnalysisOptions) => portableTree(opts, runZ3Smt2)
export { ReactProvider, type ReactDelivery, type ReactInput, type ReactEffectScenario } from "./effect-environment"
export { stringifyReactResponseScenario, parseReactResponseScenario } from "./response-replay"
export { verifyReactResponseScenario, type ReactResponseScenario, type ResponseScenarioResult } from "./response-scenario"
export { verifyReactEffectScenario, type EffectScenarioResult } from "./effect-scenario"

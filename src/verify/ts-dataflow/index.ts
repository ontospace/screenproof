// Shared TypeScript-checker-backed program, basic-block CFG, and forward data-flow core.
export { createDataflowProgram, createDataflowProgramCache, getOrCreateDataflowProgram, type DataflowFile, type DataflowProgram, type DataflowProgramCache } from "./program"
export { buildCfg, findLoops, type CfgBlock, type CfgEdge, type CfgEdgeKind, type CfgGraph, type CfgLoop, type CfgOp } from "./cfg"
export {
  emptyDataflowState,
  isAwaitedResultOf,
  isUnmutatedAlias,
  mayAliases,
  queryFactDominates,
  runDataflow,
  stateAtOp,
  type AliasState,
  type DataflowResult,
  type DataflowState,
  type DefSite,
  type DominanceQuery,
  type DominanceResult,
  type MutationKill,
} from "./facts"
// Node-backed workspace/module resolution exports live in "./resolver" to keep this barrel browser-portable.

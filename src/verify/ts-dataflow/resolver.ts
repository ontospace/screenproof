// Node-backed workspace, tsconfig paths, and package.json #imports resolution. Kept out of the browser-portable `ts-dataflow` barrel.
export { configCandidates, projectPaths } from "./project-paths"
export { projectInputs, resolveProjectModules, type LinkedProject, type ProjectLinkOptions } from "./project-binding"
export {
  acceptsVersion,
  consumerRequest,
  metadataPaths,
  packageAt,
  runtimeEntry,
  runtimeImport,
  substituteJsToTsCandidates,
  workspacePatterns,
  type Manifest,
} from "./workspace-config"

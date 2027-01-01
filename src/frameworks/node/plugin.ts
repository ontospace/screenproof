import { defineSourceFramework } from "../source"
import { hostRules, runHost } from "./host"

export const nodeFrameworkPlugin = defineSourceFramework({
  id: "node",
  displayName: "Node.js",
  phase: "extract",
  groups: [{ kernels: [{ id: "node/NodeHostStreamsKernel", moduleName: "NodeHostStreamsKernel" }], rules: hostRules, run: runHost }],
})

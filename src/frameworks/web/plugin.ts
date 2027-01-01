import { policyRules, runPolicy } from "./policy"
import { loopRules, runLoop } from "./loop"
import { fetchRules, runFetch } from "./fetch"
import { storageRules, runStorage } from "./storage"
import { navRules, runNav } from "./nav"
import { jsRules, runJs } from "./js"
import { defineSourceFramework } from "../source"
import { domRules, runDom } from "./dom"

export const webFrameworkPlugin = defineSourceFramework({
  id: "web",
  displayName: "Web platform",
  phase: "extract",
  groups: [
    { kernels: [{ id: "web/SecurityActivationPolicyKernel", moduleName: "WebSecurityActivationPolicyKernel" }], rules: policyRules, run: runPolicy },
    { kernels: [{ id: "web/EventLoopCausalityKernel", moduleName: "WebEventLoopCausalityKernel" }], rules: loopRules, run: runLoop },
    { kernels: [{ id: "web/FetchStreamsAbortKernel", moduleName: "WebFetchStreamsAbortKernel" }], rules: fetchRules, run: runFetch },
    { kernels: [{ id: "web/StorageWorkerMemoryKernel", moduleName: "WebStorageWorkerMemoryKernel" }], rules: storageRules, run: runStorage },
    { kernels: [{ id: "web/NavigationHistoryFormsKernel", moduleName: "WebNavigationHistoryFormsKernel" }], rules: navRules, run: runNav },
    { kernels: [{ id: "web/JsRuntimeSemanticsKernel", moduleName: "WebJsRuntimeSemanticsKernel" }], rules: jsRules, run: runJs },
    { kernels: [{ id: "web/DomLayoutFocusKernel", moduleName: "WebDomLayoutFocusKernel" }], rules: domRules, run: runDom },
  ],
})

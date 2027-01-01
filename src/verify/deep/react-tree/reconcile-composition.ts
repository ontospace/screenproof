import { computeDigest } from "../../../receipt"
import type { TsNode } from "../../ast-utils"
import { runKernelObligations, uniqueModuleName } from "./bayleaf-lower"
import { ruleId } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"

export type ReconcileQueries = Map<string, ReturnType<typeof runKernelObligations>>

export const composeReconcile = (code: string, site: TsNode, contract: string, opts: ReactTreeDeepOptions, queries: ReconcileQueries, proof = "") => {
  const digest = computeDigest(site.getSourceFile().text).slice(4, 20)
  const goal = `  lemma User_${digest}_${site.pos}()\n    ensures ${contract}\n  { ${proof} }`
  const key = `${code}\n${goal}`
  const hit = queries.get(key)
  if (hit !== undefined) return hit
  const module = uniqueModuleName("UserReconcile", key)
  const source = `module ${module} { import opened ReactReconcileHydration\n${goal}\n}`
  const result = runKernelObligations("react/ReconcileHydration", module, source, `${module}.dfy`, opts, ruleId(code))
  queries.set(key, result)
  return result
}

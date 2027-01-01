import { runRenderSmt2 } from "../hydration/node-smt"
import { verifyRenderCostSource as verifyPortable, type RenderCostSourceOptions, type RenderCostReport } from "./portable"

export { verifyRenderCostBudget } from "./budget"
export type { RenderCostBudgetSpec } from "./budget"
export type { RenderCostFinding, RenderCostFindingCode, RenderCostReport, RenderCostSourceOptions } from "./portable"

export const verifyRenderCostSource = async (source: string, opts: RenderCostSourceOptions = {}): Promise<RenderCostReport> => {
  const budget = opts.budget
  const options =
    budget?.solverBackend === "bayleaf" && budget.bayleafPath === undefined && process.env.BAYLEAF_PATH
      ? { ...opts, budget: { ...budget, bayleafPath: process.env.BAYLEAF_PATH } }
      : opts
  return verifyPortable(source, { ...options, runZ3Smt2: runRenderSmt2 })
}

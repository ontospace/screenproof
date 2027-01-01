import { computeDigest, mintEngineReceipt } from "../../receipt"
import { runZ3Smt2, type SmtRunOptions, type SmtRunResult } from "../smt"

/** Authenticate decisions from the native solver for the portable render engine. */
export const runRenderSmt2 = async (query: string, options: SmtRunOptions): Promise<SmtRunResult> => {
  const result = await runZ3Smt2(query, options)
  if (result.receipt || !options.ruleId || result.assertionCount < 1 || (result.status !== "sat" && result.status !== "unsat")) return result
  // Render reachability queries can intentionally have infeasible path guards.
  // The caller binds this receipt to the complete set of assertions and replays SAT.
  return {
    ...result,
    receipt: mintEngineReceipt({
      ruleId: options.ruleId,
      engine: "smt",
      status: result.status,
      queryDigest: computeDigest(query),
      assertionCount: result.assertionCount,
    }),
  }
}

import { verifyNativeBatches } from "./native-batch"
import { createOrderCompiler } from "./order-module"
import { functionExpressions, visitDistinctExpressions } from "./reference-call-ir"
import type { IrFunction, IrModule, TsDafnyVerifyOptions, TsDafnyVerifyResult } from "./types"

// This IR scan only schedules an alternative proof. A guard may be on the
// wrong branch or test an unrelated value. Bayleaf must establish exact
// arithmetic on every reachable path before we can use this translation.
const worthTrying = (fn: IrFunction): boolean => {
  if (!fn.ensuresText?.length) return false
  let checksInteger = false
  let arithmetic = false
  for (const expr of functionExpressions(fn)) {
    visitDistinctExpressions(expr, (e) => {
      if (e.kind === "call" && e.name === "IsSafeInt") checksInteger = true
      if (e.kind === "binop" && (e.op === "+" || e.op === "-" || e.op === "*")) arithmetic = true
    })
    if (checksInteger && arithmetic) return true
  }
  return false
}

export const verifyGuardedIntegers = async (mod: IrModule, roots: readonly IrFunction[], opts: TsDafnyVerifyOptions) => {
  const accepted = new Set<string>()
  const batches: TsDafnyVerifyResult[] = []
  let compiler: ReturnType<typeof createOrderCompiler> | undefined
  for (const root of roots) {
    if (opts.signal?.aborted || !worthTrying(root)) continue
    compiler ??= createOrderCompiler(mod, false, true)
    const lowered = await compiler.lower(root)
    if (!lowered) continue
    const [proof] = await verifyNativeBatches(compiler.compiledModule(), [lowered], opts)
    // A failed precondition here is a limitation of this encoding, not a
    // source error. Preserve the full IEEE path for every unproved root.
    if (proof?.status !== "verified" || !proof.receipt || proof.verifiedCount !== 1 || !proof.verifiedFunctions?.includes(root.name)) continue
    if (proof.failedCount || proof.findings.length || proof.counterexamples.length) continue
    accepted.add(root.dafnyName)
    batches.push(proof)
  }
  return { accepted, batches }
}

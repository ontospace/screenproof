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
    const lowered = compiler.lower(root)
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

const signedCandidate = (fn: IrFunction): boolean => {
  if (!fn.ensuresText?.length) return false
  let sameValue = false
  let safe = false
  let indexed = false
  for (const part of functionExpressions(fn)) {
    visitDistinctExpressions(part, (e) => {
      if (e.kind === "call" && e.name === "JsSameValue") sameValue = true
      if (e.kind === "call" && e.name === "IsSafeInt") safe = true
      if (e.kind === "index" || e.kind === "indexUpdate") indexed = true
    })
    if (sameValue || (safe && indexed)) return true
  }
  return false
}

// Keep the original FP closure available. A rank conversion is a partial
// operation. Even a single unproved conversion in a dependency invalidates
// that alternative, and a signed-rank countermodel may use a non-IEEE code.
export const verifyFloatBatches = async (source: IrModule, floats: IrModule, roots: readonly IrFunction[], opts: TsDafnyVerifyOptions): Promise<readonly TsDafnyVerifyResult[]> => {
  if (!roots.length || opts.signal?.aborted) return verifyNativeBatches(floats, roots, opts)
  const active = new Set(roots.map((fn) => fn.dafnyName))
  const compiler = createOrderCompiler(source, false, false, true)
  const candidates: IrFunction[] = []
  for (const fn of source.functions) {
    if (!active.has(fn.dafnyName) || !signedCandidate(fn)) continue
    const compiled = compiler.lower(fn)
    if (compiled) candidates.push(compiled)
  }
  if (!candidates.length) return verifyNativeBatches(floats, roots, opts)
  const ranked = await verifyNativeBatches(compiler.compiledModule(), candidates, opts)
  const certified = ranked.flatMap((batch) => batch.verifiedFunctions ?? [])
  const complete = ranked.every((batch) => batch.status === "verified" && batch.receipt && !batch.failedCount && !batch.findings.length && !batch.counterexamples.length)
  if (!complete || certified.length !== candidates.length || candidates.some((fn) => !certified.includes(fn.name))) return verifyNativeBatches(floats, roots, opts)
  const covered = new Set(candidates.map((fn) => fn.dafnyName))
  return [
    ...ranked,
    ...(await verifyNativeBatches(
      floats,
      roots.filter((fn) => !covered.has(fn.dafnyName)),
      opts
    )),
  ]
}

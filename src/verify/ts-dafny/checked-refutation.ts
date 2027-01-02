import { replayedPostcondition } from "./contract-findings"
import { rootId, verifyNativeBatches, type NativeBatch } from "./native-batch"
import { visitStatements } from "./reference-call-ir"
import { referenceWitness } from "./reference-witness"
import type { IrExpr, IrFunction, IrModule, TsDafnyVerifyOptions } from "./types"

// A replay gives a concrete input, not a solver verdict. Check the input
// against every original requirement, execute the same lowered body, and
// prove the negation of the exact clause that failed in the source machine.
// The method has no arguments and no assumptions about the heap.
export const checkSignedRefutation = async (mod: IrModule, fn: IrFunction, opts: TsDafnyVerifyOptions): Promise<NativeBatch | undefined> => {
  if (!fn.sourcePostconditions?.length || !fn.hasReferenceModel || !fn.isMethod || fn.bodyExpr || fn.isRecursive || fn.expandedCalls === undefined) return
  let loop = false
  visitStatements(fn.body, (s) => {
    if (s.kind === "while") loop = true
  })
  if (!loop || opts.signal?.aborted) return
  const sample = await replayedPostcondition(mod, fn)
  if (!sample || opts.signal?.aborted) return
  const { input, witness } = sample
  const index = fn.sourcePostconditions[input.clause]
  if (index === undefined || !fn.ensures[index] || !fn.ensuresText?.[input.clause]) return

  const names = new Set([
    ...[...mod.functions, ...(mod.helperFunctions ?? [])].map((part) => part.dafnyName),
    ...mod.types.map((part) => part.name),
    ...mod.consts.map((part) => part.name),
  ])
  let name = "SpRefutation_" + fn.dafnyName
  while (names.has(name)) name += "_"
  const encoded = await referenceWitness(mod, fn, name, input.values)
  const initial = encoded?.functions.at(-1)
  if (!initial || initial.dafnyName !== name || initial.params.length || initial.requires.length) return
  const locals = initial.body.filter((s) => s.kind === "varDecl")
  if (locals.length !== fn.params.length || locals.some((s, i) => !s.init || s.name !== fn.params[i]?.name)) return
  const close = (expr: IrExpr) => locals.reduceRight<IrExpr>((body, p) => ({ kind: "let", name: p.name, value: p.init!, ...(p.type ? { bindingType: p.type } : {}), body }), expr)
  const { ensuresText: _text, sourcePostconditions: _positions, requiresText: _requirements, ...method } = fn
  const target: IrFunction = {
    ...method,
    name,
    dafnyName: name,
    params: [],
    requires: [],
    body: [...initial.body, ...fn.body],
    ensures: fn.ensures.map((expr, i) => close(i === index ? { kind: "unop", op: "!", expr } : expr)),
  }
  const [proof] = await verifyNativeBatches({ ...mod, functions: [...mod.functions, target] }, [target], opts)
  if (opts.signal?.aborted || proof?.status !== "verified" || !proof.receipt?.queryDigest || !proof.receipt.assertionCount) return
  if (proof.verifiedCount !== 1 || proof.failedCount || proof.findings.length || proof.counterexamples.length || proof.members.some((m) => m.outcome !== "Correct")) return
  if (!proof.verifiedRootIds.includes(rootId(target)) || !proof.members.some((m) => m.name === mod.name + "." + name && m.kind === "correctness" && m.outcome === "Correct")) return
  const { receipt: _receipt, ...evidence } = proof
  return {
    ...evidence,
    status: "sat",
    verifiedCount: 0,
    verifiedRootIds: [],
    verifiedFunctions: [],
    failedCount: 1,
    findings: [
      {
        ruleId: "ts/contract-violation",
        severity: "error",
        level: "smt-proved",
        functionName: fn.name,
        filePath: fn.filePath,
        line: witness.line ?? fn.line,
        column: 1,
        message: witness.message,
        ...(witness.bindings ? { counterexample: witness.bindings } : {}),
      },
    ],
    counterexample: witness.message,
    counterexamples: [witness],
    reason: witness.message,
  }
}

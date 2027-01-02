import { rootId, type NativeBatch } from "./native-batch"
import { transferredCalls, visitStatements } from "./reference-call-ir"
import type { IrFunction, IrModule, TsDafnyVerifyOptions } from "./types"

type Check = (mod: IrModule, roots: readonly IrFunction[], opts: TsDafnyVerifyOptions) => Promise<readonly NativeBatch[]>

// The source call graph has two kinds of edges. Actual calls must keep
// their declarations in the Dafny program. Expanded calls already contain
// the implementation, its preconditions, writes and returns. The extra
// edge to the original declaration checks that callee's own contract.
export const proofStages = (roots: readonly IrFunction[]): IrFunction[][] => {
  const leaf: IrFunction[] = []
  const callers: IrFunction[][] = []
  const byName = new Map(roots.map((fn) => [fn.dafnyName, fn]))
  const visited = new Set<IrFunction>()
  const visit = (fn: IrFunction) => {
    if (visited.has(fn)) return
    visited.add(fn)
    let iterative = false
    visitStatements(fn.body, (stmt) => {
      if (stmt.kind === "while") iterative = true
    })
    const calls = transferredCalls(fn)
    const direct = calls.size === 1 ? byName.get([...calls][0]!) : undefined
    if (!iterative && !fn.expandedCalls?.length && !direct) {
      leaf.push(fn)
      return
    }
    for (const dependency of fn.expandedCalls ?? []) {
      const child = byName.get(dependency)
      if (child) visit(child)
    }
    if (direct && direct !== fn && direct.recursiveMap) {
      // The consumer must retain this exact declaration in its proof. When
      // both are ready, emit their closure once, with separate checked roots.
      visit(direct)
      const prior = callers.at(-1)
      if (prior?.[0] === direct && fn.isMethod && direct.isMethod) {
        prior.push(fn)
        return
      }
    }
    // Each expanded frame contains a separate copy of the transitive body.
    // Do not give an unrelated caller the remainder of another one's budget.
    callers.push([fn])
  }
  for (const fn of roots) visit(fn)
  return leaf.length ? [leaf, ...callers] : callers
}

// Receipts are combined by the enclosing verifier. Reuse only a completed
// check of this exact resolved member in this immutable numeric/heap model.
// The IR walker still follows any real calls, including those inside specs.
export const verifyScheduled = async (mod: IrModule, roots: readonly IrFunction[], opts: TsDafnyVerifyOptions, check: Check, modular = false) => {
  const results: NativeBatch[] = []
  const certified = new Set<string>()
  // A callee can be a root in another numeric or sparse-array model.
  // Its declaration here supplies a proposed contract only. Until this
  // model checks it, keep the declaration in the actual proof closure.
  const frames = new Map(mod.functions.map((fn) => [fn.dafnyName, fn]))
  for (const stage of proofStages(roots)) {
    if (opts.signal?.aborted) break
    const active = new Set(stage)
    const current: IrFunction[] = []
    const functions = mod.functions.map((fn) => {
      const body = fn.expandedCalls?.some((name) => certified.has(name)) ? { ...fn, expandedCalls: fn.expandedCalls.filter((name) => !certified.has(name)) } : fn
      if (active.has(fn)) current.push(body)
      return body
    })
    // A single forwarding call benefits from its caller's exact arguments.
    // Summaries are useful when subsequent frames depend on earlier ones.
    // Identity-sensitive loops need the precise incoming metadata. Value
    // loops can instead establish their claims for arbitrary shadow IDs.
    let throughLoop = false
    const direct: string[] = []
    if (modular && (stage.length === 1 || stage[0]?.recursiveMap))
      for (const fn of stage)
        visitStatements(fn.body, (stmt) => {
          if (stmt.kind === "while" && !fn.valueLoopFrames) throughLoop = true
          if (stmt.kind === "block" && stmt.frame) direct.push(stmt.frame.callee)
        })
    const summarize = !throughLoop && direct.length > 1 && direct.some((name) => frames.get(name)?.expandedCalls?.some((key) => frames.get(key)?.expandedCalls?.length))
    const batches = await check({ ...mod, functions, ...(summarize ? { proofFrames: frames } : {}) }, current, opts)
    results.push(...batches)
    for (const batch of batches) {
      if (batch.status !== "verified" || !batch.receipt || batch.failedCount || batch.findings.length || batch.counterexamples.length) continue
      for (const fn of stage) if (batch.verifiedRootIds.includes(rootId(fn))) certified.add(fn.dafnyName)
    }
  }
  return results
}

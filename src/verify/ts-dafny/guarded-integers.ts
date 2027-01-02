import { rootId, verifyNativeBatches, type NativeBatch } from "./native-batch"
import { checkSignedRefutation } from "./checked-refutation"
import { replaySourceFailure } from "./contract-findings"
import { createOrderCompiler } from "./order-module"
import { verifyScheduled } from "./proof-schedule"
import { functionExpressions, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import type { IrFunction, IrModule, TsDafnyVerifyOptions } from "./types"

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
  const batches: NativeBatch[] = []
  let compiler: ReturnType<typeof createOrderCompiler> | undefined
  for (const root of roots) {
    if (opts.signal?.aborted || !worthTrying(root)) continue
    compiler ??= createOrderCompiler(mod, false, true)
    const lowered = await compiler.lower(root)
    if (!lowered) continue
    const [proof] = await verifyNativeBatches(compiler.compiledModule(), [lowered], opts)
    // A failed precondition here is a limitation of this encoding, not a
    // source error. Preserve the full IEEE path for every unproved root.
    if (proof?.status !== "verified" || !proof.receipt || proof.verifiedCount !== 1 || !proof.verifiedRootIds.includes(rootId(root))) continue
    if (proof.failedCount || proof.findings.length || proof.counterexamples.length) continue
    accepted.add(root.dafnyName)
    batches.push(proof)
  }
  return { accepted, batches }
}

const signedCandidate = (fn: IrFunction): boolean => {
  let sameValue = false
  let safe = false
  let indexed = false
  let inductive = false
  let transfer = false
  visitStatements(fn.body, (s) => {
    if (s.kind === "while" && s.invariants.length) inductive = true
    if (s.kind === "varDecl" && s.effects?.length) transfer = true
  })
  // An invariant is a proof obligation even on a helper with no ensures.
  // Apply the exact same checked conversions on entry and on every edge.
  if (!inductive && !fn.ensuresText?.length) return false
  // The checked cursor belongs to the recursive method. A caller can use
  // the same signed-order proof without repeating its body or guards.
  if (transfer) return true
  for (const part of functionExpressions(fn)) {
    visitDistinctExpressions(part, (e) => {
      if (e.kind === "call" && e.name === "JsSameValue") sameValue = true
      if (e.kind === "call" && e.name === "IsSafeInt") safe = true
      if (e.kind === "index" || e.kind === "indexUpdate") indexed = true
    })
    if (sameValue || (safe && (indexed || inductive))) return true
  }
  return false
}

// Keep the original FP closure available. A rank conversion is a partial
// operation. Even a single unproved conversion in a dependency invalidates
// that alternative, and a signed-rank countermodel may use a non-IEEE code.
export const verifyFloatBatches = async (source: IrModule, floats: IrModule, roots: readonly IrFunction[], opts: TsDafnyVerifyOptions): Promise<readonly NativeBatch[]> => {
  if (!roots.length || opts.signal?.aborted) return verifyNativeBatches(floats, roots, opts)
  const active = new Set(roots.map(rootId))
  const compiler = createOrderCompiler(source, false, false, true)
  const candidates: IrFunction[] = []
  for (const fn of source.functions) {
    if (!active.has(rootId(fn)) || !signedCandidate(fn)) continue
    const compiled = await compiler.lower(fn)
    if (compiled) candidates.push(compiled)
  }
  const covered = new Set<string>()
  const ranked = await verifyScheduled(compiler.compiledModule(), candidates, opts, async (mod, stage, options) => certifiedSubset(mod, stage, options, covered), true)
  for (const batch of ranked) for (const id of batch.verifiedRootIds) covered.add(id)
  // A direct method can fail one of its own recursive edges. Before the
  // full floating-point fallback, look for an actual source execution in
  // each unproved caller. A witness refutes only that caller's execution.
  const refutations: NativeBatch[] = []
  for (const fn of candidates) {
    if (opts.signal?.aborted || covered.has(rootId(fn))) continue
    let callsMethod = false
    visitStatements(fn.body, (s) => {
      if (s.kind === "varDecl" && s.effects?.length) callsMethod = true
    })
    if (!callsMethod) continue
    const start = Date.now()
    const failure = await replaySourceFailure(source, fn)
    if (!failure || opts.signal?.aborted) continue
    covered.add(rootId(fn))
    refutations.push({
      filePath: fn.filePath,
      status: "sat",
      verifiedCount: 0,
      verifiedFunctions: [],
      verifiedRootIds: [],
      failedCount: 1,
      members: [],
      findings: [failure],
      trustBoundary: [],
      dfySource: "",
      durationMs: Date.now() - start,
      counterexamples: [
        {
          functionName: fn.name,
          line: fn.line,
          filePath: fn.filePath,
          replayed: true,
          confirmedObligation: true,
          message: failure.message,
          ...(failure.counterexample ? { bindings: failure.counterexample } : {}),
        },
      ],
    })
  }
  return [
    ...ranked,
    ...refutations,
    ...(await verifyScheduled(
      floats,
      roots.filter((fn) => !covered.has(rootId(fn))),
      opts,
      verifyNativeBatches
    )),
  ]
}

// A failed conversion in one root must not force unrelated roots onto
// the Float64 path. Recheck the smaller closure to obtain its own receipt.
// Partial member results only schedule work, never certify a root.
const certifiedSubset = async (mod: IrModule, candidates: readonly IrFunction[], opts: TsDafnyVerifyOptions, covered: Set<string>): Promise<readonly NativeBatch[]> => {
  if (candidates.length === 1) {
    const root = candidates[0]!
    const refuted = await checkSignedRefutation(mod, root, opts)
    if (refuted) {
      covered.add(rootId(root))
      return [refuted]
    }
  }
  const batches = await verifyNativeBatches(mod, candidates, opts)
  // An abstract countermodel alone proves nothing about the source. A
  // confirmed concrete execution of that very member refutes its contract
  // in either numeric encoding. Never reuse a failure in a dependency.
  const [only] = candidates
  const [batch] = batches
  if (only && candidates.length === 1 && batches.length === 1 && batch?.status === "sat" && !batch.verifiedCount && batch.failedCount === 1 && batch.findings.length === 1) {
    const [witness] = batch.counterexamples
    // Loop witnesses point to the invariant clause, which can be several
    // lines below the declaration. Identify the failed member by its fully
    // qualified name and require every error to belong to that very root.
    const errors = batch.members.filter((m) => m.outcome === "Errors")
    if (
      witness?.confirmedObligation &&
      witness.replayed &&
      witness.functionName === only.name &&
      witness.filePath === only.filePath &&
      errors.length &&
      errors.every((m) => m.name === mod.name + "." + only.dafnyName)
    ) {
      covered.add(rootId(only))
      return batches
    }
  }
  // A checked summary may omit a fact its caller needs. Preserve the
  // original inline encoding as the precise alternative in that case.
  if (mod.proofFrames && !opts.signal?.aborted && batches.some((b) => b.usedFrames && (b.status === "unknown" || b.status === "error"))) {
    const { proofFrames: _previous, ...inline } = mod
    return certifiedSubset(inline, candidates, opts, covered)
  }
  const checked = new Set(batches.flatMap((batch) => batch.verifiedRootIds))
  const subset = candidates.filter((fn) => checked.has(rootId(fn)))
  if (subset.length === candidates.length) {
    const complete = batches.every((batch) => batch.status === "verified" && batch.receipt && !batch.failedCount && !batch.findings.length && !batch.counterexamples.length)
    return complete && checked.size === candidates.length ? batches : []
  }
  return !opts.signal?.aborted && subset.length ? certifiedSubset(mod, subset, opts, covered) : []
}

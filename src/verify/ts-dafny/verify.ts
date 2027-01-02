import { describeCompletions } from "./exceptional-completions"
import { CompilerLostError, syntaxErrorsOf } from "../../lang/ts"
import { filterAsync } from "../../lang/ts/async"
import { verifyFloatBatches, verifyGuardedIntegers } from "./guarded-integers"
import { proveArrayCoverage } from "./slot-domain"
import { observesMaterializedSlots } from "./slot-materialization"
import { createOrderCompiler } from "./order-module"
// Batched per-file Bayleaf verification with vacuity guards, VC caching, and human counterexamples.
import { computeDigest, mintEngineReceipt } from "../../receipt"
import { loadTypeScript, type TsModule, type TsSourceFile } from "./../ast-utils"
import { createVcCache } from "./../cache"
import { runPool } from "./../pool"
import { replaySourceFailure, sanitizeTrustNotes } from "./contract-findings"
import { resolveCrossModuleUnit } from "./cross-module"
import { emitTsModuleDafny } from "./emit"
import { probeFloat64Contracts } from "./fp-probe"
import { rootId, verifyNativeBatches } from "./native-batch"
import { lowerTsModule } from "./lower-stmt"
import type { ContractFinding, TsDafnyVerifyOptions, TsDafnyVerifyResult } from "./types"
import { collectTransitiveTrustNotes, scrubDafnyTempPaths } from "./verify-helpers"

const makeEmptyResult = (
  filePath: string,
  status: TsDafnyVerifyResult["status"],
  startedAt: number,
  reason: string,
  extra: Partial<TsDafnyVerifyResult> = {}
): TsDafnyVerifyResult => ({
  filePath,
  status,
  verifiedCount: 0,
  failedCount: 0,
  members: [],
  findings: [],
  trustBoundary: [],
  counterexamples: [],
  dfySource: "",
  durationMs: Date.now() - startedAt,
  reason,
  ...extra,
})

const syntaxFindings = (ts: TsModule, source: TsSourceFile): readonly ContractFinding[] => {
  const diagnostics = syntaxErrorsOf(source)
  return diagnostics.map((diagnostic) => {
    const { line, character } = source.getLineAndCharacterOfPosition(diagnostic.pos)
    return {
      ruleId: "ts/contract-error",
      severity: "error",
      filePath: source.fileName,
      line: line + 1,
      column: character + 1,
      message: `TypeScript syntax error. ${diagnostic.text}`,
    }
  })
}

/** Compile and verify a single TypeScript module's contracts against Bayleaf in one batched call. */
export const verifyTsModuleWithBayleaf = async (code: string, opts: TsDafnyVerifyOptions = {}): Promise<TsDafnyVerifyResult> => {
  const startedAt = Date.now()
  try {
    return await verifyModule(code, opts, startedAt)
  } catch (error) {
    if (!(error instanceof CompilerLostError)) throw error
    return makeEmptyResult(opts.filePath ?? "module.ts", "unavailable", startedAt, error.message)
  }
}

const verifyModule = async (code: string, opts: TsDafnyVerifyOptions, startedAt: number): Promise<TsDafnyVerifyResult> => {
  const filePath = opts.filePath ?? "module.ts"
  const ts = await loadTypeScript(opts.ts)
  if (ts === undefined) return makeEmptyResult(filePath, "unavailable", startedAt, "typescript peer dependency is unavailable")

  const unit = await resolveCrossModuleUnit({
    ts,
    entryPath: filePath,
    entryCode: code,
    demandDriven: true,
    ...(opts.files !== undefined ? { files: opts.files } : {}),
    ...(opts.readFile !== undefined ? { readFile: opts.readFile } : {}),
    ...(opts.astCache !== undefined ? { astCache: opts.astCache } : {}),
    ...(opts.resolveImports === false ? { maxDepth: 0 } : {}),
  })
  const syntaxErrors = [unit.entry, ...unit.dependencies].flatMap((source) => syntaxFindings(ts, source))
  if (syntaxErrors.length > 0) return makeEmptyResult(filePath, "error", startedAt, syntaxErrors[0]!.message, { findings: syntaxErrors })
  const mod = await lowerTsModule(ts, unit.entry, unit.dependencies, unit.bindings)

  const assumeErrors = mod.findings.filter((f) => f.ruleId === "ts/contract-assume-forbidden")
  if (assumeErrors.length > 0) {
    return makeEmptyResult(filePath, "error", startedAt, assumeErrors[0]!.message, {
      failedCount: assumeErrors.length,
      findings: mod.findings,
      trustBoundary: sanitizeTrustNotes(mod.trustNotes),
    })
  }

  const contractFns = mod.functions.filter((f) => f.hasContracts)
  if (contractFns.length === 0) {
    const unsupported = mod.findings.find((f) => f.ruleId === "ts/contract-error" && f.severity === "inconclusive" && f.functionName)
    return makeEmptyResult(filePath, unsupported ? "unknown" : "skipped", startedAt, unsupported?.message ?? "no contract-bearing functions found", {
      findings: mod.findings,
      trustBoundary: sanitizeTrustNotes(mod.trustNotes),
      dfySource: (await emitTsModuleDafny(mod, { treeShake: true })).dfySource,
    })
  }

  const order = createOrderCompiler(mod)
  const ieee = createOrderCompiler(mod, true)
  const ieeeFns: typeof contractFns = []
  const plan: { fn: (typeof contractFns)[number]; notes: ReturnType<typeof collectTransitiveTrustNotes> }[] = []
  const coverageProofs = []
  for (const fn of contractFns) {
    const notes = collectTransitiveTrustNotes(mod, [fn])
    const coverage =
      notes.some((note) => note.check === "array-presence") && notes.every((note) => ["float-semantics", "mixed-numeric", "utf16-index"].includes(note.kind))
        ? await proveArrayCoverage(mod, fn, notes, opts)
        : undefined
    if (coverage?.receipt) coverageProofs.push(coverage.receipt)
    plan.push({ fn, notes: coverage ? notes.filter((note) => note.check !== "array-presence") : notes })
  }
  // Re-lower the actual declarations, callbacks, reference shadows and
  // heap edits with an explicit undefined constructor at every index.
  // No speculative density requirement enters this proof.
  const sparse = plan.some(({ notes }) => notes.some((n) => n.check === "array-presence"))
    ? await lowerTsModule(ts, unit.entry, unit.dependencies, unit.bindings, true, observesMaterializedSlots(mod))
    : undefined
  const sparseOrder = sparse && createOrderCompiler(sparse)
  const sparseIeee = sparse && createOrderCompiler(sparse, true)
  const sparseFloats: typeof contractFns = []
  const sparseNative: typeof contractFns = []
  const sparseOrdered: typeof contractFns = []
  const deferredProbes: typeof contractFns = []
  const slotProbed = new Set<string>()
  const probeOptions = {
    seed: opts.seeds?.[0] ?? 0,
    module: mod,
    ...(opts.isolateAssertions === true ? { isolateAssertions: true } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
  }
  const slotAttempts: Array<Awaited<ReturnType<typeof probeFloat64Contracts>>[number]> = []
  const slotMisses = new Map<string, (typeof slotAttempts)[number]>()
  const nativeFns: typeof contractFns = []
  const orderedFns: typeof contractFns = []
  const signedTextFns: typeof contractFns = []
  let signedText: ReturnType<typeof createOrderCompiler> | undefined
  const loweredOrders = new Set<string>()
  const uncoveredNumbers = new Set<string>()
  const sourceFailures: ContractFinding[] = []
  const identityFailures = new Map<string, ContractFinding>()
  for (const { fn, notes } of plan) {
    if (notes.some((n) => n.check === "call-completion")) continue
    const returnsArray = fn.returnType.kind === "seq"
    const iterative = fn.body.some((stmt) => stmt.kind === "while")
    // A closed array expression has one source invocation. Its return
    // value can refute a clause before encoding a recursive array fold.
    // A successful invocation still needs the full proof below.
    if (returnsArray && !iterative && fn.params.length === 0 && !opts.signal?.aborted && notes.every((n) => n.kind === "float-semantics")) {
      const failure = await replaySourceFailure(mod, fn, true)
      if (failure) {
        sourceFailures.push(failure)
        loweredOrders.add(fn.dafnyName)
        slotProbed.add(fn.dafnyName)
        continue
      }
    }
    if (sparse && sparseOrder && notes.some((n) => n.check === "array-presence") && notes.every((n) => n.kind === "float-semantics" || n.kind === "utf16-index")) {
      // An inductive order/heap proof quantifies every index, including
      // missing slots. Prefer it over bit-blasting a Float64 loop index
      // only when every pending obligation has a typed translation.
      const queueHeap = async () => {
        const candidate = sparse.functions.find((f) => f.dafnyName === fn.dafnyName && f.hasContracts)
        const pending = candidate ? collectTransitiveTrustNotes(sparse, [candidate]) : []
        if (candidate && !sparse.findings.length && pending.every((n) => n.kind === "utf16-index" || (n.kind === "float-semantics" && !n.check))) {
          const expanded = await sparseOrder.lower(candidate)
          const floating = !expanded && (pending.length || sparseOrder.needsNumberModel(candidate)) ? await sparseIeee?.lower(candidate) : undefined
          if (expanded || floating || (!pending.length && !sparseOrder.needsNumberModel(candidate))) {
            loweredOrders.add(fn.dafnyName)
            if (expanded) sparseOrdered.push(expanded)
            else if (floating) sparseFloats.push(floating)
            else sparseNative.push(candidate)
            slotProbed.add(fn.dafnyName)
            return true
          }
        }
        return false
      }
      if (returnsArray || iterative) {
        // A scalar probe cannot certify the returned heap. Check reads
        // and direct results first. Keep loop postconditions with their
        // invariants in the inductive proof.
        const failure = !opts.signal?.aborted && (await replaySourceFailure(mod, fn, returnsArray && !iterative))
        if (failure) {
          // An identity comparison observes both the contents and the
          // returned allocation. Check the aliasing VC and keep the replay
          // as a fallback when Bayleaf cannot reconstruct a witness.
          if (returnsArray && fn.resultIdentity && (await queueHeap())) {
            identityFailures.set(rootId(fn), failure)
            continue
          }
          sourceFailures.push(failure)
          loweredOrders.add(fn.dafnyName)
          slotProbed.add(fn.dafnyName)
          continue
        }
        if (await queueHeap()) continue
      }
      const heapResult = fn.resultIdentity !== undefined || !!fn.postStateOutputs?.length || returnsArray
      // Expanding a chain of heap-mutating calls in the scalar probe
      // duplicates the sparse proof and cannot certify the post-state.
      // Keep the precise FP witness path first on any concrete violation.
      let observed: ContractFinding | undefined
      if (fn.returnType.kind === "named" && fn.postStateOutputs?.length && fn.expandedCalls?.length && !opts.signal?.aborted) {
        observed = await replaySourceFailure(mod, fn, true)
        if (!observed && (await queueHeap())) {
          deferredProbes.push(fn)
          continue
        }
      }
      const [probe] = await probeFloat64Contracts([fn], probeOptions)
      if (observed && probe?.verdict !== "refuted") {
        sourceFailures.push(observed)
        loweredOrders.add(fn.dafnyName)
        slotProbed.add(fn.dafnyName)
        continue
      }
      // A scalar proof cannot establish a heap result. A replayed SMT
      // counterexample already refutes the concrete postcondition, though.
      const refuted = probe?.verdict === "refuted" && probe.finding?.level === "smt-proved"
      if (probe && probe.verdict !== "inconclusive" && (!heapResult || probe.failureKind === "definedness" || refuted)) {
        slotAttempts.push(probe)
        slotProbed.add(fn.dafnyName)
        continue
      }
      if (probe) slotMisses.set(fn.dafnyName, probe)
      if (await queueHeap()) continue
    }
    const needsTypedDomain = (n: (typeof notes)[number]) => n.kind === "utf16-index" || n.kind === "mixed-numeric"
    const indexOnly =
      !notes.some((note) => note.check === "array-presence") &&
      (notes.some(needsTypedDomain) || (order.needsNumberText(fn) && !notes.some((n) => n.check))) &&
      notes.every((n) => needsTypedDomain(n) || n.kind === "float-semantics")
    if (notes.length && !indexOnly) continue
    const ordered = await order.lower(fn)
    if (ordered) {
      orderedFns.push(ordered)
      loweredOrders.add(fn.dafnyName)
    } else if (indexOnly) {
      // String(-0) and String(+0) coincide, but surrounding Object.is
      // calls can still inspect the zero sign on either operand.
      if (order.needsNumberText(fn)) {
        signedText ??= createOrderCompiler(mod, false, false, true)
        const signed = await signedText.lower(fn)
        if (signed) {
          signedTextFns.push(signed)
          loweredOrders.add(fn.dafnyName)
          continue
        }
      }
      const failure = notes.some((n) => n.kind === "utf16-index") ? await replaySourceFailure(mod, fn) : undefined
      if (failure) {
        sourceFailures.push(failure)
        loweredOrders.add(fn.dafnyName)
        continue
      }
      const compiled = await ieee.lower(fn)
      if (compiled) {
        ieeeFns.push(compiled)
        loweredOrders.add(fn.dafnyName)
      } else if (notes.every((n) => n.kind === "utf16-index" || n.kind === "float-semantics") && !fn.postStateOutputs?.length && !fn.resultIdentity) {
        // A fractional index can participate in both arithmetic and string
        // operations. Keep its binary64 value through the loop and convert
        // only at the JavaScript method call that consumes it.
        uncoveredNumbers.add(fn.dafnyName)
      }
    } else if (!notes.length) {
      if (order.needsNumberModel(fn)) uncoveredNumbers.add(fn.dafnyName)
      else nativeFns.push(fn)
    }
  }
  for (const [name, probe] of slotMisses)
    if (!slotProbed.has(name)) {
      slotAttempts.push(probe)
      slotProbed.add(name)
    }
  const candidates = plan
    .filter(({ fn }) => !slotProbed.has(fn.dafnyName))
    .filter(
      ({ fn, notes }) => !loweredOrders.has(fn.dafnyName) && (uncoveredNumbers.has(fn.dafnyName) || (notes.length > 0 && notes.every((note) => note.kind === "float-semantics")))
    )
  const guarded = await verifyGuardedIntegers(
    mod,
    candidates.filter(({ notes }) => notes.every((n) => n.kind === "float-semantics" && !n.check)).map(({ fn }) => fn),
    opts
  )
  for (const name of guarded.accepted) loweredOrders.add(name)
  const floatFns = candidates.filter(({ fn }) => !guarded.accepted.has(fn.dafnyName)).map(({ fn }) => fn)
  const attempts = [...slotAttempts, ...(await probeFloat64Contracts(floatFns, probeOptions))]
  const fp = await filterAsync(attempts, async (attempt) => {
    if (attempt.verdict !== "inconclusive" || opts.signal?.aborted) return true
    const fn = floatFns.find((candidate) => rootId(candidate) === rootId(attempt))
    if (!fn || plan.some((entry) => entry.fn === fn && entry.notes.some((note) => note.check === "array-presence" || note.check === "call-completion"))) return true
    const ordered = await order.lower(fn)
    if (ordered) orderedFns.push(ordered)
    else {
      const compiled = await ieee.lower(fn)
      if (!compiled) return true
      ieeeFns.push(compiled)
    }
    loweredOrders.add(fn.dafnyName)
    return false
  })
  for (const { fn, notes } of plan) {
    if (!notes.some((n) => n.kind === "utf16-index")) continue
    if (fp.some((attempt) => rootId(attempt) === rootId(fn) && attempt.verdict !== "inconclusive")) loweredOrders.add(fn.dafnyName)
  }
  const fpProved = fp.filter((outcome) => outcome.verdict === "proved")
  const fpFindings = sourceFailures.concat(fp.flatMap((outcome) => (outcome.finding === undefined ? [] : [outcome.finding])))
  const uncovered = plan.filter(({ fn, notes }) => !loweredOrders.has(fn.dafnyName) && notes.some((note) => note.kind !== "float-semantics"))
  const trustFindings = uncovered.map(({ fn, notes }): ContractFinding => ({
    ruleId: "ts/contract-error",
    severity: "inconclusive",
    message: scrubDafnyTempPaths(`Cannot soundly verify "${fn.name}": ${notes.find((note) => note.kind !== "float-semantics")!.reason}`),
    filePath,
    line: fn.line,
    column: 1,
    functionName: fn.name,
  }))
  for (const fn of floatFns) {
    if (!attempts.some((f) => rootId(f) === rootId(fn))) {
      fpFindings.push({
        ruleId: "ts/contract-error",
        severity: "inconclusive",
        filePath,
        line: fn.line,
        column: 1,
        functionName: fn.name,
        message: "Cannot certify the floating-point body without a supported postcondition.",
      })
    }
  }
  const orderedMod = order.compiledModule()
  const batches = [
    ...guarded.batches,
    ...(await verifyNativeBatches(mod, nativeFns, opts)),
    ...(await verifyNativeBatches(orderedMod, orderedFns, opts)),
    ...(signedText ? await verifyNativeBatches(signedText.compiledModule(), signedTextFns, opts) : []),
    ...(await verifyFloatBatches(mod, ieee.compiledModule(), ieeeFns, opts)),
  ]
  if (sparse && sparseOrder) {
    batches.push(...(await verifyNativeBatches(sparse, sparseNative, opts)), ...(await verifyNativeBatches(sparseOrder.compiledModule(), sparseOrdered, opts)))
  }
  if (sparse && sparseIeee && sparseFloats.length) batches.push(...(await verifyFloatBatches(sparse, sparseIeee.compiledModule(), sparseFloats, opts)))
  // Only a complete proof of this source member discharges the alternate
  // search for a concrete counterexample. Do not reuse sibling results.
  const discharged = new Set(
    batches.filter((b) => b.status === "verified" && b.receipt && !b.findings.length && !b.failedCount && !b.counterexamples.length).flatMap((b) => b.verifiedRootIds)
  )
  for (const fn of deferredProbes) {
    if (opts.signal?.aborted) break
    if (discharged.has(rootId(fn))) continue
    const [probe] = await probeFloat64Contracts([fn], probeOptions)
    if (probe) slotMisses.set(fn.dafnyName, probe)
  }
  // A concrete refutation always wins, even if a separate abstraction
  // proves the contract. Keep the native explanation if it found it too.
  for (const failure of identityFailures.values()) {
    if (
      !batches.some((batch) =>
        batch.counterexamples.some((ce) => ce.replayed && ce.filePath === failure.filePath && ce.functionName === failure.functionName && ce.line === failure.line)
      )
    )
      fpFindings.push(failure)
  }
  for (const [name, probe] of slotMisses) {
    if (!slotProbed.has(name) || probe.verdict !== "refuted" || !probe.finding) continue
    if (
      fpFindings.includes(probe.finding) ||
      batches.some((batch) =>
        batch.counterexamples.some((ce) => ce.filePath === probe.filePath && ce.functionName === probe.functionName && ce.line === probe.finding?.line && ce.replayed)
      )
    )
      continue
    fpFindings.push(probe.finding)
  }
  const priorFindings = [...mod.findings, ...fpFindings, ...trustFindings]
  const fpCounterexamples = fpFindings
    .filter((finding) => finding.ruleId === "ts/contract-violation")
    .map((finding) => ({
      ...(finding.functionName !== undefined ? { functionName: finding.functionName } : {}),
      line: finding.line,
      replayed: true as const,
      confirmedObligation: true as const,
      ...(finding.counterexample !== undefined ? { bindings: finding.counterexample } : {}),
      message: finding.message,
    }))
  const findings = [...priorFindings, ...batches.flatMap((b) => b.findings)]
  const roots = new Map(contractFns.map((fn) => [rootId(fn), fn]))
  const verified = new Set([...fpProved.map(rootId), ...batches.flatMap((b) => b.verifiedRootIds)])
  for (const id of identityFailures.keys()) verified.delete(id)
  for (const attempt of [...fp, ...slotMisses.values()]) if (attempt.verdict === "refuted") verified.delete(rootId(attempt))
  const verifiedRoots = [...verified].flatMap((id) => roots.get(id) ?? [])
  const verifiedFunctions = verifiedRoots.map((fn) => fn.name)
  const exceptionalCompletions = describeCompletions(verifiedRoots)
  const verifiedCount = verifiedFunctions.length
  const counterexamples = [...fpCounterexamples, ...batches.flatMap((b) => b.counterexamples)]
  const firstCe = counterexamples[0]?.message
  const failedCount = fpCounterexamples.length + batches.reduce((n, b) => n + b.failedCount, 0)
  const unresolved = verifiedCount !== contractFns.length || findings.length > 0 || batches.some((b) => b.status !== "verified")
  // Cancellation can stop the numeric scheduler before it starts a native
  // batch. Keep any concrete failures, but report the interrupted query.
  const interrupted = batches.find((b) => b.status === "timeout" || b.status === "unavailable")?.status ?? (opts.signal?.aborted ? "timeout" : "unknown")
  const hasUnreadError = findings.some((f) => f.ruleId === "ts/contract-unread-annotation" && f.severity === "error")
  const status: TsDafnyVerifyResult["status"] = failedCount > 0 ? "sat" : hasUnreadError ? "error" : !unresolved ? "verified" : interrupted
  const fallbackReason = [...attempts, ...slotMisses.values()].find((a) => a.verdict === "inconclusive" && !verified.has(rootId(a)))?.reason
  const explanation = findings[0]?.message ?? batches.find((b) => b.status !== "verified")?.reason
  const reason =
    firstCe ??
    (status !== "verified" && fallbackReason && explanation && !explanation.includes(fallbackReason)
      ? `${explanation} Alternative solver: ${fallbackReason}`
      : (explanation ?? (status !== "verified" ? fallbackReason : undefined)))
  const primary = batches[0]
  const receipts = batches.flatMap((b) => (b.receipt ? [b.receipt] : []))
  const proofs = [...receipts, ...fpProved, ...coverageProofs]
  // Mint a composite only when each submitted query has returned proof
  // evidence. The digest commits to both backends, including cached queries.
  const receipt =
    status !== "verified" || receipts.length !== batches.length || proofs.some((p) => !p.queryDigest || !p.assertionCount)
      ? undefined
      : proofs.length === 1 && receipts.length === 1
        ? receipts[0]
        : mintEngineReceipt({
            ruleId: batches.length === 0 ? "ts-dafny/fp-probe" : "ts-dafny/contract",
            engine: fpProved.length > 0 ? "smt" : "bayleaf",
            status: "verified",
            queryDigest: computeDigest(JSON.stringify(proofs.map((p) => p.queryDigest))),
            assertionCount: proofs.reduce((count, p) => count + (p.assertionCount ?? 0), 0),
          })
  const trustBoundary = sanitizeTrustNotes(
    mod.trustNotes.filter(
      (note) =>
        !(
          (note.kind === "float-semantics" || note.kind === "utf16-index" || note.kind === "mixed-numeric") &&
          verifiedRoots.some((fn) => fn.filePath === note.filePath && fn.name === note.name && (!note.dafnyName || fn.dafnyName === note.dafnyName))
        )
    )
  )
  return {
    filePath,
    status,
    verifiedCount,
    verifiedFunctions,
    ...(exceptionalCompletions.length ? { exceptionalCompletions } : {}),
    failedCount,
    findings,
    trustBoundary,
    counterexamples,
    members: batches.flatMap((b) => b.members),
    dfySource: batches
      .map((b) => b.dfySource)
      .filter(Boolean)
      .join("\n"),
    durationMs: Date.now() - startedAt,
    ...(primary?.backendUsed !== undefined ? { backendUsed: primary.backendUsed } : {}),
    ...(primary?.cached !== undefined ? { cached: batches.every((b) => b.cached === true) } : {}),
    ...(firstCe !== undefined ? { counterexample: firstCe } : {}),
    ...(reason !== undefined ? { reason } : {}),
    ...(receipt !== undefined ? { receipt } : {}),
  }
}

/** Verify multiple TypeScript files with bounded concurrency, sharing AST and VC caches. */
export const verifyTsFilesWithBayleaf = async (
  files: readonly { readonly filePath: string; readonly code: string }[],
  opts: Omit<TsDafnyVerifyOptions, "filePath"> = {}
): Promise<readonly TsDafnyVerifyResult[]> => {
  const fileMap = new Map(files.map((f) => [f.filePath, f.code]))
  const cache = opts.cache ?? createVcCache()
  return runPool(
    files,
    async (f, _idx, signal) =>
      verifyTsModuleWithBayleaf(f.code, {
        ...opts,
        filePath: f.filePath,
        cache,
        files: opts.files ?? fileMap,
        ...(signal !== undefined ? { signal } : {}),
      }),
    { ...(opts.signal !== undefined ? { signal: opts.signal } : {}) }
  )
}

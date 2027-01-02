// Verify only the reachable dependency closure of the requested contract roots.
import { proveDafnyWithBayleaf } from "../bayleaf"
import { createVcCache } from "../cache"
import { checkDafnyVacuity } from "../vacuity"
import { translateCounterexamples, hasSourceWitness } from "./contract-findings"
import { emitTsModuleDafny, UNLOWERED_DFY_RE } from "./emit"
import { hasPreconditionWitness } from "./precondition-witness"
import { proveEmitted } from "./frame-proof"
import { referenceWitness } from "./reference-witness"
import { treeShakeIrModule } from "./tree-shake"
import type { ContractFinding, IrFunction, IrModule, TsDafnyVerifyOptions, TsDafnyVerifyResult } from "./types"
import { scrubDafnyTempPaths } from "./verify-helpers"

// Display names can repeat across imported declarations. Keep the source
// and resolved member identity until all proof alternatives are combined.
export const rootId = (fn: Pick<IrFunction, "filePath" | "line" | "dafnyName">): string => JSON.stringify([fn.filePath, fn.line, fn.dafnyName])
export type NativeBatch = TsDafnyVerifyResult & { readonly verifiedRootIds: readonly string[]; readonly usedFrames?: true }

const chooseRoots = (mod: IrModule, roots: readonly IrFunction[]): IrModule => {
  const active = new Set(roots)
  return treeShakeIrModule({ ...mod, functions: mod.functions.map((fn) => ({ ...fn, hasContracts: active.has(fn) })) })
}

// Generate probes from exactly the same typed parameters and requirements.
// The body's postconditions cannot be used to establish its own feasibility.
const probeModule = (mod: IrModule, probes: ReadonlyMap<string, IrFunction>): IrModule => {
  const originals = mod.functions.map((fn) => ({ ...fn, hasContracts: false }))
  const methods = Array.from(probes, ([name, fn]): IrFunction => ({
    name,
    dafnyName: name,
    params: fn.params,
    typeParams: fn.typeParams,
    returnType: { kind: "prim", name: "unit" },
    requires: fn.requires,
    ensures: [{ kind: "bool", value: false }],
    decreases: [],
    body: [],
    isMethod: true,
    isExtern: false,
    isRecursive: false,
    isPure: true,
    line: fn.line,
    filePath: fn.filePath,
    usesPrelude: fn.usesPrelude,
    hasContracts: true,
    trustNotes: [],
    bigintArithmetic: fn.bigintArithmetic === true,
  }))
  return { ...mod, functions: [...originals, ...methods] }
}

const proveReferenceWitness = async (mod: IrModule, fn: IrFunction, opts: TsDafnyVerifyOptions): Promise<boolean> => {
  if (!fn.hasReferenceModel || opts.signal?.aborted) return false
  const existing = new Set([
    ...[...mod.functions, ...(mod.helperFunctions ?? [])].map((part) => part.dafnyName),
    ...mod.types.map((part) => part.name),
    ...mod.consts.map((part) => part.name),
  ])
  let name = "spWitness_" + fn.dafnyName
  while (existing.has(name)) name += "_"
  const witness = await referenceWitness(mod, fn, name)
  if (!witness) return false
  const { dfySource } = await emitTsModuleDafny(witness, { treeShake: true })
  if (UNLOWERED_DFY_RE.test(dfySource)) return false
  const outcome = await proveDafnyWithBayleaf(dfySource, {
    fileName: `${mod.name}_witness.dfy`,
    timeoutMs: Math.min(opts.timeoutMs ?? 6_000, 6_000),
    ruleId: "ts-dafny/reference-feasibility",
    allowWarnings: true,
    utf16: /["]|\bstring\b/.test(dfySource),
    backend: opts.backend ?? "auto",
    ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
    ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
    cache: opts.cache ?? createVcCache(),
    ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
    skipVacuityCheck: true,
  })
  return outcome.status === "verified" && outcome.members.some((member) => member.name === `${mod.name}.${name}` && member.kind === "correctness" && member.outcome === "Correct")
}

const verifyBatch = async (mod: IrModule, nativeFns: readonly IrFunction[], opts: TsDafnyVerifyOptions): Promise<NativeBatch> => {
  const startedAt = Date.now()
  const filePath = mod.filePath
  const activeMod = chooseRoots(mod, nativeFns)
  const activeEmitted = await emitTsModuleDafny(activeMod, { treeShake: true, isolateAssertions: opts.isolateAssertions === true })
  const incompleteBatch = (finding: ContractFinding, dfySource = activeEmitted.dfySource, status: TsDafnyVerifyResult["status"] = "unknown"): NativeBatch => ({
    filePath,
    status,
    reason: finding.message,
    verifiedCount: 0,
    verifiedFunctions: [],
    verifiedRootIds: [],
    failedCount: 0,
    members: [],
    counterexamples: [],
    findings: [finding],
    dfySource,
    durationMs: Date.now() - startedAt,
    trustBoundary: [],
  })

  // Bail out cleanly instead of emitting broken temp Dafny with unlowered sentinel tokens.
  if (UNLOWERED_DFY_RE.test(activeEmitted.dfySource)) {
    const first = nativeFns[0]!
    const finding: ContractFinding = {
      ruleId: "ts/contract-error",
      severity: "inconclusive",
      message: `Cannot soundly verify "${first.name}": ${first.missingType ?? "module contains unlowered types or expressions."}`,
      filePath,
      line: first.line,
      column: 1,
      functionName: first.name,
    }
    return incompleteBatch(finding, "")
  }

  const numberOptions = { allowWarnings: true, ...(mod.orderedNumbers ? { arithmeticSolver: 6 as const } : {}) }
  const utf16 = /["]|\bstring\b/.test(activeEmitted.dfySource)
  // An exception permission needs a real witness inside the normal domain.
  // A witness for the precondition alone could permit only exceptional inputs.
  for (const fn of nativeFns)
    if (fn.exceptional) {
      if (!(await hasSourceWitness(activeMod, fn)))
        return incompleteBatch({
          ruleId: "ts/contract-error",
          severity: "inconclusive",
          message: "No concrete input established the normal completion domain of " + fn.name + ".",
          functionName: fn.name,
          filePath: fn.filePath,
          line: fn.line,
          column: 1,
        })
    }
  if (!opts.skipVacuityCheck) {
    const vac = checkDafnyVacuity(activeEmitted.dfySource)
    if (vac.vacuous) {
      const finding: ContractFinding = {
        ruleId: "ts/contract-error",
        severity: "error",
        message: `Vacuous contract rejected: ${vac.reasons.join("; ")}`,
        filePath,
        line: nativeFns[0]?.line ?? 1,
        column: 1,
      }
      return incompleteBatch(finding)
    }
    // Semantic precondition-satisfiability probe via Bayleaf: if `requires ==> false` proves, preconditions contradict.
    const fnsWithReq: IrFunction[] = []
    for (const fn of nativeFns) {
      if (fn.exceptional) continue
      if (!fn.requires.length) continue
      const inhabited = mod.orderedNumbers ? await hasSourceWitness(activeMod, fn) : hasPreconditionWitness(fn) || (await proveReferenceWitness(activeMod, fn, opts))
      if (!inhabited) fnsWithReq.push(fn)
    }
    if (fnsWithReq.length > 0) {
      const probeMap = new Map<string, IrFunction>()
      const existing = new Set([...activeMod.functions, ...(activeMod.helperFunctions ?? [])].map((f) => f.dafnyName))
      for (const fn of fnsWithReq) {
        let name = "spVac_" + fn.dafnyName
        while (existing.has(name) || probeMap.has(name)) name += "_"
        probeMap.set(name, fn)
      }
      const probeSource = (await emitTsModuleDafny(probeModule(activeMod, probeMap), { treeShake: true })).dfySource
      const probeRes = await proveDafnyWithBayleaf(probeSource, {
        fileName: `${activeMod.name}_vac.dfy`,
        ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
        ruleId: "ts-dafny/vacuity",
        utf16,
        seed: opts.seeds?.[0] ?? 0,
        ...numberOptions,
        backend: opts.backend ?? "auto",
        ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
        ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
        cache: opts.cache ?? createVcCache(),
        ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
        skipVacuityCheck: true,
        memberPrefixes: [...probeMap.keys()].map((name) => `${activeMod.name}.${name}`),
      })
      const vacHit = probeRes.members.find((m) => m.outcome === "Correct" && m.kind === "correctness" && probeMap.has(m.name.replace(/^[^.]+\./, "")))
      const info = vacHit !== undefined ? probeMap.get(vacHit.name.replace(/^[^.]+\./, "")) : undefined
      if (info !== undefined) {
        const finding: ContractFinding = {
          ruleId: "ts/contract-error",
          severity: "error",
          message: `Vacuous contract rejected: preconditions of "${info.name}" are semantically contradictory (unsatisfiable).`,
          filePath,
          line: info.line,
          column: 1,
          functionName: info.name,
        }
        return incompleteBatch(finding)
      }
      const uninterpreted = [...probeMap].find(([name]) => {
        if (mod.orderedNumbers) return true
        const outcomes = probeRes.members.filter((member) => member.name.replace(/^[^.]+\./, "") === name)
        return (
          !outcomes.some((member) => member.kind === "correctness" && member.outcome === "Errors") ||
          outcomes.some((member) => member.kind === "well-formedness" && member.outcome !== "Correct")
        )
      })
      if (uninterpreted !== undefined) {
        const [, subject] = uninterpreted
        const finding: ContractFinding = {
          ruleId: "ts/contract-error",
          severity: "inconclusive",
          filePath,
          line: subject.line,
          column: 1,
          functionName: subject.name,
          message: `Could not establish that the preconditions of "${subject.name}" are satisfiable.${opts.signal?.aborted ? " Verification was aborted." : probeRes.status === "timeout" ? " The solver timed out." : probeRes.reason !== undefined ? ` ${scrubDafnyTempPaths(probeRes.reason)}` : ""}`,
        }
        return incompleteBatch(finding, activeEmitted.dfySource, probeRes.status === "timeout" || probeRes.status === "unavailable" ? probeRes.status : "unknown")
      }
    }
  }

  const cache = opts.cache ?? createVcCache()
  const seeds = opts.seeds && opts.seeds.length > 0 ? opts.seeds : [0]
  let lastRes: Awaited<ReturnType<typeof proveDafnyWithBayleaf>> | undefined
  for (const seed of seeds) {
    lastRes = await proveEmitted(activeEmitted, {
      fileName: `${activeMod.name}.dfy`,
      ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
      seed,
      ruleId: "ts-dafny/contract",
      utf16,
      ...numberOptions,
      assertionDiagnostics: true,
      backend: opts.backend ?? "auto",
      ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      cache,
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
      skipVacuityCheck: opts.skipVacuityCheck === true,
    })
    if (lastRes.status !== "verified") break
  }

  let res = lastRes!
  if (res.status === "sat" && res.members.length === 0) {
    res = await proveEmitted(activeEmitted, {
      fileName: `${activeMod.name}.dfy`,
      ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
      seed: seeds[0] ?? 0,
      ruleId: "ts-dafny/contract",
      utf16,
      ...numberOptions,
      assertionDiagnostics: true,
      backend: opts.backend ?? "auto",
      ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
      skipVacuityCheck: opts.skipVacuityCheck === true,
    })
  }
  const counterexamples = res.members.some((m) => m.outcome === "Errors") ? await translateCounterexamples(res.members, activeEmitted.memberMap, activeMod) : []
  const checkedMembers = new Map<string, (typeof res.members)[number][]>()
  for (const member of res.members) {
    const name = member.name.startsWith(`${activeMod.name}.`) ? member.name.slice(activeMod.name.length + 1) : member.name
    const entries = checkedMembers.get(name)
    if (entries !== undefined) entries.push(member)
    else checkedMembers.set(name, [member])
  }
  const framesChecked = [...(activeEmitted.frameMembers ?? [])].every((name) => {
    const members = checkedMembers.get(name)
    return members?.some((m) => m.kind === "correctness") && members.every((m) => m.outcome === "Correct")
  })
  const verifiedRoots = nativeFns.filter((fn) => {
    if (!framesChecked) return false
    const own = checkedMembers.get(fn.dafnyName)
    if (own === undefined || !own.every((m) => m.outcome === "Correct")) return false
    if (res.status === "verified") return true
    // A caller can succeed conditionally on an unproved callee's postcondition.
    const reachable = chooseRoots(mod, [fn])
    const names = new Set([...reachable.functions, ...(reachable.helperFunctions ?? [])].map((f) => f.dafnyName))
    return res.members.every((m) => m.outcome === "Correct" || !names.has(m.name.replace(/^[^.]+\./, "")))
  })
  const verifiedFunctions = verifiedRoots.map((fn) => fn.name)
  const verifiedCount = verifiedFunctions.length
  const violationFindings: ContractFinding[] = counterexamples.map((ce) =>
    ce.replayed === true
      ? {
          ruleId: "ts/contract-violation",
          severity: "error",
          level: "smt-proved" as const,
          message: scrubDafnyTempPaths(ce.message),
          filePath: ce.filePath ?? filePath,
          line: ce.line ?? 1,
          column: 1,
          ...(ce.functionName !== undefined ? { functionName: ce.functionName } : {}),
          ...(ce.bindings !== undefined ? { counterexample: ce.bindings } : {}),
        }
      : {
          ruleId: "ts/contract-error",
          severity: "inconclusive",
          message: scrubDafnyTempPaths(ce.message),
          filePath: ce.filePath ?? filePath,
          line: ce.line ?? 1,
          column: 1,
          ...(ce.functionName !== undefined ? { functionName: ce.functionName } : {}),
        }
  )
  const realViolations = violationFindings.filter((finding) => finding.ruleId === "ts/contract-violation")
  const uncheckedRoots =
    res.status === "verified" || res.status === "sat"
      ? nativeFns
          .filter((fn) => !checkedMembers.has(fn.dafnyName))
          .map((fn): ContractFinding => ({
            ruleId: "ts/contract-error",
            severity: "inconclusive",
            filePath: fn.filePath,
            line: fn.line,
            column: 1,
            functionName: fn.name,
            message: `The verifier returned no checked obligation for "${fn.name}".`,
          }))
      : []
  // A timeout can include compiler-style file locations and a partial set
  // of checked members. Preserve the status and report the blocked roots,
  // even if another root has a replayed counterexample in the same batch.
  const timeouts: ContractFinding[] = []
  if (res.status === "timeout") {
    for (const fn of nativeFns) {
      if (verifiedRoots.includes(fn) || violationFindings.some((f) => f.filePath === fn.filePath && f.functionName === fn.name && f.severity === "error")) continue
      const own = checkedMembers.get(fn.dafnyName)
      const message = opts.signal?.aborted
        ? "Verification was cancelled."
        : own?.some((m) => m.outcome === "OutOfResource")
          ? "The solver reached its resource limit."
          : "The solver timed out" + (opts.timeoutMs === undefined ? "" : ` (limit ${opts.timeoutMs} ms)`) + "."
      timeouts.push({ ruleId: "ts/contract-error", severity: "inconclusive", filePath: fn.filePath, line: fn.line, column: 1, functionName: fn.name, message })
    }
  }
  const findings = [...violationFindings, ...uncheckedRoots, ...timeouts]
  const failedCount = realViolations.length
  const incompleteNative = findings.some((finding) => finding.severity === "inconclusive")
  const effectiveStatus =
    failedCount > 0 ? "sat" : res.status === "sat" || (res.status === "verified" && (incompleteNative || verifiedCount < nativeFns.length)) ? "unknown" : res.status
  const firstCe = realViolations[0]?.message
  const reason = firstCe ?? timeouts[0]?.message ?? (res.reason !== undefined ? scrubDafnyTempPaths(res.reason) : findings[0]?.message)

  return {
    filePath,
    status: effectiveStatus,
    ...(res.backendUsed !== undefined ? { backendUsed: res.backendUsed } : {}),
    verifiedCount,
    verifiedFunctions,
    ...(activeEmitted.frameMembers ? { usedFrames: true as const } : {}),
    verifiedRootIds: verifiedRoots.map(rootId),
    failedCount,
    members: res.members,
    findings,
    trustBoundary: [],
    ...(firstCe !== undefined ? { counterexample: firstCe } : {}),
    counterexamples: counterexamples.filter((ce) => ce.replayed === true),
    dfySource: activeEmitted.dfySource,
    durationMs: Date.now() - startedAt,
    ...(res.cached !== undefined ? { cached: res.cached } : {}),
    ...(reason !== undefined ? { reason } : {}),
    ...(effectiveStatus === "verified" && res.receipt !== undefined ? { receipt: res.receipt } : {}),
  }
}

/** Narrow an invalid program to the affected roots. Do not omit helpers
 * when bisecting, or claim success for the original program on partial data. */
export const verifyNativeBatches = async (mod: IrModule, roots: readonly IrFunction[], opts: TsDafnyVerifyOptions): Promise<readonly NativeBatch[]> => {
  const batches: NativeBatch[] = []
  const run = async (group: readonly IrFunction[]): Promise<void> => {
    const part = await verifyBatch(mod, group, opts)
    const blocked = part.members.length === 0 && (part.status === "unknown" || part.status === "error")
    if (blocked && group.length > 1 && !opts.signal?.aborted) {
      const mid = Math.ceil(group.length / 2)
      await run(group.slice(0, mid))
      await run(group.slice(mid))
      return
    }
    if (part.findings.length === 0 && part.status !== "verified") {
      const fn = group[0]!
      const message = part.reason || "The verifier did not discharge every obligation."
      batches.push({
        ...part,
        findings: [{ ruleId: "ts/contract-error", severity: "inconclusive", filePath: fn.filePath, line: fn.line, column: 1, functionName: fn.name, message }],
      })
    } else batches.push(part)
  }
  if (roots.length > 0) await run(roots)
  return batches
}

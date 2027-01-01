// Batched per-file Bayleaf verification with vacuity guards, VC caching, and human counterexamples.
import { computeDigest, mintEngineReceipt } from "../../receipt"
import { loadTypeScript } from "./../ast-utils"
import { proveDafnyWithBayleaf, type BayleafMemberOutcome } from "./../bayleaf"
import { createVcCache } from "./../cache"
import { sanitizeSolverCounterexample } from "./../counterexample-human"
import { runPool } from "./../pool"
import { checkDafnyVacuity } from "./../vacuity"
import { resolveCrossModuleUnit } from "./cross-module"
import { emitTsModuleDafny, UNLOWERED_DFY_RE } from "./emit"
import { probeFloat64Contracts } from "./fp-probe"
import { lowerTsModule } from "./lower-stmt"
import type { ContractFinding, TranslatedCounterexample, TsDafnyVerifyOptions, TsDafnyVerifyResult } from "./types"
import { collectTransitiveTrustNotes, extractMemberSignatureHeader, scrubDafnyTempPaths } from "./verify-helpers"

interface MemberMeta {
  readonly name: string
  readonly line: number
  readonly filePath: string
  readonly params?: readonly string[]
  readonly isMethod?: boolean
  readonly hasReturn?: boolean
  readonly ensuresText?: readonly string[]
}

const CE_NOISE_RE = /DafnyDt!|poly!|\$Heap|\$Is_|CanCall|!val!|!\d+\b|_module\.|\(define-fun|\(declare-|\(assert\b|\(check-sat|\(get-model|[∀∃⇒¬∧∨⊢λ]/i
const INTERNAL_SYM_RE = /^(?:sp(?:_|Filter_|Reduce_|Find_|FindIndexFrom_|FlatMap_|TryRet_|Vac_|Do_|Nc_)|decr_\d+__\d+|[wq]_\d+!)/

const extractCounterexampleBindings = (raw: string | undefined, info: MemberMeta | undefined): string | undefined => {
  if (raw === undefined) return undefined
  const paramZero = new Map<number, string>()
  const methodVers = new Map<number, { readonly ver: number; readonly val: string }>()
  let resEntry: { readonly ver: number; readonly val: string } | undefined
  const readable: string[] = []
  for (const rawLine of raw.split(/\r?\n/)) {
    const line = rawLine.trim()
    if (line.length === 0 || line === "Counterexample:" || line === "(model" || line === ")" || CE_NOISE_RE.test(line)) continue
    const eq = /^([A-Za-z0-9_!$]+)\s*=\s*(.+)$/.exec(line)
    if (eq === null || eq[1] === undefined || eq[2] === undefined) continue
    const sym = eq[1]
    const val = eq[2].trim()
    if (sym.includes("!") || INTERNAL_SYM_RE.test(sym)) continue
    const vm = /^v_(\d+)__(\d+)$/.exec(sym)
    if (vm !== null) {
      const id = Number(vm[1])
      const ver = Number(vm[2])
      if (ver === 0) paramZero.set(id, val)
      else {
        const prev = methodVers.get(id)
        if (prev === undefined || ver >= prev.ver) methodVers.set(id, { ver, val })
      }
      continue
    }
    const rm = /^res_(\d+)__(\d+)$/.exec(sym)
    if (rm !== null) {
      const ver = Number(rm[2])
      if (resEntry === undefined || ver >= resEntry.ver) resEntry = { ver, val }
      continue
    }
    readable.push(`${sym} = ${val}`)
  }
  const out: string[] = []
  const sortedIds = [...paramZero.keys()].sort((a, b) => a - b)
  if (info?.params !== undefined && sortedIds.length === info.params.length) {
    sortedIds.forEach((id, i) => out.push(`${info.params![i]!} = ${paramZero.get(id)!}`))
  }
  out.push(...readable)
  if (resEntry !== undefined) {
    out.push(`result = ${resEntry.val}`)
  } else if (info?.isMethod && info.hasReturn && sortedIds.length > 0) {
    const retId = sortedIds[sortedIds.length - 1]! + 1
    const mRet = methodVers.get(retId)
    if (mRet !== undefined) out.push(`result = ${mRet.val}`)
  }
  if (out.length > 0) return out.slice(0, 8).join(", ")
  return sanitizeSolverCounterexample(raw)
}

const humanizeContractExpr = (text: string): string =>
  text
    .replace(/\\result\b/g, "result")
    .replace(/<==>/g, "if and only if")
    .replace(/==>/g, "implies")
    .replace(/\bOption<([^>]*)>/g, "$1 | undefined")
    .replace(/\s+/g, " ")
    .trim()

const translateCounterexamples = (
  members: readonly BayleafMemberOutcome[],
  fallbackCe: string | undefined,
  memberMap: ReadonlyMap<string, MemberMeta>
): readonly TranslatedCounterexample[] => {
  const out: TranslatedCounterexample[] = []
  for (const m of members) {
    if (m.outcome !== "Errors") continue
    const cleanName = m.name.replace(/^[^.]+\./, "")
    const info = memberMap.get(m.name) ?? memberMap.get(cleanName)
    const hasRawCounterexample = m.counterexample !== undefined && m.counterexample.trim().length > 0
    const bindings = extractCounterexampleBindings(m.counterexample, info)
    const ensText = info?.ensuresText && info.ensuresText.length > 0 ? ` ensures ${info.ensuresText.map(humanizeContractExpr).join(" && ")}` : ""
    const message =
      ensText.length > 0
        ? `Contract violated in ${info?.name ?? cleanName}:${ensText}`
        : `Contract violation in ${info !== undefined ? `${info.name} (line ${info.line})` : cleanName}: postcondition could not be proved.`
    out.push({
      ...(info !== undefined ? { functionName: info.name, line: info.line } : {}),
      ...(bindings !== undefined ? { bindings } : {}),
      ...(hasRawCounterexample ? { hasRawCounterexample: true } : {}),
      message,
    })
  }
  if (out.length === 0 && fallbackCe !== undefined) {
    const hasRawCounterexample = fallbackCe.trim().length > 0
    const bindings = extractCounterexampleBindings(fallbackCe, undefined)
    out.push({
      ...(bindings !== undefined ? { bindings } : {}),
      ...(hasRawCounterexample ? { hasRawCounterexample: true } : {}),
      message: bindings ?? "Contract violation: postcondition could not be proved.",
    })
  }
  return out
}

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

/** Compile and verify a single TypeScript module's contracts against Bayleaf in one batched call. */
export const verifyTsModuleWithBayleaf = async (code: string, opts: TsDafnyVerifyOptions = {}): Promise<TsDafnyVerifyResult> => {
  const startedAt = Date.now()
  const filePath = opts.filePath ?? "module.ts"
  const ts = await loadTypeScript(opts.ts)
  if (ts === undefined) return makeEmptyResult(filePath, "unavailable", startedAt, "typescript peer dependency is unavailable")

  const unit = resolveCrossModuleUnit({
    ts,
    entryPath: filePath,
    entryCode: code,
    ...(opts.files !== undefined ? { files: opts.files } : {}),
    ...(opts.readFile !== undefined ? { readFile: opts.readFile } : {}),
    ...(opts.astCache !== undefined ? { astCache: opts.astCache } : {}),
    maxDepth: opts.resolveImports === false ? 0 : 4,
  })
  const mod = lowerTsModule(ts, unit.entry, unit.dependencies)

  const assumeErrors = mod.findings.filter((f) => f.ruleId === "ts/contract-assume-forbidden")
  if (assumeErrors.length > 0) {
    return makeEmptyResult(filePath, "error", startedAt, assumeErrors[0]!.message, {
      failedCount: assumeErrors.length,
      findings: mod.findings,
      trustBoundary: mod.trustNotes,
    })
  }

  const emitted = emitTsModuleDafny(mod, { treeShake: true })
  const contractFns = mod.functions.filter((f) => f.hasContracts)
  if (contractFns.length === 0) {
    return makeEmptyResult(filePath, "skipped", startedAt, "no contract-bearing functions found", {
      findings: mod.findings,
      trustBoundary: mod.trustNotes,
      dfySource: emitted.dfySource,
    })
  }

  // Fail closed when any contract-bearing function (or a transitively called helper) has trust boundaries.
  const explicitRealFns = new Set(contractFns.filter((f) => f.explicitReal === true).map((f) => f.name))
  const unsoundNotes = collectTransitiveTrustNotes(mod, contractFns).filter((n) => !(n.kind === "float-semantics" && explicitRealFns.has(n.name)))
  let fpVerifiedCount = 0
  let fpProvedNames = new Set<string>()
  let fpDigestParts: string[] = []
  let activeContractFns = contractFns
  let activeEmitted = emitted
  let activeMod = mod
  if (unsoundNotes.length > 0) {
    const floatNotes = unsoundNotes.filter((n) => n.kind === "float-semantics")
    const floatFnNames = new Set(floatNotes.map((n) => n.name))
    const floatContractFns = contractFns.filter((f) => !explicitRealFns.has(f.name) && floatFnNames.has(f.name) && f.trustNotes.some((n) => n.kind === "float-semantics"))
    const fpOutcomes =
      floatContractFns.length > 0
        ? await probeFloat64Contracts(floatContractFns, {
            ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
            ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
            ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
            ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
          })
        : []
    const refutedOutcomes = fpOutcomes.filter((o) => o.verdict === "refuted")
    const provedOutcomes = fpOutcomes.filter((o) => o.verdict === "proved")
    const inconclusiveOutcomes = fpOutcomes.filter((o) => o.verdict === "inconclusive")
    const provedNames = new Set(provedOutcomes.map((o) => o.functionName))
    const refutedNames = new Set(refutedOutcomes.map((o) => o.functionName))
    const handledNames = new Set([...provedNames, ...refutedNames])
    const remainingUnsound = unsoundNotes.filter((n) => !(n.kind === "float-semantics" && handledNames.has(n.name)))
    const fpFindings = [...refutedOutcomes, ...inconclusiveOutcomes].map((o) => o.finding).filter((f): f is ContractFinding => f !== undefined)
    const seenFn = new Set<string>()
    const trustFindings: ContractFinding[] = []
    for (const note of remainingUnsound) {
      if (inconclusiveOutcomes.some((o) => o.functionName === note.name)) continue
      const key = `${note.name}:${note.line}`
      if (seenFn.has(key)) continue
      seenFn.add(key)
      trustFindings.push({
        ruleId: "ts/contract-error",
        severity: "inconclusive",
        message: scrubDafnyTempPaths(`Cannot soundly verify "${note.name}": ${note.reason}`),
        filePath,
        line: note.line,
        column: 1,
        functionName: note.name,
      })
    }
    if (refutedOutcomes.length > 0) {
      const refFindings = refutedOutcomes.map((o) => o.finding).filter((f): f is ContractFinding => f !== undefined)
      const firstRef = refFindings[0]
      if (firstRef === undefined) return makeEmptyResult(filePath, "unknown", startedAt, "Floating-point contract check was inconclusive.")
      const firstCe = firstRef.message
      return makeEmptyResult(filePath, "sat", startedAt, firstCe, {
        failedCount: refFindings.length,
        findings: [...mod.findings, ...fpFindings, ...trustFindings],
        trustBoundary: mod.trustNotes,
        counterexample: firstCe,
        counterexamples: refFindings.map((f) => ({
          ...(f.functionName !== undefined ? { functionName: f.functionName } : {}),
          line: f.line,
          ...(f.counterexample !== undefined ? { bindings: f.counterexample } : {}),
          message: f.message,
        })),
        dfySource: UNLOWERED_DFY_RE.test(emitted.dfySource) ? "" : emitted.dfySource,
      })
    }
    if (remainingUnsound.length > 0 || inconclusiveOutcomes.length > 0) {
      const first = fpFindings[0] ?? trustFindings[0]
      if (first === undefined) return makeEmptyResult(filePath, "unknown", startedAt, "Trust boundary prevented verification.")
      return makeEmptyResult(filePath, "unknown", startedAt, first.message, {
        findings: [...mod.findings, ...fpFindings, ...trustFindings],
        trustBoundary: mod.trustNotes,
        dfySource: UNLOWERED_DFY_RE.test(emitted.dfySource) ? "" : emitted.dfySource,
      })
    }
    // All float-flagged contract functions were proved by symbolic Z3 QF_FP and no other unsound notes remain.
    const nonFloatFns = contractFns.filter((f) => !provedNames.has(f.name))
    const queryDigest = computeDigest(provedOutcomes.map((o) => o.queryDigest ?? o.functionName).join("\n"))
    const assertionCount = provedOutcomes.reduce((acc, o) => acc + (o.assertionCount ?? 1), 0)
    if (nonFloatFns.length === 0) {
      const receipt = mintEngineReceipt({ ruleId: "ts-dafny/fp-probe", engine: "smt", status: "verified", queryDigest, assertionCount: Math.max(1, assertionCount) })
      return makeEmptyResult(filePath, "verified", startedAt, `Verified ${provedOutcomes.length} contract function(s) via symbolic Z3 QF_FP.`, {
        verifiedCount: provedOutcomes.length,
        findings: mod.findings,
        trustBoundary: mod.trustNotes.filter((n) => !(n.kind === "float-semantics" && provedNames.has(n.name))),
        dfySource: UNLOWERED_DFY_RE.test(emitted.dfySource) ? "" : emitted.dfySource,
        receipt,
      })
    }
    // Verify remaining non-float contract functions in Bayleaf without sending float-flagged functions through Dafny int/real proof.
    fpVerifiedCount = provedOutcomes.length
    fpProvedNames = provedNames
    fpDigestParts = provedOutcomes.map((o) => o.queryDigest ?? o.functionName)
    activeMod = { ...mod, functions: mod.functions.filter((f) => !provedNames.has(f.name)) }
    activeContractFns = nonFloatFns
    activeEmitted = emitTsModuleDafny(activeMod, { treeShake: true })
  }

  // Bail out cleanly instead of emitting broken temp Dafny with unlowered sentinel tokens.
  if (UNLOWERED_DFY_RE.test(activeEmitted.dfySource)) {
    const first = activeContractFns[0]!
    const finding: ContractFinding = {
      ruleId: "ts/contract-error",
      severity: "warning",
      message: `Cannot soundly verify "${first.name}": module contains unlowered types or expressions.`,
      filePath,
      line: first.line,
      column: 1,
      functionName: first.name,
    }
    return makeEmptyResult(filePath, "unknown", startedAt, finding.message, {
      findings: [...mod.findings, finding],
      trustBoundary: [...mod.trustNotes, { name: first.name, reason: "Contains unlowered types or expressions.", line: first.line, filePath, kind: "unlowerable-expr" }],
      dfySource: "",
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
        line: activeContractFns[0]?.line ?? 1,
        column: 1,
      }
      return makeEmptyResult(filePath, "unknown", startedAt, finding.message, {
        findings: [...mod.findings, finding],
        trustBoundary: mod.trustNotes,
        dfySource: activeEmitted.dfySource,
      })
    }
    // Semantic precondition-satisfiability probe via Bayleaf: if `requires ==> false` proves, preconditions contradict.
    const fnsWithReq = activeContractFns.filter((f) => f.requires.length > 0)
    if (fnsWithReq.length > 0) {
      const probeLines: string[] = []
      const probeMap = new Map<string, { readonly name: string; readonly line: number }>()
      for (const fn of fnsWithReq) {
        const probeName = `spVac_${fn.dafnyName}`
        const sig = extractMemberSignatureHeader(activeEmitted.dfySource, fn.dafnyName)
        if (sig === undefined || sig.reqLines.length === 0) continue
        probeLines.push(`  method ${probeName}(${sig.params})`, ...sig.reqLines, "    ensures false", "  {}")
        probeMap.set(probeName, { name: fn.name, line: fn.line })
      }
      if (probeLines.length > 0) {
        const closeIdx = activeEmitted.dfySource.lastIndexOf("}")
        const probeSource = closeIdx >= 0 ? `${activeEmitted.dfySource.slice(0, closeIdx)}\n${probeLines.join("\n")}\n}\n` : activeEmitted.dfySource
        const probeRes = await proveDafnyWithBayleaf(probeSource, {
          fileName: `${activeMod.name}_vac.dfy`,
          ...(opts.timeoutMs !== undefined ? { timeoutMs: Math.min(opts.timeoutMs, 15_000) } : {}),
          ruleId: "ts-dafny/vacuity",
          backend: opts.backend ?? "auto",
          ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
          ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
          cache: opts.cache ?? createVcCache(),
          ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
          skipVacuityCheck: true,
          memberPrefixes: [...probeMap.keys()],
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
          return makeEmptyResult(filePath, "unknown", startedAt, finding.message, {
            findings: [...mod.findings, finding],
            trustBoundary: mod.trustNotes,
            dfySource: activeEmitted.dfySource,
          })
        }
      }
    }
  }

  const cache = opts.cache ?? createVcCache()
  const seeds = opts.seeds && opts.seeds.length > 0 ? opts.seeds : [0]
  let lastRes: Awaited<ReturnType<typeof proveDafnyWithBayleaf>> | undefined
  for (const seed of seeds) {
    lastRes = await proveDafnyWithBayleaf(activeEmitted.dfySource, {
      fileName: `${activeMod.name}.dfy`,
      ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
      seed,
      ruleId: "ts-dafny/contract",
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
    res = await proveDafnyWithBayleaf(activeEmitted.dfySource, {
      fileName: `${activeMod.name}.dfy`,
      ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
      seed: seeds[0] ?? 0,
      ruleId: "ts-dafny/contract",
      backend: opts.backend ?? "auto",
      ...(opts.bayleafPath !== undefined ? { bayleafPath: opts.bayleafPath } : {}),
      ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
      ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
      skipVacuityCheck: opts.skipVacuityCheck === true,
    })
  }
  const counterexamples = res.status === "sat" ? translateCounterexamples(res.members, res.counterexample, activeEmitted.memberMap) : []
  const isUserMember = (mName: string): boolean => {
    const clean = mName.replace(/^[^.]+\./, "")
    return activeEmitted.memberMap.has(mName) || activeEmitted.memberMap.has(clean)
  }
  const userMembers = res.members.filter((m) => isUserMember(m.name))
  const verifiedCount =
    (userMembers.length > 0 ? userMembers.filter((m) => m.outcome === "Correct").length : res.status === "verified" ? activeContractFns.length : 0) + fpVerifiedCount
  const violationFindings: ContractFinding[] = counterexamples.map((ce) =>
    ce.bindings !== undefined || ce.hasRawCounterexample === true
      ? {
          ruleId: "ts/contract-violation",
          severity: "error",
          message: scrubDafnyTempPaths(ce.message),
          filePath,
          line: ce.line ?? 1,
          column: 1,
          ...(ce.functionName !== undefined ? { functionName: ce.functionName } : {}),
          ...(ce.bindings !== undefined ? { counterexample: ce.bindings } : {}),
        }
      : {
          ruleId: "ts/contract-error",
          severity: "inconclusive",
          message: scrubDafnyTempPaths(`Solver inconclusive (no concrete counterexample): ${ce.message}`),
          filePath,
          line: ce.line ?? 1,
          column: 1,
          ...(ce.functionName !== undefined ? { functionName: ce.functionName } : {}),
        }
  )
  const realViolations = violationFindings.filter((f) => f.ruleId === "ts/contract-violation")
  const hasRealViolation = realViolations.length > 0
  const effectiveStatus = res.status === "sat" && !hasRealViolation ? "unknown" : res.status
  const effectiveFailed = hasRealViolation ? realViolations.length : 0
  const firstCe = realViolations[0]?.message
  const cleanReason = res.reason !== undefined ? scrubDafnyTempPaths(res.reason) : undefined
  const outTrust = fpDigestParts.length > 0 ? mod.trustNotes.filter((n) => !(n.kind === "float-semantics" && fpProvedNames.has(n.name))) : mod.trustNotes

  return {
    filePath,
    status: effectiveStatus,
    ...(res.backendUsed !== undefined ? { backendUsed: res.backendUsed } : {}),
    verifiedCount,
    failedCount: effectiveFailed,
    members: res.members,
    findings: [...mod.findings, ...violationFindings],
    trustBoundary: outTrust,
    ...(firstCe !== undefined ? { counterexample: firstCe } : {}),
    counterexamples: counterexamples.filter((ce) => ce.bindings !== undefined || ce.hasRawCounterexample === true),
    dfySource: emitted.dfySource,
    durationMs: Date.now() - startedAt,
    ...(res.cached !== undefined ? { cached: res.cached } : {}),
    ...(cleanReason !== undefined ? { reason: effectiveStatus === "sat" && firstCe !== undefined ? firstCe : cleanReason } : {}),
    ...(res.receipt !== undefined ? { receipt: res.receipt } : {}),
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
    (f, _idx, signal) =>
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

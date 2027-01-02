import { callbackBindings } from "./float-call-graph"
import { dispatchClaims } from "./float-callback-origin"
import { loopDemand } from "./float-safety-plan"
import { importBoundaries, importReason } from "./float-imports"
import { groupImportIssues } from "./float-import-report"
import { projectArrayOperations } from "./float-local-arrays"
import { checkedPair, explainWithInputs, openGuard } from "./float-input-witness"
import { demands } from "./float-demand"
import { availableParallelism } from "node:os"
// Report a site once. Positive proof claims require all modeled paths to discharge the same obligation.
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import type { TsNode, TsSourceFile } from "../ast-utils"
import { factsOf } from "./float-loop"
import { lowerProgram } from "./float-program"
import type { FloatModel, Fn, LoopFacts, Obligation } from "./float-model"
import { classProjectionPremise } from "./float-class-projection"
import { decideFloat, witnessText, type FpDecision } from "./float-solver"
import { proveLoop, proveLoopSafety, proveRecursion, type TerminationResult } from "./float-termination"
import { evalTerm, TRUE, type Scalar } from "./float-terms"
import type { AutoProofResult, AutoProofRuleId } from "./types"

interface FloatResults {
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
  readonly coveredRuleIds: Set<string>
}
const emptyResults = (): FloatResults => ({ findings: [], proved: [], trustBoundary: [], coveredRuleIds: new Set() })

const printValue = (v: Scalar): string => (Object.is(v, -0) ? "-0" : String(v))
const witnessFor = (o: Obligation, d: FpDecision): string | undefined => {
  const text: string[] = []
  const inputs = witnessText(d.witness)
  if (inputs !== undefined) text.push(inputs)
  text.push(...o.state.notes)
  const model = new Map([...(d.witness ?? [])].map(([symbol, scalar]) => [symbol.id, scalar]))
  const labels = new Set([...(d.witness ?? [])].map(([symbol]) => symbol.label))
  for (const [key, node] of Object.entries(o.witness ?? {})) {
    const v = evalTerm(node, model)
    if (v !== undefined && !labels.has(key)) text.push(`${key} = ${printValue(v)}`)
  }
  return text.length > 0 ? text.join(", ") : undefined
}

const indexedMessage = (o: Obligation, d: FpDecision): string => {
  if (o.code !== "ts/bounds-out-of-range" || o.witness?.index === undefined) return o.message
  const model = new Map([...(d.witness ?? [])].map(([symbol, scalar]) => [symbol.id, scalar]))
  const index = evalTerm(o.witness.index, model)
  const length = Object.entries(o.witness).find(([key]) => key.endsWith(".length"))
  if (length !== undefined && index !== undefined && index === evalTerm(length[1], model)) {
    return `Index can reach \`${length[0]}\` (off-by-one) in \`${o.node.getText()}\`.`
  }
  return o.message
}

const evidenceDetail = (docs: readonly FpDecision[], startupProjection = false): string => {
  const ids = [...new Set(docs.flatMap((d) => (d.digest !== undefined ? [d.digest] : [])))]
  const semantics =
    "Inputs follow their declared types. Collection models assume standard methods and initialized, type-conforming elements unless construction or mutation models holes."
  const projection = docs.some((d) => d.projection === "word-range")
    ? " The floating-point projection uses word ranges and an upper bound on nonnegative inputs that cannot wrap."
    : ""
  const startup = startupProjection ? " The typed function-entry claim is conditional on successful module initialization." : ""
  return ids.length === 0
    ? `Exact JavaScript evaluation of the lowered control flow. ${semantics}${startup}`
    : `Z3 checked JavaScript numeric control flow with ${[...new Set(docs.flatMap((d) => d.encoding ?? d.logic ?? []))].join(" and ")}. Obligation digests: ${ids.join(", ")}. ${semantics}${projection}${startup}`
}

const solverMeta = (dec: FpDecision) =>
  dec.digest === undefined
    ? undefined
    : {
        logic: dec.logic,
        queryDigest: dec.digest,
        ...(dec.encoding ? { encoding: dec.encoding } : {}),
        ...(dec.projection ? { projection: dec.projection } : {}),
      }

const witnessMeta = (dec: FpDecision): Readonly<Record<string, unknown>> | undefined => {
  const meta = solverMeta(dec)
  return meta === undefined ? undefined : { ...meta, replay: "lowered JavaScript expressions and path guards" }
}

const locate = (node: TsNode, files: ReadonlyMap<TsSourceFile, string>) => {
  const sf = node.getSourceFile()
  const file = files.get(sf)
  if (file === undefined) return undefined
  const pos = sf.getLineAndCharacterOfPosition(node.getStart(sf))
  return { location: `${file}:${pos.line + 1}`, column: pos.character + 1 }
}

const classGap = (m: FloatModel, node: TsNode): string | undefined => {
  for (let owner: TsNode | undefined = node; owner; owner = owner.parent) {
    if (m.ts.isClassLike(owner)) {
      const gap = m.classGaps.get(owner)
      if (gap) return gap
    }
  }
}

const markOpen = (out: FloatResults, node: TsNode, location: ReturnType<typeof locate>, code: AutoProofRuleId, reason: string, skipSmt: boolean): void => {
  if (location === undefined) return
  out.coveredRuleIds.add(code)
  out.trustBoundary.push({
    surface: `auto-proof:${code}@${location.location}:${location.column}`,
    reason,
    mitigation: "Use supported JavaScript operations and enable Z3 for this obligation.",
  })
  if (!skipSmt || reason !== "SMT was skipped") {
    out.findings.push({ ...location, code, severity: "inconclusive", message: `${reason}: \`${node.getText().split("\n")[0]}\`.` })
  }
}

type BoundaryReplay = (fn: Fn) => Promise<readonly Obligation[]>
const reportObligations = async (
  m: FloatModel,
  out: FloatResults,
  obligations: readonly Obligation[],
  files: ReadonlyMap<TsSourceFile, string>,
  replay?: BoundaryReplay
): Promise<void> => {
  const first = obligations[0]!
  const location = locate(first.node, files)
  if (location === undefined) return
  const { node, code } = first
  const refined = obligations.filter((o) => o.state.concrete)
  const dynamic = obligations.filter((o) => !o.state.concrete)
  const allPaths = [...refined, ...dynamic]
  if (first.unreachable === true) {
    if (classGap(m, node)) return
    // Every predecessor must make the branch infeasible. For a branch, check
    // that the enclosing path is feasible, so an already dead block is not reported twice.
    if (allPaths.some((o) => o.pathOnly && o.bad === undefined && !o.state.facts.length && !o.state.loopFacts.length)) return
    let anyParent = first.pathOnly === true
    let proofDecision: FpDecision | undefined
    // Try complete predecessors first. A feasible arm can refute the
    // contradiction even if an independent sibling used an opaque iterator.
    // A proof still needs every predecessor, including the incomplete ones.
    const incomplete = (o: Obligation) => o.why !== undefined || o.state.gaps.size > 0
    for (const o of allPaths.toSorted((a, b) => Number(incomplete(a)) - Number(incomplete(b)))) {
      if (incomplete(o)) {
        if (first.branchGuard && o.state.unresolvedImports) markOpen(out, node, location, code, importReason(o.state, o.why ?? o.state.gaps.values().next().value)!, false)
        return
      }
      const facts = factsOf(o.state, undefined, o.bad === undefined ? [] : [o.bad])
      const branch = await decideFloat(m.opts, code, facts, o.bad ?? TRUE, "universal")
      if (branch.status !== "unsat") {
        if (branch.status === "inconclusive" && branch.reason === "SMT was skipped") markOpen(out, node, location, code, branch.reason, true)
        else if (first.branchGuard && o.state.unresolvedImports && (branch.status === "inconclusive" || (!refined.length && allPaths.some(incomplete))))
          markOpen(out, node, location, code, importReason(o.state, branch.reason ?? "branch feasible only in an abstract state")!, false)
        return
      }
      if (!anyParent && o.pathOnly !== true) {
        const feasible = await decideFloat(m.opts, code, facts, TRUE, "universal")
        if (feasible.status === "inconclusive") {
          if (feasible.reason === "SMT was skipped") markOpen(out, node, location, code, feasible.reason, true)
          return
        }
        if (feasible.status === "unsat") continue
        anyParent = true
      }
      if (proofDecision === undefined || branch.level === "smt-proved") proofDecision = branch
    }
    if (anyParent && proofDecision !== undefined) {
      if (first.frame && replay) {
        // Type declarations disappear at the boundary. A guard protecting a JS
        // caller can be reachable even though it is impossible for a typed caller.
        const candidates = (await replay(first.frame)).filter(
          (o) => o.node === node && o.unreachable && (o.property === first.property || (first.property === "statement reachability" && o.pathOnly))
        )
        if (!candidates.length) return
        const second = emptyResults()
        await reportObligations(m, second, candidates, files)
        const confirmed = second.findings.find((f) => f.severity === "error")
        if (!confirmed) {
          out.coveredRuleIds.add(code)
          out.proved.push({
            ruleId: code,
            subject: location.location,
            file: files.get(node.getSourceFile())!,
            line: node.getSourceFile().getLineAndCharacterOfPosition(node.getStart()).line + 1,
            property: "The declared input types exclude this path. Runtime callers can require an additional guard.",
            level: proofDecision.level ?? "static-ir-proved",
            detail: evidenceDetail(
              [proofDecision],
              allPaths.some((p) => p.state.startupProjection)
            ),
          })
          return
        }
        if (confirmed.level === "smt-proved" && confirmed.meta?.queryDigest !== undefined)
          proofDecision = {
            status: "unsat",
            level: "smt-proved",
            digest: String(confirmed.meta.queryDigest),
            logic: confirmed.meta.logic === "QF_LIA" || confirmed.meta.logic === "QF_NIA" ? confirmed.meta.logic : "QF_FP",
            ...(confirmed.meta.encoding === "QF_FPBV" ? { encoding: confirmed.meta.encoding } : {}),
            ...(confirmed.meta.projection === "word-range" ? { projection: confirmed.meta.projection } : {}),
          }
      }
      out.coveredRuleIds.add(code)
      const meta = solverMeta(proofDecision)
      out.findings.push({
        ...location,
        code,
        severity: "error",
        level: proofDecision.level ?? "static-ir-proved",
        message: first.message + (allPaths.some((path) => path.state.notes.includes(classProjectionPremise)) ? " " + classProjectionPremise : ""),
        remediation: first.remediation,
        ...(meta !== undefined ? { meta } : {}),
      })
    }
    return
  }

  let reachable = false
  let undecidedReachability: string | undefined
  let why: string | undefined
  const discharged: FpDecision[] = []
  for (const o of allPaths) {
    // A caller-site projection can only contribute a replayed violation.
    // Once a predecessor is open the remaining abstract states cannot
    // restore a proof. Concrete executions always run first.
    if (!o.state.concrete && (first.callerOnly || why !== undefined)) break
    const gap = o.state.gaps.values().next().value ?? o.why
    if (gap !== undefined || o.bad === undefined) {
      if (first.callerOnly || why !== undefined) continue
      const facts = factsOf(o.state, undefined, o.bad === undefined ? [] : [o.bad])
      const path = await decideFloat(m.opts, code, facts, TRUE, "universal")
      if (path.status !== "unsat")
        why ??= first.branchGuard ? (importReason(o.state, gap ?? path.reason) ?? "unsupported obligation") : (gap ?? path.reason ?? "unsupported obligation")
      continue
    }
    const facts = factsOf(o.state, undefined, [o.bad])
    const mode = o.state.concrete ? "witness" : "universal"
    const check = await decideFloat(m.opts, code, facts, o.bad, mode)
    if (check.status === "sat" && o.state.concrete) {
      out.coveredRuleIds.add(code)
      const ce = witnessFor(o, check)
      const meta = witnessMeta(check)
      out.findings.push({
        ...location,
        code,
        severity: "error",
        level: check.level ?? "static-ir-proved",
        message: indexedMessage(o, check),
        remediation: o.remediation,
        ...(ce !== undefined ? { counterexample: ce } : {}),
        ...(meta !== undefined ? { meta } : {}),
      })
      return
    }
    if (first.callerOnly) continue
    if (check.status === "unsat") {
      // Prove the negated implication unsatisfiable for *every* predecessor.
      // Non-vacuity of the site needs one model of their disjunction. A
      // second predecessor need not recreate that model (and can be dead).
      discharged.push(check)
      if (!reachable) {
        const path = await decideFloat(m.opts, code, facts, TRUE, "universal")
        reachable = path.status === "sat"
        if (path.status === "inconclusive") undecidedReachability ??= path.reason ?? "precondition feasibility could not be established"
      }
    } else why ??= check.reason ?? "violation in an inductive overapproximation without a reachable replay"
  }

  if (first.callerOnly) return
  why ??= classGap(m, node)
  if (!reachable) why ??= undecidedReachability
  if (why !== undefined) {
    markOpen(out, node, location, code, why, m.opts.skipSmt === true)
  } else if (reachable) {
    out.coveredRuleIds.add(code)
    out.proved.push({
      ruleId: code,
      subject: location.location,
      property: `${code}: ${first.property}`,
      level: discharged.some((d) => d.level === "smt-proved") ? "smt-proved" : "static-ir-proved",
      detail: evidenceDetail(
        discharged,
        allPaths.some((p) => p.state.startupProjection)
      ),
    })
  }
}

const reportTermination = (
  m: FloatModel,
  out: FloatResults,
  results: readonly TerminationResult[],
  files: ReadonlyMap<TsSourceFile, string>,
  startup: ReadonlySet<TerminationResult>
): void => {
  const code = "ts/non-termination"
  for (const candidates of Object.values(Object.groupBy(results, (r) => `${r.node.getSourceFile().fileName}:${r.node.pos}`))) {
    const actual = candidates?.filter((c) => c.verdict !== "unreachable") ?? []
    if (actual.length === 0) continue
    const first = actual[0]!
    const location = locate(first.node, files)
    if (location === undefined) continue
    const w = actual.find((r) => r.verdict === "refuted")
    if (w !== undefined) {
      out.coveredRuleIds.add(code)
      const meta = w.evidence !== undefined ? witnessMeta(w.evidence) : undefined
      out.findings.push({
        ...location,
        code,
        severity: "error",
        level: w.evidence?.level ?? "static-ir-proved",
        message: `Non-termination: ${w.description}.`,
        remediation: "Use a base case or update the state so every continuing transition makes progress.",
        ...(w.witness !== undefined ? { counterexample: w.witness } : {}),
        ...(meta !== undefined ? { meta } : {}),
      })
      continue
    }
    const open = actual.find((r) => r.verdict === "inconclusive")?.description ?? classGap(m, first.node)
    if (open !== undefined) {
      markOpen(out, first.node, location, code, open, m.opts.skipSmt === true)
      continue
    }
    out.coveredRuleIds.add(code)
    const evidence = actual.flatMap((r) => (r.evidence !== undefined ? [r.evidence, ...(r.supportingEvidence ?? [])] : []))
    out.proved.push({
      ruleId: code,
      subject: location.location,
      property: `${code}: ${[...new Set(actual.map((r) => r.description))].join(". ")}`,
      level: evidence.some((r) => r.level === "smt-proved") ? "smt-proved" : "static-ir-proved",
      detail: evidenceDetail(
        evidence,
        actual.some((result) => startup.has(result))
      ),
    })
  }
}

export const reportFloatProgram = async (
  { model: m, studies, groups, sources }: Awaited<ReturnType<typeof import("./float-program").lowerProgram>>,
  files: ReadonlyMap<TsSourceFile, string>
): Promise<AutoProofResult> => {
  const out = emptyResults()
  out.trustBoundary.push(...importBoundaries(m, files))
  const termResults: TerminationResult[] = []
  const startup = new Set<TerminationResult>()
  // Invariants are also used by bounds and non-null obligations in loop bodies.
  const terminationEnabled = m.opts.enabledRuleIds?.has("ts/non-termination") ?? true
  // Index dependencies once. A large parser can have thousands of loop
  // heads and many distinct paths to one branch.
  const demand = terminationEnabled ? undefined : await loopDemand(m, files)
  const dependents = new Map<LoopFacts, Obligation[]>()
  const usedLoopFacts = new Set<LoopFacts>()
  for (const item of m.obligations) {
    // Foreign obligations are handled when their source is selected.
    // A call projection can only give a concrete execution, never a
    // universal claim from a loop invariant.
    if (demand && !demand(item)) continue
    for (const loop of item.state.loopFacts) {
      if (files.has(item.node.getSourceFile())) usedLoopFacts.add(loop)
      const list = dependents.get(loop)
      if (list) list.push(item)
      else dependents.set(loop, [item])
    }
  }
  // Children are appended before their parent. Mark imported child studies
  // first, including loops with no exit edge to carry their facts forward.
  for (const study of m.safetyLoops) {
    if (m.opts.signal?.aborted) break
    if (usedLoopFacts.has(study.facts)) await proveLoopSafety(m, study, dependents.get(study.facts) ?? [])
  }
  const needsRanking = new Set<LoopFacts>()
  if (terminationEnabled)
    for (const study of studies.toReversed()) {
      if (!files.has(study.node.getSourceFile()) && !needsRanking.has(study.facts)) continue
      needsRanking.add(study.facts)
      for (const child of study.nested) needsRanking.add(child)
    }
  for (const study of studies) {
    if (m.opts.signal?.aborted) break
    const obligations = dependents.get(study.facts) ?? []
    if (!needsRanking.has(study.facts)) {
      if (usedLoopFacts.has(study.facts)) await proveLoopSafety(m, study, obligations)
      continue
    }
    const result = await proveLoop(m, study, obligations)
    if (study.initial.startupProjection) startup.add(result)
    if (terminationEnabled) termResults.push(result)
  }
  if (terminationEnabled) {
    for (const group of groups) {
      if (m.opts.signal?.aborted) break
      if (!group.functions.some((fn) => files.has(fn.getSourceFile()))) continue
      const checked = await proveRecursion(m, group)
      termResults.push(...checked)
    }
    const { bounds, edges } = await callbackBindings(m, files)
    out.proved.push(...dispatchClaims(bounds, (node) => (classGap(m, node) ? undefined : locate(node, files)?.location)))
    termResults.push(...edges)
    reportTermination(m, out, termResults, files, startup)
  }
  const byNode = new Map<string, Obligation[]>()
  for (const offered of m.obligations)
    for (const o of demands(offered)) {
      if (!files.has(o.node.getSourceFile())) continue
      // A statement after an unconditional exit on one pass can still be
      // reached from a different loop iteration or argument partition.
      if (o.unreachable && (m.incompleteSites.has(o.node) || (o.property === "statement reachability" && m.entered.has(o.node)))) continue
      const key = `${o.node.getSourceFile().fileName}:${o.node.pos}:${o.code}:${o.unreachable === true ? o.property : ""}`
      const list = byNode.get(key) ?? []
      list.push(o)
      byNode.set(key, list)
    }
  // A frame proof quantifies over every store at a cut point, including
  // predecessors that did not fit into whole-function exploration. Use it
  // only on a proof. A concrete counterexample always takes precedence.
  const local = new Map<TsNode, Obligation>()
  for (const file of files.keys())
    for (const [node, obligation] of await projectArrayOperations(m, file)) {
      local.set(node, obligation)
      const key = `${file.fileName}:${node.pos}:${obligation.code}:`
      if (!byNode.has(key)) byNode.set(key, [])
    }
  const checked = new Map<Fn, readonly Obligation[]>()
  const replay: BoundaryReplay = async (fn) => {
    let seen = checked.get(fn)
    if (seen) return seen
    const widened = await lowerProgram(m.prog, sources, new Set(files.keys()), { ...m.opts, enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]) }, fn)
    seen = widened.model.obligations.filter((o) => !widened.model.incompleteSites.has(o.node) && !(o.property === "statement reachability" && widened.model.entered.has(o.node)))
    checked.set(fn, seen)
    return seen
  }
  // Sites share the completed loop invariants, but their decisions are
  // independent. Collect results in source traversal order.
  const sites = [...byNode.entries()]
  const byKey = new Map([...local].map(([node, o]) => [`${node.getSourceFile().fileName}:${node.pos}:${o.code}:`, o]))
  const completed: FloatResults[] = []
  let next = 0
  const solveSites = async (): Promise<void> => {
    for (let i = next++; i < sites.length && !m.opts.signal?.aborted; i = next++) {
      const result = emptyResults()
      const [key, paths] = sites[i]!
      if (paths.length) await reportObligations(m, result, paths, files, replay)
      const alternate = byKey.get(key)
      if (alternate && !result.proved.length && !result.findings.some((f) => f.severity === "error")) {
        const projection = emptyResults()
        await reportObligations(m, projection, [alternate], files)
        if (projection.proved.length || !paths.length) {
          completed[i] = projection
          continue
        }
      }
      completed[i] = result
    }
  }
  await Promise.all(Array.from({ length: Math.min(4, availableParallelism(), sites.length) }, solveSites))
  // Replay only when a reachability diagnostic remains open or the
  // caller asked to inspect the branch. Other properties keep their
  // independent results, including gaps at the very same source line.
  const open = new Map<TsNode, number>()
  for (const [i, result] of completed.entries()) {
    if (!result || result.findings.length !== 1 || result.findings[0]?.severity !== "inconclusive" || result.proved.length) continue
    const paths = sites[i]![1]
    if (openGuard(paths)) open.set(paths[0]!.node, i)
  }
  const evidence = m.opts.explainBranches || open.size ? await explainWithInputs(m, sources, files, m.opts.explainBranches ? undefined : new Set(open.keys())) : undefined
  if (evidence)
    for (const [node, i] of open) {
      const claim = checkedPair(sites[i]![1], evidence.get(node))
      if (claim) {
        const result = emptyResults()
        result.proved.push(claim)
        result.coveredRuleIds.add("ts/unreachable-or-assertion-fail")
        completed[i] = result
      }
    }
  groupImportIssues(completed, sites)
  for (const result of completed) {
    if (!result) continue
    out.findings.push(...result.findings)
    out.proved.push(...result.proved)
    out.trustBoundary.push(...result.trustBoundary)
    for (const rule of result.coveredRuleIds) out.coveredRuleIds.add(rule)
  }
  for (const [node, reason] of m.classGaps) {
    const location = locate(node, files)
    if (location)
      out.trustBoundary.push({
        surface: `auto-proof:class@${location.location}:${location.column}`,
        reason,
        mitigation: "Analyze the missing class initialization, alias, or member transition.",
      })
  }
  if (m.opts.signal?.aborted)
    out.trustBoundary.push({
      surface: "auto-proof:cancelled",
      reason: "Auto-proof was cancelled before all obligations ran.",
      mitigation: "Run the analysis again without cancellation.",
    })
  return m.opts.explainBranches && evidence ? { ...out, branches: [...evidence.values()].flat() } : out
}

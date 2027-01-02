// Optional audit evidence. A satisfiable induction step or opaque call is
// insufficient to exhibit an execution. Require a concrete prefix and replay
// the model against the original guards, including their domain constraints.
import { importPremises } from "./float-input-library"
import type { TsNode, TsSourceFile } from "../ast-utils"
import { factsOf } from "./float-loop"
import { importReason } from "./float-imports"
import type { FloatModel, Obligation } from "./float-model"
import { decideFloat, witnessText } from "./float-solver"
import { not } from "./float-terms"
import type { BranchEvidence } from "./types"

type Site = Pick<BranchEvidence, "location" | "column" | "condition">

const checkArm = async (m: FloatModel, site: Site, paths: readonly Obligation[], arm: "then" | "else", gap: string | undefined): Promise<BranchEvidence> => {
  const digests = new Set<string>()
  const base = { ...site, arm }
  let reason = gap
  let feasible = false
  let checked = false
  for (const o of paths) {
    // Exact paths come first. Once an abstract predecessor is feasible,
    // further widened states can neither prove absence nor supply a replay.
    if (!o.state.concrete && feasible) break
    const incomplete = o.state.gaps.values().next().value ?? o.why
    if (incomplete !== undefined || !o.bad) {
      reason ??= incomplete ?? "missing lowered guard"
      continue
    }
    const guard = arm === "then" ? o.bad : not(o.bad)
    const facts = factsOf(o.state, undefined, [guard])
    const decision = await decideFloat(m.opts, o.code, facts, guard, o.state.concrete ? "witness" : "universal")
    if (decision.digest) digests.add(decision.digest)
    if (decision.status === "sat" && o.state.concrete && !o.state.unresolvedImports) {
      const values = witnessText(decision.witness)
      const premises = importPremises(m, o.state)
      return {
        ...base,
        status: "reachable",
        ...(premises ? { premises } : {}),
        level: decision.level ?? "static-ir-proved",
        witness: [...(values ? [values] : []), ...o.state.notes.filter((n) => !premises?.includes(n))],
        queryDigests: decision.digest ? [decision.digest] : [],
      }
    }
    if (decision.status === "unsat") {
      checked = true
      continue
    }
    feasible ||= decision.status === "sat"
    reason ??= decision.reason ?? "path feasible only in an abstract state"
  }
  if (reason || !checked) {
    const prior = paths.find((o) => o.state.unresolvedImports)
    return { ...base, status: "inconclusive", reason: (prior ? importReason(prior.state, reason) : reason) ?? "no complete predecessor", abstractFeasible: feasible }
  }
  return { ...base, status: "unreachable", level: digests.size ? "smt-proved" : "static-ir-proved", queryDigests: [...digests] }
}

export const auditBranchSites = async (m: FloatModel, files: ReadonlyMap<TsSourceFile, string>, open?: ReadonlySet<TsNode>) => {
  const evidence = new Map<TsNode, BranchEvidence[]>()
  const requested = m.opts.explainBranches
  if (!requested && !open?.size) return evidence
  const sites = new Map<TsNode, { site: Site; paths: Obligation[] }>()
  for (const o of m.obligations) {
    if (!o.branchGuard) continue
    const sf = o.node.getSourceFile()
    const file = files.get(sf)
    if (!file) continue
    const pos = sf.getLineAndCharacterOfPosition(o.node.getStart(sf))
    const location = file + ":" + (pos.line + 1)
    if (requested !== true && !requested?.has(location) && !open?.has(o.node)) continue
    const group = sites.get(o.node) ?? { site: { location, column: pos.character + 1, condition: o.node.getText(sf) }, paths: [] }
    group.paths.push(o)
    sites.set(o.node, group)
  }
  for (const [node, { site, paths }] of sites) {
    if (m.opts.signal?.aborted) break
    let gap = m.incompleteSites.has(node) ? (paths.find((o) => o.why)?.why ?? "incomplete predecessor coverage") : undefined
    for (let n: TsNode | undefined = node; n; n = n.parent) if (m.ts.isClassLike(n)) gap ??= m.classGaps.get(n)
    paths.sort((a, b) => Number(b.state.concrete) - Number(a.state.concrete))
    const pair: BranchEvidence[] = []
    for (const arm of ["then", "else"] as const) pair.push(await checkArm(m, site, paths, arm, gap))
    evidence.set(node, pair)
  }
  return evidence
}

export const auditBranches = async (m: FloatModel, files: ReadonlyMap<TsSourceFile, string>): Promise<BranchEvidence[]> => [...(await auditBranchSites(m, files)).values()].flat()

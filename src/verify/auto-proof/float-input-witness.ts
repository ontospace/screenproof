import type { ReceiptClaim } from "../../receipt"
import type { TsNode, TsSourceFile } from "../ast-utils"
import { withTrialLibrary } from "./float-input-library"
import { libraryTrials } from "./float-library-trials"
import { inputTrials } from "./float-input-trials"
import { symbolCell, type FloatModel, type Fn, type Obligation } from "./float-model"
import { directEntry } from "./float-functions"
import { lowerReplay, type ReplayEntry } from "./float-program"
import { auditBranchSites } from "./float-reachability"
import type { BranchEvidence } from "./types"

const ruleId = "ts/unreachable-or-assertion-fail"

/** A gap at an unvisited guard asks whether the two arms can execute.
 * A single reached arm leaves the other side open. No evidence about
 * another obligation, even at this source position, transfers here. */
export const openGuard = (paths: readonly Obligation[]) =>
  // A complete sibling can share the same guard with a predecessor
  // blocked by an import. Both still ask the same existential question.
  paths.some((o) => !o.unreachable || o.state.unresolvedImports !== undefined) &&
  paths.every(
    (o) => o.branchGuard && o.node === paths[0]!.node && o.code === ruleId && o.unreachable === paths[0]!.unreachable && (o.unreachable ? o.bad !== undefined : o.why !== undefined)
  )
export const checkedPair = (paths: readonly Obligation[], pair?: readonly BranchEvidence[]): ReceiptClaim | undefined => {
  if (!pair?.length || !openGuard(paths)) return
  const [yes, no] = pair
  if (yes?.status !== "reachable" || no?.status !== "reachable" || yes.arm !== "then" || no.arm !== "else" || !yes.witness.length || !no.witness.length) return
  const premises = [...new Set([...(yes.premises ?? []), ...(no.premises ?? [])])]
  return {
    ruleId,
    subject: yes.location,
    property: `Both arms of \`${yes.condition}\` are reachable at column ${yes.column}.` + (premises.length ? " " + premises.join(" ") : ""),
    level: yes.level === "smt-proved" && no.level === "smt-proved" ? "smt-proved" : "static-ir-proved",
    detail: [yes, no].map((arm) => `${arm.arm} via ${[...arm.witness, ...arm.queryDigests].join(", ")}`).join(". "),
  }
}

// A search starts only at a live, exported callable with a legal argument
// list. In particular, calling an internal helper directly would circumvent
// any validation done by its caller.
const entries = async (m: FloatModel, file: TsSourceFile) => {
  const { ts, prog } = m
  const { checker } = prog
  const module = await checker.getSymbolAtLocation(file)
  const roots = new Map<Fn, { name: string; cell: string }>()
  if (!module) return roots
  for (const exp of await checker.getExportsOfModule(module)) {
    const decl = (exp.flags & ts.SymbolFlags.Alias ? await checker.getAliasedSymbol(exp) : exp).valueDeclaration
    if (!decl || (!ts.isFunctionDeclaration(decl) && !ts.isVariableDeclaration(decl)) || !decl.name || !ts.isIdentifier(decl.name)) continue
    const fn = ts.isFunctionDeclaration(decl) ? decl : decl.initializer
    if (!fn || !(ts.isFunctionDeclaration(fn) || ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || !fn.body) continue
    if (fn.asteriskToken || ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async) continue
    const cell = await symbolCell(m, decl.name)
    if (cell) roots.set(fn, { name: exp.name, cell })
  }
  return roots
}

const reachable = (m: FloatModel, fn: Fn): Set<Fn> => {
  const result = new Set([fn])
  for (const item of result) {
    for (const child of m.callEdges.get(item) ?? []) result.add(child)
    for (const child of m.callbacks.get(item) ?? []) result.add(child)
  }
  return result
}

/** A concrete path proves existence only. The symbolic analysis has already
 * checked both arms. Keep every open arm without a checked input, including
 * cutoffs and unsupported execution, and never infer absence from the search. */
export const explainWithInputs = async (m: FloatModel, sources: readonly TsSourceFile[], files: ReadonlyMap<TsSourceFile, string>, open?: ReadonlySet<TsNode>) => {
  const audit = await auditBranchSites(m, files, open)
  const missing = new Set<TsNode>()
  for (const [node, pair] of audit) if (pair.some((item) => item.status === "inconclusive")) missing.add(node)
  if (!missing.size || m.opts.signal?.aborted) return audit
  const owners = new Map<Fn, Set<TsNode>>()
  for (const o of m.obligations) {
    if (!o.branchGuard || !o.frame || !missing.has(o.node)) continue
    const nodes = owners.get(o.frame) ?? new Set()
    nodes.add(o.node)
    owners.set(o.frame, nodes)
  }
  for (const file of files.keys())
    for (const [fn, { name, cell }] of await entries(m, file)) {
      const possible = new Set([...reachable(m, fn)].flatMap((f) => [...(owners.get(f) ?? [])]).filter((n) => missing.has(n)))
      const targets = new Set([...possible].map((n) => audit.get(n)![0]!.location))
      if (!targets.size) continue
      const opts = { ...m.opts, explainBranches: targets, enabledRuleIds: new Set([ruleId]) }
      for (const trials of [inputTrials(m, fn, name), ...libraryTrials(m, fn, name, sources)]) {
        if (![...possible].some((n) => missing.has(n))) break
        let retained: ReplayEntry["retained"]
        for await (const trial of trials) {
          if (m.opts.signal?.aborted) return audit
          const { call } = trial
          let ready = false
          const options = trial.library ? withTrialLibrary(opts, trial.library) : opts
          const issue = new Set<string>()
          let eligible = true
          let prior: import("./float-model").FlowState | undefined
          const entry: ReplayEntry = {
            fn,
            async prepare(replay, s) {
              const live = s.cells.get(cell)
              if (prior || !directEntry(m.ts, live, fn) || s.unresolvedImports || s.gaps.has("module initialization throws on every modeled path")) eligible = false
              prior = s
              for (const gap of s.gaps) issue.add(gap)
              if (!directEntry(m.ts, live, fn) || s.gaps.size || !s.concrete || s.effects) {
                s.gaps.add("the selected export is unavailable at startup")
                return
              }
              const args = await trial.prepare(replay, s)
              if (!args) {
                s.gaps.add("the trial does not bind the declared input")
                return
              }
              ready = true
              replay.compareInput = trial.observe
              s.notes.push(call)
              return args
            },
          }
          let model = await lowerReplay(m.prog, sources, options, { ...entry, retained })
          if (!ready && !retained && trial.library === "xlsx" && eligible && prior && issue.size && !m.opts.signal?.aborted) {
            retained = { prior, reason: (model.exhausted ? "startup budget exhausted; " : "") + [...issue][0] }
            model = await lowerReplay(m.prog, sources, options, { ...entry, retained })
          }
          if (!ready) break
          trial.expand?.(model)
          for (const [node, pair] of await auditBranchSites(model, files)) {
            if (!missing.has(node)) continue
            const result = audit.get(node)!
            for (const item of pair) {
              if (item.status !== "reachable" || !item.witness.includes(call)) continue
              const index = result.findIndex((arm) => arm.arm === item.arm && arm.status === "inconclusive")
              if (index !== -1) result[index] = item
            }
            if (result.every((arm) => arm.status !== "inconclusive")) missing.delete(node)
          }
          if (![...possible].some((n) => missing.has(n))) break
        }
      }
    }
  return audit
}

export const branchPremises = (evidence: Map<TsNode, BranchEvidence[]> | undefined) => {
  const affected = Array.from(evidence?.values() ?? []).flat()
  return affected.flatMap((item) =>
    item.status === "reachable" && item.premises
      ? [
          {
            surface: "auto-proof:branch-premise@" + item.location + ":" + item.column + " " + item.arm,
            reason: item.premises.join(" "),
            mitigation: "Check these exported calls with your installed runtime modules.",
          },
        ]
      : []
  )
}

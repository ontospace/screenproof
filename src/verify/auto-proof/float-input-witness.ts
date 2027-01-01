import type { ReceiptClaim } from "../../receipt"
import type { TsNode, TsSourceFile } from "../ast-utils"
import { parameters } from "./float-functions"
import { TextInputs } from "./float-input-search"
import { symbolCell, textValue, type FloatModel, type Fn, type Obligation } from "./float-model"
import { lowerReplay } from "./float-program"
import { auditBranchSites } from "./float-reachability"
import type { BranchEvidence } from "./types"

const ruleId = "ts/unreachable-or-assertion-fail"

/** A gap at an unvisited guard asks whether the two arms can execute.
 * A single reached arm leaves the other side open. No evidence about
 * another obligation, even at this source position, transfers here. */
export const checkedPair = (paths: readonly Obligation[], pair?: readonly BranchEvidence[]): ReceiptClaim | undefined => {
  if (!pair?.length || !paths.length || !paths.every((o) => o.branchGuard && o.node === paths[0]!.node && !o.unreachable && o.code === ruleId && o.why !== undefined)) return
  const [yes, no] = pair
  if (yes?.status !== "reachable" || no?.status !== "reachable" || yes.arm !== "then" || no.arm !== "else" || !yes.witness.length || !no.witness.length) return
  return {
    ruleId,
    subject: yes.location,
    property: `Both arms of \`${yes.condition}\` are reachable at column ${yes.column}.`,
    level: yes.level === "smt-proved" || no.level === "smt-proved" ? "smt-proved" : "static-ir-proved",
    detail: [yes, no].map((arm) => `${arm.arm} via ${[...arm.witness, ...arm.queryDigests].join(", ")}`).join(". "),
  }
}

// A search starts only at a live, exported callable with a legal argument
// list. In particular, calling an internal helper directly would circumvent
// any validation done by its caller.
const entries = (m: FloatModel, file: TsSourceFile) => {
  const { ts, prog } = m
  const { checker } = prog
  const module = checker.getSymbolAtLocation(file)
  const roots = new Map<Fn, { name: string; cell: string }>()
  if (!module) return roots
  for (const exp of checker.getExportsOfModule(module)) {
    const decl = (exp.flags & ts.SymbolFlags.Alias ? checker.getAliasedSymbol(exp) : exp).valueDeclaration
    if (!decl || (!ts.isFunctionDeclaration(decl) && !ts.isVariableDeclaration(decl)) || !decl.name || !ts.isIdentifier(decl.name)) continue
    const fn = ts.isFunctionDeclaration(decl) ? decl : decl.initializer
    if (!fn || !(ts.isFunctionDeclaration(fn) || ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || !fn.body) continue
    if (fn.asteriskToken || ts.getCombinedModifierFlags(fn) & ts.ModifierFlags.Async) continue
    const [head, ...rest] = parameters(ts, fn)
    if (!head || head.dotDotDotToken || rest.some((p) => !p.initializer && !p.questionToken && !p.dotDotDotToken)) continue
    if (!checker.isTypeAssignableTo(checker.getStringType(), checker.getTypeAtLocation(head))) continue
    const cell = symbolCell(m, decl.name)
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
export const explainWithInputs = async (m: FloatModel, sources: readonly TsSourceFile[], files: ReadonlyMap<TsSourceFile, string>) => {
  const audit = await auditBranchSites(m, files)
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
    for (const [fn, { name, cell }] of entries(m, file)) {
      const possible = new Set([...reachable(m, fn)].flatMap((f) => [...(owners.get(f) ?? [])]).filter((n) => missing.has(n)))
      const targets = new Set([...possible].map((n) => audit.get(n)![0]!.location))
      if (!targets.size) continue
      const opts = { ...m.opts, explainBranches: targets, enabledRuleIds: new Set([ruleId]) }
      const search = new TextInputs()
      for (const input of search.cases) {
        if (m.opts.signal?.aborted) return audit
        const feedback = search.trace(input)
        const call = name + "(" + JSON.stringify(input) + ")"
        let ready = false
        const model = lowerReplay(m.prog, sources, opts, {
          fn,
          prepare(replay, s) {
            const live = s.cells.get(cell)
            if (live?.kind !== "fn" || live.fn !== fn || live.binding || s.gaps.size || !s.concrete || s.effects) {
              s.gaps.add("the selected export is unavailable at startup")
              return []
            }
            ready = true
            replay.compareInput = feedback.observe
            s.notes.push(call)
            return [textValue(input)]
          },
        })
        if (!ready) break
        feedback.expand(model)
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
  return audit
}

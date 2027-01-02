import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import type { ReferenceTagSite } from "./reference-invariants"
import { referenceTagProvenance } from "./reference-provenance"
import { variable, field, type Snapshot } from "./reference-shapes"
import type { IrStmt, IrExpr } from "./types"

export interface LoopTags {
  readonly sites: readonly ReferenceTagSite[]
  readonly invariants: IrExpr[]
  readonly afterShape: number
  readonly metadataCount: number
  readonly inFrame: boolean
}

// Identity can be observed after a loop. Decide which inferred hypotheses
// to generate only after lowering the complete body and all its contracts.
export const finishLoopFrames = (loops: readonly LoopTags[], body: readonly IrStmt[], entry: readonly Snapshot[], dynamicTags: ReadonlySet<string>, valueMaps: boolean) => {
  if (!loops.length) return false
  if (valueMaps && loops.every((loop) => loop.inFrame)) {
    // The primitive map edits still update each live view under its
    // symbolic alias test. No comparison, key enumeration or separation
    // proof needs the provenance of a fresh record. Let the loop range
    // over arbitrary shadow IDs. Keep all payload and source invariants.
    for (const loop of loops) loop.invariants.splice(0, loop.metadataCount)
    return true
  }
  const tags = loops.flatMap((loop) => loop.sites.map((site) => site.tag))
  if (!tags.length) return false
  const classify = referenceTagProvenance(body, entry, tags, dynamicTags)
  for (const loop of loops) {
    const conditions = loop.sites.flatMap((site) => {
      const property = classify(site.tag)
      return property ? [site.constrain(property)] : []
    })
    loop.invariants.splice(loop.afterShape, 0, ...conditions)
  }
  return false
}

// A Map write can update one field of each aliased record. Retain the
// remainder of that record through loop havoc by checking a frame
// equation against a fresh loop-entry snapshot on every actual back edge.
export const loopRecordFrames = (stmts: readonly IrStmt[], scope: Iterable<Snapshot>, fresh: () => string, before: IrStmt[], checks: IrExpr[]) => {
  const copies = new Map<string, IrExpr>(),
    writes = new Map<string, IrExpr[]>()
  visitStatements(stmts, (s) => {
    if (s.kind === "varDecl" && !s.mutable && s.init) copies.set(s.name, s.init)
    if (s.kind === "assign") {
      const list = writes.get(s.target) ?? []
      list.push(s.value)
      writes.set(s.target, list)
    }
  })
  for (const ref of scope) {
    const x = ref.value
    if (ref.ready || x.kind !== "var" || ref.shape.option || ref.shape.form.kind !== "record") continue
    const assignments = writes.get(x.name)
    if (!assignments) continue
    const fields = new Set<string>()
    const update = assignments.every((e) => {
      const value = e.kind === "var" ? copies.get(e.name) : e
      if (value?.kind !== "recordUpdate" || value.base.kind !== "var" || value.base.name !== x.name) return false
      for (const f of value.updates) fields.add(f.name)
      return true
    })
    if (!update || !fields.size) continue
    const name = fresh()
    before.push({ kind: "ghost", declare: true, name, expr: x })
    const right: IrExpr = { kind: "recordUpdate", base: variable(name), updates: [...fields].map((name) => ({ name, value: field(x, name) })) }
    checks.push({ kind: "binop", op: "==", snapshotEquality: true, left: x, right })
  }
}

// Inspect the lowered checks too. An incompatible payload, for example,
// can require a disjointness proof after the last source read.
export const loopObservers = (stmts: readonly IrStmt[]) => {
  const names = new Set<string>()
  for (const expr of collectExprsFromStmts(stmts))
    visitDistinctExpressions(expr, (e) => {
      if (e.kind === "var") names.add(e.name)
    })
  return (ref: Snapshot) => ref.value.kind !== "var" || ref.metadata.kind !== "var" || names.has(ref.value.name) || names.has(ref.metadata.name)
}

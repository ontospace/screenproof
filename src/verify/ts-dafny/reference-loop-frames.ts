import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import { variable, field, type Snapshot } from "./reference-shapes"
import type { IrStmt, IrExpr } from "./types"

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

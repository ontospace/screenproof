import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import type { IrExpr, IrFunction, IrStmt } from "./types"

export const collectAssignments = (stmts: readonly IrStmt[]) => {
  const writes: Extract<IrStmt, { kind: "assign" }>[] = []
  visitStatements(stmts, (s) => {
    if (s.kind === "assign") writes.push(s)
  })
  return writes
}

// A write through an alias is propagated to every view which can still be
// observed. In a straight-line or branching body, textual order bounds all
// later uses. Keep every parameter, post-state observer, loop and unknown
// binding. An alias kept under another name receives its own update.
export const referenceLastUse = (fn: IrFunction) => {
  const writes = new WeakMap<IrStmt, number>()
  const locals = new Set<string>()
  const retained = new Set(fn.params.map((p) => p.name))
  const uses = new Map<string, number>()
  let disabled = !fn.expandedCalls?.length
  let at = 0
  const observe = (e: IrExpr) =>
    visitDistinctExpressions(e, (part) => {
      if (part.kind === "var") uses.set(part.name, at)
      if (part.kind === "raw") disabled = true
    })
  visitStatements(fn.body, (s) => {
    at++
    if (s.kind === "while" || s.kind === "ghost") disabled = true
    else if (s.kind === "varDecl") {
      if (locals.has(s.name)) retained.add(s.name)
      locals.add(s.name)
    }
    if (s.kind === "assign") {
      writes.set(s, at)
      uses.set(s.target, at)
      if (s.referenceTarget) observe(s.referenceTarget)
    }
    if (s.kind === "block") {
      for (const name of s.frame?.args ?? []) retained.add(name)
    } else if (s.kind === "if") observe(s.cond)
    else if (s.kind !== "while") for (const e of collectExprsFromStmts([s])) observe(e)
  })
  at++
  for (const e of fn.ensures) observe(e)
  return (s: IrStmt, name: string) => !disabled && locals.has(name) && !retained.has(name) && (uses.get(name) ?? 0) < (writes.get(s) ?? 0)
}

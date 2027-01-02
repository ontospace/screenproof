import { visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import type { IrExpr, IrFunction, IrStmt } from "./types"

export const collectAssignments = (stmts: readonly IrStmt[]) => {
  const writes: Extract<IrStmt, { kind: "assign" }>[] = []
  visitStatements(stmts, (s) => {
    if (s.kind === "assign") writes.push(s)
  })
  return writes
}

// A generated element check on a copy of a loop-carried binding
// suggests preserving its input type at the loop head. The stronger
// predicate must be proved on entry and on every back edge.
export const checkedInputViews = (stmts: readonly IrStmt[]) => {
  const sources = new Map<string, string>(),
    targets = new Set<string>()
  visitStatements(stmts, (s) => {
    if (s.kind === "varDecl" && s.init?.kind === "var") sources.set(s.name, s.init.name)
    if (s.kind === "assert" && s.expr.kind === "quant" && s.expr.elementRefinement)
      visitDistinctExpressions(s.expr, (e) => {
        if (e.kind !== "var") return
        const original = sources.get(e.name)
        if (original) targets.add(original)
      })
  })
  return targets
}

interface Edges {
  readonly exit: ReadonlySet<string>
  readonly step: ReadonlySet<string>
}

const union = (left: Set<string>, right: ReadonlySet<string>) => {
  for (const name of right) left.add(name)
  return left
}

// Propagate writes to each observable view, retaining all parameters,
// frame arguments and ambiguous bindings. A whole local rebind kills
// its old view on that path. At a join the view is live if any successor
// needs it. Each alias gets an independent update of its own snapshot.
export const referenceLastUse = (fn: IrFunction) => {
  const observed = new WeakMap<IrStmt, Set<string>>()
  const locals = new Set<string>()
  const retained = new Set(fn.params.map((p) => p.name))
  let disabled = !fn.expandedCalls?.length
  visitStatements(fn.body, (s) => {
    if (s.kind === "ghost" || s.kind === "havoc") disabled = true
    if (s.kind === "varDecl") {
      if (locals.has(s.name)) retained.add(s.name)
      locals.add(s.name)
    }
    if (s.kind === "block") for (const name of s.frame?.args ?? []) retained.add(name)
  })
  const read = (live: Set<string>, e: IrExpr | undefined) => {
    if (!e) return
    visitDistinctExpressions(e, (part) => {
      if (part.kind === "var") live.add(part.name)
      if (part.kind === "raw") disabled = true
    })
  }
  for (const e of fn.ensures) read(retained, e)

  const walk = (body: readonly IrStmt[], after: ReadonlySet<string>, edges?: Edges): Set<string> => {
    let live = new Set(after)
    for (let i = body.length - 1; i >= 0; i--) {
      const s = body[i]!
      switch (s.kind) {
        case "return":
          live = new Set(retained)
          read(live, s.value)
          read(live, s.identity)
          break
        case "continue":
        case "break":
          if (!edges) disabled = true
          else live = new Set(s.kind === "break" ? edges.exit : edges.step)
          break
        case "block":
          live = walk(s.stmts, live, edges)
          break
        case "if":
          live = union(walk(s.thenBranch, live, edges), s.elseBranch ? walk(s.elseBranch, live, edges) : live)
          read(live, s.cond)
          break
        case "while": {
          // The loop head joins the false edge and every path returning
          // through the step. Each iteration adds names from a finite set.
          const head = new Set(live)
          for (const e of [s.cond, ...s.invariants, ...s.decreases]) read(head, e)
          let size: number
          do {
            size = head.size
            const step = s.step ? walk(s.step, head, { exit: live, step: head }) : head
            union(head, walk(s.body, step, { exit: live, step }))
          } while (size !== head.size)
          observed.set(s, union(observed.get(s) ?? new Set(), head))
          live = head
          break
        }
        case "varDecl":
          live.delete(s.name)
          read(live, s.init)
          break
        case "assign":
          if (s.mutatesReference || s.index || s.referenceTarget || s.collectionEdit) live.add(s.target)
          else live.delete(s.target)
          read(live, s.referenceTarget)
          read(live, s.index)
          read(live, s.value)
          if (s.mutatesReference) observed.set(s, union(observed.get(s) ?? new Set(), live))
          break
        case "expr":
        case "assert":
          read(live, s.expr)
          break
      }
    }
    return live
  }
  if (!disabled) walk(fn.body, retained)
  return (s: IrStmt, name: string) => !disabled && locals.has(name) && !retained.has(name) && observed.get(s)?.has(name) === false
}

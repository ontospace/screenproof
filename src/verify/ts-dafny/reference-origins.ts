// If all modeled writes target fresh allocations, the entry heap and its
// outgoing edges are unchanged. Local snapshots of entry paths share this fact.
import { bindScope, type Scope } from "./reference-expressions"
import { undefinedId, variable, type ReferenceShape, type Snapshot } from "./reference-shapes"
import type { IrExpr, IrStmt, IrType } from "./types"

interface Origins {
  readonly origin: (e: IrExpr, scope: Scope) => Snapshot["origin"]
  readonly shapeOf: (type: IrType) => ReferenceShape | undefined
  readonly typeOf: (e: IrExpr, scope: Scope) => IrType
}

export const writesOnlyFreshRoots = (stmts: readonly IrStmt[], entry: Scope, reassigned: ReadonlySet<string>, facts: Origins): boolean => {
  const verify = (list: readonly IrStmt[], initial: Scope): boolean => {
    let scope = initial
    for (const statement of list) {
      if (statement.kind === "varDecl") {
        const type = statement.type ?? (statement.init ? facts.typeOf(statement.init, scope) : { kind: "unknown" })
        const shape = facts.shapeOf(type)
        const origin = statement.init && !reassigned.has(statement.name) ? facts.origin(statement.init, scope) : undefined
        scope = bindScope(scope, statement.name, type, shape && origin ? { shape, origin, value: variable(statement.name), metadata: undefinedId } : undefined)
      } else if (statement.kind === "assign" && statement.mutatesReference !== undefined) {
        if (facts.origin(statement.referenceTarget ?? variable(statement.target), scope) !== "fresh") return false
      } else if (statement.kind === "assign" && statement.index !== undefined) {
        return false
      } else if (statement.kind === "if") {
        if (!verify(statement.thenBranch, scope) || !verify(statement.elseBranch ?? [], scope)) return false
      } else if (statement.kind === "while") {
        if (!verify(statement.body, scope) || !verify(statement.step ?? [], scope)) return false
      } else if (statement.kind === "block" && !verify(statement.stmts, scope)) {
        return false
      }
    }
    return true
  }
  return verify(stmts, entry)
}

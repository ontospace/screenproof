import { resolveTypeAlias } from "./lower-type-aliases"
import { functionExpressions, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import { pureBody } from "./reference-calls"
import type { IrExpr, IrFunction, IrType, IrTypeDecl } from "./types"

/** A total, unconditional result equality supplies a candidate function
 * definition for a scalar loop or switch. Dafny must prove the function
 * contracts and the by-method equivalence. */
const imperativeDefinition = (fn: IrFunction): IrExpr | undefined => {
  let imperative = false
  visitStatements(fn.body, (s) => {
    if (s.kind === "while" || s.kind === "block") imperative = true
  })
  if (!imperative) return undefined
  for (const clause of fn.ensures) {
    if (clause.kind !== "binop" || clause.op !== "==" || clause.left.kind !== "result") continue
    let closed = true
    visitDistinctExpressions(clause.right, (e) => {
      if (e.kind === "result" || e.kind === "old" || e.kind === "raw" || (e.kind === "call" && e.name === fn.dafnyName)) closed = false
    })
    if (closed) return clause.right
  }
  return undefined
}

/** A method call can stand alone in a Dafny assignment. Nested calls and
 * specifications require a value expression. For a scalar helper with a
 * pure body, share a single function definition between these contexts.
 * Preserve its preconditions, proof statements and postconditions. */
export const lowerExpressionMethods = (functions: readonly IrFunction[], fresh: (prefix: string) => string, decls: ReadonlyMap<string, IrTypeDecl> | undefined): IrFunction[] => {
  const byName = new Map(functions.map((fn) => [fn.dafnyName, fn]))
  const required = new Set<string>()
  const scalar = (t: IrType): boolean => {
    const base = resolveTypeAlias(t, decls)
    return base.kind === "prim" && base.name !== "unit"
  }
  const methods = (expr: IrExpr, visit: (name: string) => void) => {
    visitDistinctExpressions(expr, (e) => {
      if (e.kind === "call" && byName.get(e.name)?.isMethod) visit(e.name)
    })
  }
  for (const fn of functions) {
    const standalone = new Set<IrExpr>()
    if (fn.isMethod)
      visitStatements(fn.body, (statement) => {
        if (statement.kind === "varDecl" && statement.init) standalone.add(statement.init)
        if (statement.kind === "assign" || statement.kind === "return") {
          if (statement.value) standalone.add(statement.value)
        }
        if (statement.kind === "expr") standalone.add(statement.expr)
      })
    for (const expr of functionExpressions(fn)) {
      visitDistinctExpressions(expr, (e) => {
        if (e.kind === "call" && !standalone.has(e) && byName.get(e.name)?.isMethod) required.add(e.name)
      })
    }
  }
  for (const name of required) {
    const fn = byName.get(name)!
    // Mixed numeric operations retain their proof obligation. The order
    // compiler still has to type-check every operand before native proof.
    if (!fn.isPure && (!fn.trustNotes.length || fn.trustNotes.some((note) => note.kind !== "mixed-numeric"))) continue
    if (fn.hasReferenceModel || (fn.isRecursive && !fn.decreases.length) || fn.isExtern || fn.resultIdentity || fn.postStateOutputs?.length || fn.unresolvedCallParameters) continue
    if (!scalar(fn.returnType) || fn.params.some((p) => !scalar(p.type))) continue
    const definition = imperativeDefinition(fn)
    if (definition) {
      methods(definition, (callee) => required.add(callee))
      byName.set(name, { ...fn, byMethod: true, bodyExpr: definition })
      continue
    }
    let valid = true
    visitStatements(fn.body, (s) => {
      if ((s.kind === "assert" && s.errorMessage) || (s.kind === "varDecl" && s.mutable)) valid = false
    })
    for (const expr of functionExpressions(fn))
      visitDistinctExpressions(expr, (e) => {
        if (e.kind === "raw" || e.kind === "old" || (e.kind === "call" && e.arrayEdit)) valid = false
      })
    if (!valid) continue
    let remaining = 20_000
    const bodyExpr = pureBody(fn.body, fresh, () => --remaining >= 0)
    if (!bodyExpr) continue
    methods(bodyExpr, (callee) => required.add(callee))
    byName.set(name, { ...fn, isMethod: false, bodyExpr })
  }
  return functions.map((fn) => byName.get(fn.dafnyName)!)
}

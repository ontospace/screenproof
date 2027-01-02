import { resolveTypeAlias } from "./lower-type-aliases"
import { functionExpressions, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import { pureBody } from "./reference-calls"
import type { IrExpr, IrFunction, IrStmt, IrType, IrTypeDecl } from "./types"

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
  // A loop-based predicate can have a partial contract, leaving no total
  // function definition. Evaluate a direct condition once at its original
  // control-flow site. The method body and every precondition still check.
  const branchCalls = (statements: readonly IrStmt[]): IrStmt[] =>
    statements.flatMap((s): IrStmt[] => {
      if (s.kind === "block") return [{ ...s, stmts: branchCalls(s.stmts) }]
      if (s.kind === "while") return [{ ...s, body: branchCalls(s.body), ...(s.step ? { step: branchCalls(s.step) } : {}) }]
      if (s.kind !== "if") return [s]
      const branch = { ...s, thenBranch: branchCalls(s.thenBranch), ...(s.elseBranch ? { elseBranch: branchCalls(s.elseBranch) } : {}) }
      const fn = s.cond.kind === "call" && byName.get(s.cond.name)
      if (!fn || !fn.isMethod || fn.byMethod || fn.hasReferenceModel || fn.resultIdentity || fn.postStateOutputs?.length || fn.params.some((p) => !scalar(p.type))) return [branch]
      const t = resolveTypeAlias(fn.returnType, decls)
      if (t.kind !== "prim" || t.name !== "bool") return [branch]
      const name = fresh("spPredicate")
      return [
        { kind: "varDecl", name, type: t, mutable: false, init: s.cond },
        { ...branch, cond: { kind: "var", name } },
      ]
    })
  return functions.map((entry) => {
    const fn = byName.get(entry.dafnyName)!
    return fn.isMethod && required.size ? { ...fn, body: branchCalls(fn.body) } : fn
  })
}

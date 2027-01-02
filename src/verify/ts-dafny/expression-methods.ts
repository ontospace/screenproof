import { resolveTypeAlias } from "./lower-type-aliases"
import { functionExpressions, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import { pureBody } from "./reference-calls"
import type { IrExpr, IrFunction, IrStmt, IrType, IrTypeDecl } from "./types"
import { UTF16_RETURN_TYPES } from "./utf16-model"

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
  // An extracted return expression can still depend on a loop-based method
  // without a total function specification. Retain its source statements
  // instead, and propagate the method signature through its callers.
  const callers = new Map<string, Set<string>>()
  const queue = new Set<string>()
  for (const fn of byName.values()) {
    if (fn.isMethod && !fn.byMethod) queue.add(fn.dafnyName)
    if (fn.isMethod || !fn.bodyExpr || !fn.body.length) continue
    visitDistinctExpressions(fn.bodyExpr, (e) => {
      if (e.kind !== "call" || !byName.has(e.name)) return
      const parents = callers.get(e.name) ?? new Set<string>()
      parents.add(fn.dafnyName)
      callers.set(e.name, parents)
    })
  }
  for (const name of queue) {
    for (const caller of callers.get(name) ?? []) {
      const fn = byName.get(caller)!
      if (fn.isMethod) continue
      const { bodyExpr: _expression, ...statements } = fn
      byName.set(caller, { ...statements, isMethod: true })
      queue.add(caller)
    }
  }

  // Dafny methods are statements. Evaluate nested scalar calls under the
  // same branch condition as the source, respecting short-circuiting.
  const nested = (e: IrExpr, out: IrStmt[], standalone = false): IrExpr => {
    if (e.kind === "binop" && (e.op === "&&" || e.op === "||")) {
      const left = nested(e.left, out)
      const rightStmts: IrStmt[] = []
      const right = nested(e.right, rightStmts)
      if (!rightStmts.length) return { ...e, left, right }
      const name = fresh("spCondition")
      const local: IrExpr = { kind: "var", name }
      out.push(
        { kind: "varDecl", name, type: { kind: "prim", name: "bool" }, mutable: true, init: left },
        {
          kind: "if",
          cond: e.op === "&&" ? local : { kind: "unop", op: "!", expr: local },
          thenBranch: [...rightStmts, { kind: "assign", target: name, value: right }],
        }
      )
      return local
    }
    if (e.kind === "unop" && e.op === "!") return { ...e, expr: nested(e.expr, out) }
    if (e.kind !== "call") return e
    const fn = byName.get(e.name)
    // UTF-16 operations consume their operands eagerly. A method used to
    // compute an endpoint can sit inside an index conversion as well as
    // inside the string operation itself.
    if (
      fn
        ? fn.hasReferenceModel || fn.resultIdentity || fn.postStateOutputs?.length || !scalar(fn.returnType) || fn.params.some((p) => !scalar(p.type))
        : !Object.hasOwn(UTF16_RETURN_TYPES, e.name)
    )
      return e
    // Only scalar inputs cross this boundary. Bind earlier expressions
    // before later calls so that preconditions are checked in source order.
    const inputs = e.args.map((arg) => {
      const steps: IrStmt[] = []
      return { expr: nested(arg, steps), steps }
    })
    const args = inputs.map(({ expr, steps }, i) => {
      out.push(...steps)
      if (expr.kind === "var" || !inputs.slice(i + 1).some((arg) => arg.steps.length)) return expr
      const name = fresh("spArgument")
      out.push({ kind: "varDecl", name, init: expr, mutable: false })
      return { kind: "var" as const, name }
    })
    const call = { ...e, args }
    if (standalone || !fn?.isMethod || fn.byMethod) return call
    const type = resolveTypeAlias(fn.returnType, decls)
    const name = fresh(type.kind === "prim" && type.name === "bool" ? "spPredicate" : "spValue")
    out.push({ kind: "varDecl", name, type, mutable: false, init: call })
    return { kind: "var", name }
  }
  const branchCalls = (statements: readonly IrStmt[]): IrStmt[] =>
    statements.flatMap((s): IrStmt[] => {
      if (s.kind === "block") return [{ ...s, stmts: branchCalls(s.stmts) }]
      if (s.kind === "while") return [{ ...s, body: branchCalls(s.body), ...(s.step ? { step: branchCalls(s.step) } : {}) }]
      const out: IrStmt[] = []
      if (s.kind === "if") {
        const cond = nested(s.cond, out)
        out.push({ ...s, cond, thenBranch: branchCalls(s.thenBranch), ...(s.elseBranch ? { elseBranch: branchCalls(s.elseBranch) } : {}) })
      } else if (s.kind === "varDecl" && s.init) {
        const init = nested(s.init, out, true)
        out.push({ ...s, init })
      } else if ((s.kind === "return" && s.value && !s.identity) || (s.kind === "assign" && !s.index && !s.mutatesReference)) {
        const value = nested(s.value!, out, true)
        out.push({ ...s, value })
      } else out.push(s)
      return out
    })
  return functions.map((entry) => {
    const fn = byName.get(entry.dafnyName)!
    return fn.isMethod && required.size ? { ...fn, body: branchCalls(fn.body) } : fn
  })
}

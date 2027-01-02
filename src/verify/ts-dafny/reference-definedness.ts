// Dafny checks a declaration's ensures clauses before the method body. Expose
// selectors' domain conditions as earlier obligations, proved by that same body.
import { childrenOf } from "./ir-children"
import { binary, inBounds, intType, variant } from "./reference-shapes"
import type { IrExpr, IrStmt, IrType } from "./types"
import { assignedIn } from "./utf16-integers"

const not = (expr: IrExpr): IrExpr => ({ kind: "unop", op: "!", expr })
const onPath = (path: IrExpr, conditions: readonly IrExpr[]): IrExpr[] => conditions.map((cond) => binary("==>", path, cond))

// A shared nested write may affect one argument but leave a second entry
// snapshot unchanged. Prove that frame equation before any postcondition
// that calls a function whose domain was known on entry.
export const preservedSnapshots = (copies: ReadonlyMap<string, IrExpr>, body: readonly IrStmt[]): IrExpr[] => {
  if (!copies.size) return []
  const changed = assignedIn(body)
  return [...copies].flatMap(([observer, equality]) => (changed.has(observer) ? [] : [equality]))
}

type CallObligations = (call: Extract<IrExpr, { kind: "call" }>) => readonly IrExpr[]
export const callDefinedness = (expr: IrExpr, inspect: CallObligations): readonly IrExpr[] => definedness(expr, undefined, inspect)
export const referenceDefinedness = (expression: IrExpr, typeOf: (e: IrExpr) => IrType, resolve: (type: IrType) => IrType): readonly IrExpr[] =>
  definedness(expression, { typeOf, resolve })

const definedness = (expression: IrExpr, types?: { typeOf: (e: IrExpr) => IrType; resolve: (type: IrType) => IrType }, inspect?: CallObligations): readonly IrExpr[] => {
  const visit = (expr: IrExpr, locals: ReadonlyMap<string, IrType>): readonly IrExpr[] => {
    const type = (e: IrExpr): IrType => types?.resolve(e.kind === "var" ? (locals.get(e.name) ?? types.typeOf(e)) : types.typeOf(e)) ?? { kind: "unknown" }
    const child = (e: IrExpr) => visit(e, locals)
    const children = () => childrenOf(expr).flatMap(child)
    if (expr.kind === "call" && inspect) return [...children(), ...inspect(expr)]
    if (expr.kind === "old" && inspect) return child(expr.expr).map((inner) => ({ ...expr, expr: inner }))
    if (expr.kind === "field" && expr.field === "value" && type(expr.target).kind === "option") {
      return [...child(expr.target), variant(expr.target, "Some")]
    }
    if (expr.kind === "index") {
      const target = type(expr.target)
      if (target.kind === "seq" || (target.kind === "prim" && target.name === "string")) {
        return [...children(), inBounds(expr.target, expr.index)]
      }
      if (target.kind === "map") return [...children(), binary("in", expr.index, expr.target)]
    }
    if (expr.kind === "binop") {
      if (expr.op === "&&" || expr.op === "==>" || expr.op === "||") {
        const needed = expr.op === "||" ? not(expr.left) : expr.left
        return [...child(expr.left), ...onPath(needed, child(expr.right))]
      }
    }
    if (expr.kind === "ternary") {
      return [...child(expr.cond), ...onPath(expr.cond, child(expr.thenExpr)), ...onPath(not(expr.cond), child(expr.elseExpr))]
    }
    if (expr.kind === "quant") {
      // A generated element refinement quantifies under its own domain
      // guard. Its selectors are checked by Dafny in the original clause.
      // Do not emit a second forall for each access under that same guard.
      if (expr.elementRefinement && types) return []
      const scope = new Map(locals)
      for (const binding of expr.vars) scope.set(binding.name, binding.type ?? { kind: "unknown" })
      return visit(expr.body, scope).map((body) => ({ ...expr, quantifier: "forall", body }))
    }
    if (expr.kind === "let") {
      const bodyChecks = visit(expr.body, new Map(locals).set(expr.name, expr.bindingType ?? type(expr.value)))
      return [...child(expr.value), ...bodyChecks.map((body) => ({ ...expr, body }))]
    }
    if (expr.kind === "seqInit") {
      const scope = new Map(locals).set(expr.name, intType)
      const checks = [...visit(expr.guard, scope), ...onPath(expr.guard, visit(expr.body, scope))]
      return [...child(expr.len), ...checks.map((body): IrExpr => ({ kind: "quant", quantifier: "forall", vars: [{ name: expr.name, type: intType }], body }))]
    }
    if (expr.kind === "mapInit") {
      const scope = new Map(locals).set(expr.name, expr.keyType)
      const key: IrExpr = { kind: "var", name: expr.name }
      const checks = onPath(binary("in", key, expr.target), visit(expr.body, scope))
      return [...child(expr.target), ...checks.map((body): IrExpr => ({ kind: "quant", quantifier: "forall", vars: [{ name: expr.name, type: expr.keyType }], body }))]
    }
    return children()
  }
  return visit(expression, new Map())
}

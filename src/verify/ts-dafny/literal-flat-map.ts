import { substExprDeep } from "./lower-soundness-helpers"
import type { IrExpr, IrFunction, IrStmt } from "./types"

/** A pure mapper that returns a literal list of primitive values. */
export interface FlatMapProjection {
  readonly parameter: string
  readonly outputs: readonly IrExpr[]
}

const literal = (e: IrExpr): boolean =>
  e.kind === "int" || e.kind === "real" || e.kind === "string" || e.kind === "bool" || (e.kind === "unop" && e.op === "-" && (e.expr.kind === "int" || e.expr.kind === "real"))

/** Expand a finite traversal into the original mapper expressions, in
 * encounter order. A newly allocated dense literal cannot have changed
 * between its initializer and the immediately following direct call.
 * Any intervening statement, alias, or computed element keeps the general
 * recursive lowering. Source replay retains the original traversal.
 * Arithmetic is still translated by the Number compiler and proved. */
export const specializeLiteralFlatMaps = (fn: IrFunction, projections: WeakMap<IrExpr, FlatMapProjection>): IrFunction => {
  const expand = (call: IrExpr, previous?: IrStmt): IrExpr => {
    const projection = projections.get(call)
    if (!projection || call.kind !== "call") return call
    const source = call.args[0]
    const values = source?.kind === "var" && previous?.kind === "varDecl" && previous.name === source.name ? previous.init : source
    if (values?.kind !== "seq" || !values.elems.every(literal)) return call
    const elems = values.elems.flatMap((value) => {
      const bindings = new Map([[projection.parameter, value]])
      return projection.outputs.map((output) => substExprDeep(output, bindings))
    })
    return { kind: "seq", elems }
  }
  const body = fn.body.map((stmt, i): IrStmt => {
    if (stmt.kind === "return" && stmt.value && projections.has(stmt.value)) return { ...stmt, value: expand(stmt.value, fn.body[i - 1]) }
    if (stmt.kind === "varDecl" && stmt.init && projections.has(stmt.init)) return { ...stmt, init: expand(stmt.init, fn.body[i - 1]) }
    return stmt
  })
  if (body.every((s, i) => s === fn.body[i]) && (!fn.bodyExpr || !projections.has(fn.bodyExpr))) return fn
  const bodyExpr = fn.bodyExpr && expand(fn.bodyExpr)
  const last = body.at(-1)
  const output = bodyExpr ?? (last?.kind === "return" && body.slice(0, -1).every((stmt) => stmt.kind === "varDecl") ? last.value : undefined)
  // Postcondition indexing must be well-defined even for an arbitrary
  // result satisfying earlier clauses. Prove the output size from the
  // expanded traversal as an extra obligation before checking user clauses.
  const ensures = [...fn.ensures]
  if (output?.kind === "seq" && fn.returnType.kind === "seq" && fn.ensuresText?.length) {
    ensures.unshift({ kind: "binop", op: "==", left: { kind: "len", target: { kind: "result" } }, right: { kind: "int", value: output.elems.length } })
  }
  return { ...fn, body, ensures, ...(bodyExpr ? { bodyExpr } : {}) }
}

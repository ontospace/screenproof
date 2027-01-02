import { childrenOf } from "./ir-children"
import type { ExprLowerCtx } from "./lower-expr"
import { collectLiteralUnionRequires } from "./lower-stmt-decls"
import { functionExpressions, visitStatements } from "./reference-call-ir"
import { observesKeyOrder } from "./reference-key-order"
import type { IrExpr, IrFunction, IrParam, IrTypeDecl } from "./types"

type RecordShape = Extract<IrTypeDecl, { kind: "record" }>
interface Observation {
  readonly declaration: RecordShape
  readonly fields: Set<string>
}

/** A direct field is a projection. Passing the record itself to another
 * expression, storing it, or rebinding it keeps the original carrier. */
const fieldReads = (fn: IrFunction, declarations: ReadonlyMap<string, IrTypeDecl>): Map<string, Observation> => {
  const reads = new Map<string, Observation>()
  for (const p of fn.params) {
    const decl = p.type.kind === "named" && declarations.get(p.type.name)
    if (decl && decl.kind === "record" && !decl.typeParams.length && decl.fields.some((f) => f.optional)) reads.set(p.name, { declaration: decl, fields: new Set() })
  }
  if (!reads.size) return reads
  visitStatements(fn.body, (s) => {
    if (s.kind === "assign") {
      if (s.mutatesReference) reads.clear()
      else reads.delete(s.target)
    }
    if (s.kind === "havoc") reads.delete(s.target)
    if (s.kind === "varDecl" || s.kind === "ghost") reads.delete(s.name)
  })
  const seen = new Set<IrExpr>()
  const observe = (expr: IrExpr): void => {
    if (!reads.size || seen.has(expr)) return
    seen.add(expr)
    if (expr.kind === "raw") {
      reads.clear()
      return
    }
    if (expr.kind === "field" && expr.target.kind === "var") {
      reads.get(expr.target.name)?.fields.add(expr.ownKey ?? expr.field)
      return
    }
    if (expr.kind === "var") reads.delete(expr.name)
    if (expr.kind === "quant") for (const v of expr.vars) reads.delete(v.name)
    if (expr.kind === "let" || expr.kind === "seqInit" || expr.kind === "mapInit") reads.delete(expr.name)
    for (const child of childrenOf(expr)) observe(child)
  }
  for (const expr of functionExpressions(fn)) observe(expr)
  return reads
}

/** Only an entry point with no callers can change its verification ABI.
 * An unread optional field can be omitted from any input. Conversely every
 * projected input extends to the declared type by leaving that field absent.
 * Keep the source function intact for feasibility checks and replay. */
export const projectKeyInputs = async (fn: IrFunction, ctx: ExprLowerCtx, generated: number | undefined, fresh: (prefix: string) => string): Promise<IrFunction> => {
  const env = ctx.typeEnv
  if (!env || !fn.hasContracts || fn.isRecursive || fn.unresolvedCallParameters || generated === undefined || !observesKeyOrder(fn)) return fn
  if (fn.requires.length !== generated + (fn.requiresText?.length ?? 0)) return fn
  const userRequires = fn.requires.slice(generated)
  const reads = fieldReads({ ...fn, requires: userRequires }, env.decls)
  if (!reads.size) return fn
  const project = (p: IrParam): IrParam => {
    const entry = reads.get(p.name)
    if (!entry?.fields.size) return p
    const { fields, declaration } = entry
    const ignored = new Set(declaration.fields.filter((f) => f.optional && !fields.has(f.name)).map((f) => f.name))
    if (!ignored.size) return p
    const retained = declaration.fields.filter((f) => !ignored.has(f.ownKey ?? f.name))
    const name = fresh("spKeyInput")
    env.decls.set(name, { kind: "record", name, typeParams: [], fields: retained })
    return { ...p, type: { kind: "named", name } }
  }
  const params = fn.params.map(project)
  if (params.every((p, i) => p === fn.params[i])) return fn
  return { ...fn, params, requires: [...(await collectLiteralUnionRequires(params, env, fresh)), ...userRequires] }
}

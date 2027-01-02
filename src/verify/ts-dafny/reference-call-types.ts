import { mapAsync } from "../../lang/ts/async"
import { resolveTypeAlias, substituteType, typeBindings } from "./lower-type-aliases"
import { typeKey } from "./lower-type-shapes"
import { functionExpressions, mapOperands } from "./reference-call-ir"
import { childrenOf } from "./ir-children"
import type { IrExpr, IrFunction, IrStmt, IrType, IrTypeDecl } from "./types"

/** A generic payload can remain abstract across a pure key projection. An
 * indexed read, an escaping alias or a call that might inspect the values
 * still requires the concrete reference shape. Examine every use, including
 * preconditions and nested operations, before instantiating the frame. */
export const opaqueKeyProjection = (fn: IrFunction): boolean => {
  if (!fn.isPure || !fn.params.length) return false
  const inputs = new Set<string>()
  for (const { name, type } of fn.params) {
    if (type.kind !== "map" || type.key.kind !== "prim" || type.key.name !== "string" || type.value.kind !== "named" || !fn.typeParams.includes(type.value.name)) return false
    inputs.add(name)
  }
  const valid = (expr: IrExpr, acceptsMap = false): boolean => {
    if (expr.kind === "var" && inputs.has(expr.name)) return acceptsMap
    if (expr.kind === "call" && expr.name === "SpObjectKeys") return expr.args.every((arg) => valid(arg, true))
    if (expr.kind === "call" && expr.name === "SpFromEntries") return acceptsMap && expr.args.every((arg) => valid(arg, true))
    if (expr.kind === "len") return valid(expr.target, true)
    if (expr.kind === "old") return valid(expr.expr, acceptsMap)
    return childrenOf(expr).every((arg) => valid(arg))
  }
  // Converting a Map transports the payload verbatim into the result.
  const carries = fn.returnType.kind === "map" && fn.returnType.objectProperties
  return functionExpressions(fn).every((expr) => valid(expr, !!carries && expr.kind === "call" && expr.name === "SpFromEntries"))
}

/** Match the typed argument views against the helper's generic parameters.
 * Keep a binding only when each occurrence determines the same payload shape.
 * Unresolved overloads and unions do not get a guessed instantiation. */
export const callTypeBindings = (
  params: readonly string[],
  formals: readonly IrType[],
  actuals: readonly IrType[],
  declared: ReadonlyMap<string, IrTypeDecl> | undefined,
  explicit?: readonly IrType[]
): ReadonlyMap<string, IrType> | undefined => {
  if (explicit?.length) return typeBindings(params, explicit)
  if (params.length === 0) return new Map()
  const names = new Set(params)
  const bindings = new Map<string, IrType>()
  let incompatible = false
  const resolve = (t: IrType): IrType => resolveTypeAlias(t, declared)
  const match = (source: IrType, actual: IrType): void => {
    const to = resolve(actual)
    if (to.kind === "unknown" || (to.kind === "option" && to.absentOnly)) return
    if (source.kind === "named" && source.typeArgs === undefined && names.has(source.name)) {
      const existing = bindings.get(source.name)
      if (existing && typeKey(existing) !== typeKey(to)) incompatible = true
      else bindings.set(source.name, to)
      return
    }
    const from = resolve(source)
    switch (from.kind) {
      case "option":
        match(from.inner, to.kind === "option" ? to.inner : to)
        break
      case "seq":
      case "set":
        if (to.kind === from.kind) match(from.elem, to.elem)
        break
      case "tuple":
        if (to.kind === "tuple" && from.elems.length === to.elems.length) from.elems.forEach((elem, i) => match(elem, to.elems[i]!))
        break
      case "map":
        if (to.kind === "map") {
          match(from.key, to.key)
          match(from.value, to.value)
        }
        break
      case "result":
        if (to.kind === "result") {
          match(from.ok, to.ok)
          match(from.err, to.err)
        }
        break
      case "named":
        if (to.kind === "named" && from.name === to.name && from.typeArgs?.length === to.typeArgs?.length) {
          from.typeArgs?.forEach((arg, i) => match(arg, to.typeArgs![i]!))
        }
        break
    }
  }
  for (const [i, actual] of actuals.entries()) {
    const formal = formals[i]
    if (formal) match(formal, actual)
  }
  return !incompatible && bindings.size === params.length ? bindings : undefined
}

export const instantiateReferenceFunction = async (fn: IrFunction, bindings: ReadonlyMap<string, IrType>): Promise<IrFunction> => {
  if (!bindings.size) return fn
  const type = (t: IrType): IrType => substituteType(t, bindings)
  const expression = async (expr: IrExpr, replace?: { readonly from: IrExpr; readonly to: IrExpr }): Promise<IrExpr> => {
    if (replace && expr === replace.from) return replace.to
    const e = await mapOperands(expr, async (part) => await expression(part, replace))
    switch (e.kind) {
      case "let":
        return {
          ...e,
          ...(e.bindingType ? { bindingType: type(e.bindingType) } : {}),
          ...(e.structuralView ? { structuralView: { ...e.structuralView, source: type(e.structuralView.source), target: type(e.structuralView.target) } } : {}),
        }
      case "seqInit":
        return { ...e, elemType: type(e.elemType) }
      case "tupleItem":
        return { ...e, type: type(e.type) }
      case "quant":
        return { ...e, vars: e.vars.map((v) => (v.type ? { ...v, type: type(v.type) } : v)) }
      case "call":
        return {
          ...e,
          ...(e.parameterTypes ? { parameterTypes: e.parameterTypes.map(type) } : {}),
          ...(e.typeArguments ? { typeArguments: e.typeArguments.map(type) } : {}),
          ...(e.returnType ? { returnType: type(e.returnType) } : {}),
        }
      default:
        return e
    }
  }
  const statements = async (body: readonly IrStmt[]): Promise<readonly IrStmt[]> =>
    await mapAsync(body, async (s) => {
      switch (s.kind) {
        case "varDecl":
          return { ...s, ...(s.type ? { type: type(s.type) } : {}), ...(s.init ? { init: await expression(s.init) } : {}) }
        case "havoc":
          return s.type ? { ...s, type: type(s.type) } : s
        case "return":
          return s.value ? { ...s, value: await expression(s.value) } : s
        case "assign": {
          const receiver = s.referenceTarget && (await expression(s.referenceTarget))
          const value = await expression(s.value, s.referenceTarget && receiver ? { from: s.referenceTarget, to: receiver } : undefined)
          return { ...s, ...(receiver ? { referenceTarget: receiver } : {}), ...(s.index ? { index: await expression(s.index) } : {}), value }
        }
        case "assert":
        case "expr":
        case "ghost":
          return { ...s, expr: await expression(s.expr) }
        case "if":
          return { ...s, cond: await expression(s.cond), thenBranch: await statements(s.thenBranch), ...(s.elseBranch ? { elseBranch: await statements(s.elseBranch) } : {}) }
        case "while":
          return {
            ...s,
            cond: await expression(s.cond),
            invariants: await mapAsync(s.invariants, async (e) => await expression(e)),
            decreases: await mapAsync(s.decreases, async (e) => await expression(e)),
            body: await statements(s.body),
            ...(s.step ? { step: await statements(s.step) } : {}),
          }
        case "block":
          return { ...s, stmts: await statements(s.stmts) }
        case "throw":
        case "break":
        case "continue":
          return s
      }
    })
  return {
    ...fn,
    params: fn.params.map((p) => ({ ...p, type: type(p.type) })),
    returnType: type(fn.returnType),
    typeParams: [],
    requires: await mapAsync(fn.requires, async (e) => await expression(e)),
    ensures: await mapAsync(fn.ensures, async (e) => await expression(e)),
    decreases: await mapAsync(fn.decreases, async (e) => await expression(e)),
    body: await statements(fn.body),
    ...(fn.bodyExpr ? { bodyExpr: await expression(fn.bodyExpr) } : {}),
  }
}

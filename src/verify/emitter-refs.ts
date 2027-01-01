// Reference-identity (allocation-ID) analysis and Dafny wrapper helpers for JS `===` / `!==` soundness.
import type { HirExpr, HirFunction, HirModule, HirType } from "./hir-types"

export interface RefTypeEntry {
  readonly key: string
  readonly wrapperName: string
  readonly innerType: HirType
}

/** Resolve named `ref` types through `typeMap` without looping on recursive declarations. */
export const resolveHirType = (t: HirType | undefined, typeMap: ReadonlyMap<string, HirType>, seen = new Set<string>()): HirType | undefined => {
  if (t === undefined) return undefined
  if (t.kind !== "ref") return t
  if (seen.has(t.name)) return t
  seen.add(t.name)
  return resolveHirType(typeMap.get(t.name), typeMap, seen) ?? t
}

/** Compute a stable structural key for a reference-eligible HirType (array or named ref). */
export const refTypeKey = (t: HirType): string | undefined => {
  if (t.kind === "array") {
    const elemKey = refTypeKey(t.element) ?? t.element.kind
    return `array<${elemKey}>`
  }
  if (t.kind === "ref") return `ref:${t.name}`
  return undefined
}

const isReferenceLikeType = (t: HirType | undefined, typeMap: ReadonlyMap<string, HirType>): boolean => {
  const r = resolveHirType(t, typeMap)
  return r !== undefined && (r.kind === "array" || r.kind === "record" || r.kind === "union")
}

const isUnionTagCheck = (left: HirExpr, right: HirExpr, varTypes: ReadonlyMap<string, HirType>, typeMap: ReadonlyMap<string, HirType>): boolean => {
  const check = (side: HirExpr, other: HirExpr): boolean => {
    if (side.kind !== "field" || other.kind !== "string") return false
    const t = inferExprTypeSimple(side.target, varTypes, typeMap)
    const r = resolveHirType(t, typeMap)
    return r?.kind === "union" && side.field === r.tagField
  }
  return check(left, right) || check(right, left)
}

/** Lightweight bottom-up type inference for HIR expressions used by ref-equality and guard analysis. */
export const inferExprTypeSimple = (
  expr: HirExpr,
  varTypes: ReadonlyMap<string, HirType>,
  typeMap: ReadonlyMap<string, HirType>,
  fnRets?: ReadonlyMap<string, HirType>
): HirType | undefined => {
  switch (expr.kind) {
    case "int":
      return { kind: "int" }
    case "real":
      return { kind: "real" }
    case "bool":
      return { kind: "bool" }
    case "string":
      return { kind: "string" }
    case "var":
      return varTypes.get(expr.name) ?? varTypes.get(expr.name.replace(/_\d+$/, ""))
    case "len":
      return { kind: "int" }
    case "index": {
      const target = resolveHirType(inferExprTypeSimple(expr.target, varTypes, typeMap, fnRets), typeMap)
      return target?.kind === "array" ? target.element : undefined
    }
    case "field": {
      const target = resolveHirType(inferExprTypeSimple(expr.target, varTypes, typeMap, fnRets), typeMap)
      if (target?.kind === "record") return target.fields.find((f) => f.name === expr.field)?.type
      if (target?.kind === "union") {
        if (expr.field === target.tagField) return { kind: "string" }
        for (const v of target.variants) {
          const hit = v.fields.find((f) => f.name === expr.field)
          if (hit !== undefined) return hit.type
        }
      }
      return undefined
    }
    case "unop":
      return expr.op === "!" ? { kind: "bool" } : { kind: "int" }
    case "binop":
      return ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].includes(expr.op) ? { kind: "bool" } : { kind: "int" }
    case "if":
      return inferExprTypeSimple(expr.thenExpr, varTypes, typeMap, fnRets) ?? inferExprTypeSimple(expr.elseExpr, varTypes, typeMap, fnRets)
    case "let": {
      const valT = expr.valueType ?? inferExprTypeSimple(expr.value, varTypes, typeMap, fnRets)
      const next = new Map(varTypes)
      if (valT !== undefined) next.set(expr.name, valT)
      return inferExprTypeSimple(expr.body, next, typeMap, fnRets)
    }
    case "update":
      return inferExprTypeSimple(expr.base, varTypes, typeMap, fnRets)
    case "record":
      return expr.typeName !== undefined ? { kind: "ref", name: expr.typeName } : undefined
    case "array": {
      const first = expr.items[0] !== undefined ? inferExprTypeSimple(expr.items[0], varTypes, typeMap, fnRets) : undefined
      return first !== undefined ? { kind: "array", element: first } : undefined
    }
    case "call":
      if (expr.name === "Number.isSafeInteger") return { kind: "bool" }
      if (expr.name === "Math.min" || expr.name === "Math.max" || expr.name === "Math.abs") return { kind: "int" }
      return fnRets?.get(expr.name)
    case "quant":
      return { kind: "bool" }
  }
}

const wrapperNameForKey = (key: string, sanitize: (raw: string) => string): string => `SpRef_${sanitize(key)}`

const hasEqOnRef = (
  expr: HirExpr,
  varTypes: ReadonlyMap<string, HirType>,
  typeMap: ReadonlyMap<string, HirType>,
  fnRets: ReadonlyMap<string, HirType>,
  refs: Map<string, RefTypeEntry>,
  sanitize: (raw: string) => string,
  unsupported: string[],
  expected?: HirType
): void => {
  const register = (t: HirType | undefined): void => {
    if (t === undefined) return
    const key = refTypeKey(t)
    if (key === undefined) {
      if (isReferenceLikeType(t, typeMap)) unsupported.push("reference equality on anonymous inline object type is not supported")
      return
    }
    if (!refs.has(key)) refs.set(key, { key, wrapperName: wrapperNameForKey(key, sanitize), innerType: t })
  }
  const visit = (e: HirExpr, vt: ReadonlyMap<string, HirType>, exp?: HirType): void => {
    switch (e.kind) {
      case "binop":
        if ((e.op === "==" || e.op === "!=") && !isUnionTagCheck(e.left, e.right, vt, typeMap)) {
          const lt = inferExprTypeSimple(e.left, vt, typeMap, fnRets)
          const rt = inferExprTypeSimple(e.right, vt, typeMap, fnRets)
          const lRef = isReferenceLikeType(lt, typeMap) || e.left.kind === "array" || e.left.kind === "record"
          const rRef = isReferenceLikeType(rt, typeMap) || e.right.kind === "array" || e.right.kind === "record"
          if (lRef || rRef) {
            const chosen = lt ?? rt
            if (chosen === undefined) unsupported.push("reference equality on untyped array or object literal cannot be lowered soundly")
            else {
              register(chosen)
              if (rt !== undefined && refTypeKey(rt) !== refTypeKey(chosen) && isReferenceLikeType(rt, typeMap)) register(rt)
            }
          }
        }
        visit(e.left, vt)
        visit(e.right, vt)
        return
      case "let": {
        const valT = e.valueType ?? inferExprTypeSimple(e.value, vt, typeMap, fnRets)
        visit(e.value, vt, e.valueType)
        const next = new Map(vt)
        if (valT !== undefined) next.set(e.name, valT)
        visit(e.body, next, exp)
        return
      }
      case "if":
        visit(e.cond, vt)
        visit(e.thenExpr, vt, exp)
        visit(e.elseExpr, vt, exp)
        return
      case "field":
      case "len":
        visit(e.target, vt)
        return
      case "index":
        visit(e.target, vt)
        visit(e.index, vt)
        return
      case "unop":
        visit(e.expr, vt)
        return
      case "array":
        for (const item of e.items) visit(item, vt)
        return
      case "record":
        for (const f of e.fields) visit(f.value, vt)
        return
      case "update":
        visit(e.base, vt, exp)
        for (const u of e.updates) visit(u.value, vt)
        return
      case "call":
        for (const a of e.args) visit(a, vt)
        return
      case "quant":
        visit(e.source, vt)
        visit(e.body, vt)
        return
      default:
        return
    }
  }
  visit(expr, varTypes, expected)
}

/** Collect every array/ref type compared with `===` or `!==` anywhere in the module. */
export const collectRefEqTypes = (
  hir: HirModule,
  typeMap: ReadonlyMap<string, HirType>,
  sanitize: (raw: string) => string
): { readonly refs: ReadonlyMap<string, RefTypeEntry>; readonly unsupported: readonly string[] } => {
  const refs = new Map<string, RefTypeEntry>()
  const unsupported: string[] = []
  const fnRets = new Map<string, HirType>(hir.functions.map((f) => [f.name, f.returnType]))
  for (const fn of hir.functions) {
    const vt = new Map<string, HirType>(fn.params.map((p) => [p.name, p.type]))
    hasEqOnRef(fn.body, vt, typeMap, fnRets, refs, sanitize, unsupported, fn.returnType)
  }
  return { refs, unsupported }
}

/** Render a Dafny expression asserting all reference IDs inside `expr` of type `t` are strictly `< bound`. */
export const renderIdsLtExpr = (
  exprDfy: string,
  t: HirType,
  boundName: string,
  refs: ReadonlyMap<string, RefTypeEntry>,
  typeMap: ReadonlyMap<string, HirType>,
  sanitize: (raw: string) => string
): string | undefined => {
  const key = refTypeKey(t)
  const parts: string[] = []
  if (key !== undefined && refs.has(key)) {
    parts.push(`${exprDfy}.id < ${boundName}`)
    if (t.kind === "array") {
      const inner = renderIdsLtExpr("sp_el", t.element, boundName, refs, typeMap, sanitize)
      if (inner !== undefined) parts.push(`(forall sp_el :: sp_el in ${exprDfy}.val ==> ${inner})`)
    } else if (t.kind === "ref") {
      const resolved = typeMap.get(t.name)
      if (resolved?.kind === "record") {
        for (const f of resolved.fields) {
          const inner = renderIdsLtExpr(`${exprDfy}.val.${sanitize(f.name)}`, f.type, boundName, refs, typeMap, sanitize)
          if (inner !== undefined) parts.push(inner)
        }
      }
    }
    return parts.join(" && ")
  }
  if (t.kind === "array") {
    const inner = renderIdsLtExpr("sp_el", t.element, boundName, refs, typeMap, sanitize)
    return inner !== undefined ? `(forall sp_el :: sp_el in ${exprDfy} ==> ${inner})` : undefined
  }
  if (t.kind === "ref") {
    const resolved = typeMap.get(t.name)
    if (resolved?.kind === "record") {
      for (const f of resolved.fields) {
        const inner = renderIdsLtExpr(`${exprDfy}.${sanitize(f.name)}`, f.type, boundName, refs, typeMap, sanitize)
        if (inner !== undefined) parts.push(inner)
      }
      return parts.length > 0 ? parts.join(" && ") : undefined
    }
  }
  return undefined
}

/** Check whether a function body contains any fresh allocation of a tracked reference type. */
export const exprAllocatesRef = (
  expr: HirExpr,
  expected: HirType | undefined,
  refs: ReadonlyMap<string, RefTypeEntry>,
  typeMap: ReadonlyMap<string, HirType>,
  wrappedStateType?: HirType
): boolean => {
  const isWrapped = (t: HirType | undefined): boolean => {
    const k = t !== undefined ? refTypeKey(t) : undefined
    return k !== undefined && refs.has(k)
  }
  switch (expr.kind) {
    case "array":
      return isWrapped(expected) || expr.items.some((i) => exprAllocatesRef(i, expected?.kind === "array" ? expected.element : undefined, refs, typeMap))
    case "record": {
      if (wrappedStateType !== undefined && expr.fields.some((f) => f.name === "state") && expr.fields.length <= 2) {
        const stateField = expr.fields.find((f) => f.name === "state")!
        return exprAllocatesRef(stateField.value, wrappedStateType, refs, typeMap)
      }
      if (isWrapped(expected) || (expr.typeName !== undefined && isWrapped({ kind: "ref", name: expr.typeName }))) return true
      const resolved = expected?.kind === "ref" ? typeMap.get(expected.name) : expected
      const fieldMap = resolved?.kind === "record" ? new Map(resolved.fields.map((f) => [f.name, f.type])) : undefined
      return expr.fields.some((f) => exprAllocatesRef(f.value, fieldMap?.get(f.name), refs, typeMap))
    }
    case "update": {
      const resolved = expected?.kind === "ref" ? typeMap.get(expected.name) : expected
      const fieldMap = resolved?.kind === "record" ? new Map(resolved.fields.map((f) => [f.name, f.type])) : undefined
      return exprAllocatesRef(expr.base, expected, refs, typeMap) || expr.updates.some((u) => exprAllocatesRef(u.value, fieldMap?.get(u.name), refs, typeMap))
    }
    case "if":
      return (
        exprAllocatesRef(expr.cond, undefined, refs, typeMap) ||
        exprAllocatesRef(expr.thenExpr, expected, refs, typeMap, wrappedStateType) ||
        exprAllocatesRef(expr.elseExpr, expected, refs, typeMap, wrappedStateType)
      )
    case "let":
      return exprAllocatesRef(expr.value, expr.valueType, refs, typeMap) || exprAllocatesRef(expr.body, expected, refs, typeMap, wrappedStateType)
    case "field":
    case "len":
    case "unop":
      return exprAllocatesRef(expr.kind === "unop" ? expr.expr : expr.target, undefined, refs, typeMap)
    case "index":
      return exprAllocatesRef(expr.target, undefined, refs, typeMap) || exprAllocatesRef(expr.index, undefined, refs, typeMap)
    case "binop":
      return exprAllocatesRef(expr.left, undefined, refs, typeMap) || exprAllocatesRef(expr.right, undefined, refs, typeMap)
    case "call":
      return expr.args.some((a) => exprAllocatesRef(a, undefined, refs, typeMap))
    case "quant":
      return exprAllocatesRef(expr.source, undefined, refs, typeMap) || exprAllocatesRef(expr.body, undefined, refs, typeMap)
    default:
      return false
  }
}

/** Check whether a helper function allocates a wrapped ref (unsupported unless inlined/modeled). */
export const findAllocatingHelpers = (hir: HirModule, refs: ReadonlyMap<string, RefTypeEntry>, typeMap: ReadonlyMap<string, HirType>): readonly string[] => {
  if (refs.size === 0 || hir.machine === undefined) return []
  const skip = new Set([hir.machine.initName, hir.machine.updateName, hir.machine.invariantName])
  const out: string[] = []
  for (const fn of hir.functions) {
    if (skip.has(fn.name)) continue
    if (exprAllocatesRef(fn.body, fn.returnType, refs, typeMap)) out.push(fn.name)
  }
  return out
}

/** Resolve the effective `HirType` for an `update` function return's inner state value. */
export const getMachineStateRef = (hir: HirModule): HirType | undefined => (hir.machine !== undefined ? { kind: "ref", name: hir.machine.stateTypeName } : undefined)

/** Return true if a function is the machine update function returning a wrapped `{ state }` object. */
export const isWrappedUpdateFn = (fn: HirFunction, hir: HirModule): boolean => hir.machine !== undefined && fn.name === hir.machine.updateName && hir.machine.updateWrapsState

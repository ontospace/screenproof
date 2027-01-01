import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { variable } from "./reference-shapes"
import type { IrExpr, IrFunction, IrStmt } from "./types"

/** Visit direct operands in evaluation order. Binders and short-circuiting
 * nodes are handled by the caller when they introduce a new scope or path. */
export const mapOperands = (e: IrExpr, map: (part: IrExpr) => IrExpr): IrExpr => {
  switch (e.kind) {
    case "var":
    case "int":
    case "real":
    case "bool":
    case "string":
    case "null":
    case "result":
    case "raw":
      return e
    case "binop":
      return { ...e, left: map(e.left), right: map(e.right) }
    case "unop":
    case "old":
      return { ...e, expr: map(e.expr) }
    case "ternary":
      return { ...e, cond: map(e.cond), thenExpr: map(e.thenExpr), elseExpr: map(e.elseExpr) }
    case "field":
    case "len":
    case "tupleItem":
    case "isVariant":
      return { ...e, target: map(e.target) }
    case "index":
      return { ...e, target: map(e.target), index: map(e.index) }
    case "indexUpdate":
      return { ...e, target: map(e.target), index: map(e.index), value: map(e.value) }
    case "let":
      return { ...e, value: map(e.value), ...(e.checks ? { checks: e.checks.map(map) } : {}), body: map(e.body) }
    case "seqInit":
      return { ...e, len: map(e.len), guard: map(e.guard), body: map(e.body) }
    case "mapInit":
      return { ...e, target: map(e.target), body: map(e.body) }
    case "quant":
      return { ...e, body: map(e.body) }
    case "call":
      return { ...e, args: e.args.map(map) }
    case "seq":
    case "tuple":
    case "set":
      return { ...e, elems: e.elems.map(map) }
    case "map":
      return { ...e, entries: e.entries.map(({ key, value }) => ({ key: map(key), value: map(value) })) }
    case "record":
      return { ...e, fields: e.fields.map((f) => ({ ...f, value: map(f.value) })) }
    case "recordUpdate":
      return { ...e, base: map(e.base), updates: e.updates.map((u) => ({ ...u, value: map(u.value) })) }
    case "datatypeCtor":
      return { ...e, args: e.args.map((a) => ({ ...a, value: map(a.value) })) }
  }
}

type Names = ReadonlyMap<string, string>
type Fresh = (prefix: string) => string
type Replace = { readonly from: IrExpr; readonly to: IrExpr }
const renamed = (name: string, names: Names): string => names.get(name) ?? name

export const renameCallExpr = (e: IrExpr, names: Names, fresh: Fresh, division?: "number" | "bigint", replace?: Replace, oldNames?: Names): IrExpr => {
  if (replace && e === replace.from) return replace.to
  const visit = (part: IrExpr, locals = names, entry = oldNames) => renameCallExpr(part, locals, fresh, division, replace, entry)
  if (e.kind === "old" && oldNames) return visit(e.expr, oldNames)
  if (e.kind === "var") return variable(renamed(e.name, names))
  if (e.kind === "mapInit") {
    const name = fresh("spCallLocal")
    return { ...e, name, target: visit(e.target), body: visit(e.body, new Map(names).set(e.name, name)) }
  }
  if (e.kind === "let" || e.kind === "seqInit") {
    const name = fresh("spCallLocal")
    const scoped = new Map(names).set(e.name, name)
    return e.kind === "let"
      ? { ...e, name, value: visit(e.value), ...(e.checks ? { checks: e.checks.map((check) => visit(check, scoped)) } : {}), body: visit(e.body, scoped) }
      : { ...e, name, len: visit(e.len), guard: visit(e.guard, scoped), body: visit(e.body, scoped) }
  }
  if (e.kind === "quant") {
    const scoped = new Map(names)
    const atEntry = oldNames && new Map(oldNames)
    const vars = e.vars.map((binding) => {
      const name = fresh("spCallLocal")
      scoped.set(binding.name, name)
      atEntry?.set(binding.name, name)
      return { ...binding, name }
    })
    return { ...e, vars, body: visit(e.body, scoped, atEntry) }
  }
  if (e.kind === "binop" && e.op === "/" && division) return { ...e, left: visit(e.left), right: visit(e.right), division: e.division ?? division }
  return mapOperands(e, (part) => visit(part))
}

export const renameCallBody = (list: readonly IrStmt[], initial: Names, fresh: Fresh, division: "number" | "bigint", oldNames?: Names): readonly IrStmt[] => {
  const names = new Map(initial)
  const visit = (e: IrExpr) => renameCallExpr(e, names, fresh, division, undefined, oldNames)
  const body = (b: readonly IrStmt[]) => renameCallBody(b, names, fresh, division, oldNames)
  const declare = (raw: string): string => {
    const name = fresh("spCallLocal")
    names.set(raw, name)
    return name
  }
  return list.map((s) => {
    switch (s.kind) {
      case "varDecl": {
        const init = s.init && visit(s.init)
        return { ...s, name: declare(s.name), ...(init ? { init } : {}) }
      }
      case "ghost": {
        const expr = visit(s.expr)
        return { ...s, name: s.declare ? declare(s.name) : renamed(s.name, names), expr }
      }
      case "havoc":
        return { ...s, target: declare(s.target) }
      case "assign": {
        const receiver = s.referenceTarget && visit(s.referenceTarget)
        const replace = s.referenceTarget && receiver ? { from: s.referenceTarget, to: receiver } : undefined
        return {
          ...s,
          target: renamed(s.target, names),
          value: renameCallExpr(s.value, names, fresh, division, replace, oldNames),
          ...(s.index ? { index: visit(s.index) } : {}),
          ...(receiver ? { referenceTarget: receiver } : {}),
        }
      }
      case "assert":
      case "expr":
        return { ...s, expr: visit(s.expr) }
      case "return":
        return s.value ? { ...s, value: visit(s.value) } : s
      case "if":
        return { ...s, cond: visit(s.cond), thenBranch: body(s.thenBranch), ...(s.elseBranch ? { elseBranch: body(s.elseBranch) } : {}) }
      case "while":
        return {
          ...s,
          cond: visit(s.cond),
          invariants: s.invariants.map(visit),
          decreases: s.decreases.map(visit),
          body: body(s.body),
          ...(s.step ? { step: body(s.step) } : {}),
        }
      case "block":
        return { ...s, stmts: body(s.stmts) }
      case "break":
      case "continue":
        return s
    }
  })
}

export const functionExpressions = (fn: IrFunction): readonly IrExpr[] => [
  ...fn.requires,
  ...fn.ensures,
  ...fn.decreases,
  ...(fn.bodyExpr ? [fn.bodyExpr] : []),
  ...collectExprsFromStmts(fn.body),
]

export const visitExpression = (expr: IrExpr, visit: (e: IrExpr) => void): void => {
  visit(expr)
  for (const child of childrenOf(expr)) visitExpression(child, visit)
}

export const visitDistinctExpressions = (expr: IrExpr, visit: (e: IrExpr) => void): void => {
  // Only structural queries use this visitor. Renaming, evaluation and
  // checks under different lexical scopes still visit every occurrence.
  const seen = new Set<IrExpr>()
  const walk = (current: IrExpr) => {
    if (seen.has(current)) return
    seen.add(current)
    visit(current)
    for (const child of childrenOf(current)) walk(child)
  }
  walk(expr)
}

export const visitStatements = (stmts: readonly IrStmt[], visit: (s: IrStmt) => void): void => {
  for (const stmt of stmts) {
    visit(stmt)
    if (stmt.kind === "block") visitStatements(stmt.stmts, visit)
    if (stmt.kind === "if") {
      visitStatements(stmt.thenBranch, visit)
      visitStatements(stmt.elseBranch ?? [], visit)
    }
    if (stmt.kind === "while") {
      visitStatements(stmt.body, visit)
      visitStatements(stmt.step ?? [], visit)
    }
  }
}

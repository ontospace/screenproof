import { mapAsync } from "../../lang/ts/async"
import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { variable } from "./reference-shapes"
import type { IrExpr, IrFunction, IrStmt } from "./types"

/** Visit direct operands in evaluation order. Binders and short-circuiting
 * nodes are handled by the caller when they introduce a new scope or path. */
export const mapOperands = async (e: IrExpr, map: (part: IrExpr) => IrExpr | Promise<IrExpr>): Promise<IrExpr> => {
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
      return { ...e, left: await map(e.left), right: await map(e.right) }
    case "unop":
    case "old":
      return { ...e, expr: await map(e.expr) }
    case "ternary":
      return { ...e, cond: await map(e.cond), thenExpr: await map(e.thenExpr), elseExpr: await map(e.elseExpr) }
    case "field":
    case "len":
    case "tupleItem":
    case "isVariant":
      return { ...e, target: await map(e.target) }
    case "index":
      return { ...e, target: await map(e.target), index: await map(e.index) }
    case "indexUpdate":
      return { ...e, target: await map(e.target), index: await map(e.index), value: await map(e.value) }
    case "let":
      return { ...e, value: await map(e.value), ...(e.checks ? { checks: await mapAsync(e.checks, map) } : {}), body: await map(e.body) }
    case "seqInit":
      return { ...e, len: await map(e.len), guard: await map(e.guard), body: await map(e.body) }
    case "mapInit":
      return { ...e, target: await map(e.target), body: await map(e.body) }
    case "quant":
      return { ...e, body: await map(e.body) }
    case "call":
      return { ...e, args: await mapAsync(e.args, map) }
    case "seq":
    case "tuple":
    case "set":
      return { ...e, elems: await mapAsync(e.elems, map) }
    case "map":
      return { ...e, entries: await mapAsync(e.entries, async ({ key, value }) => ({ key: await map(key), value: await map(value) })) }
    case "record":
      return { ...e, fields: await mapAsync(e.fields, async (f) => ({ ...f, value: await map(f.value) })) }
    case "recordUpdate":
      return { ...e, base: await map(e.base), updates: await mapAsync(e.updates, async (u) => ({ ...u, value: await map(u.value) })) }
    case "datatypeCtor":
      return { ...e, args: await mapAsync(e.args, async (a) => ({ ...a, value: await map(a.value) })) }
  }
}

type Names = ReadonlyMap<string, string>
type Fresh = (prefix: string) => string
type Replace = { readonly from: IrExpr; readonly to: IrExpr }
const renamed = (name: string, names: Names): string => names.get(name) ?? name

export const renameCallExpr = async (e: IrExpr, names: Names, fresh: Fresh, division?: "number" | "bigint", replace?: Replace, oldNames?: Names): Promise<IrExpr> => {
  if (replace && e === replace.from) return replace.to
  const visit = async (part: IrExpr, locals = names, entry = oldNames) => await renameCallExpr(part, locals, fresh, division, replace, entry)
  if (e.kind === "old" && oldNames) return await visit(e.expr, oldNames)
  if (e.kind === "var") return variable(renamed(e.name, names))
  if (e.kind === "mapInit") {
    const name = fresh("spCallLocal")
    return { ...e, name, target: await visit(e.target), body: await visit(e.body, new Map(names).set(e.name, name)) }
  }
  if (e.kind === "let" || e.kind === "seqInit") {
    const name = fresh("spCallLocal")
    const scoped = new Map(names).set(e.name, name)
    return e.kind === "let"
      ? {
          ...e,
          name,
          value: await visit(e.value),
          ...(e.checks ? { checks: await mapAsync(e.checks, async (check) => await visit(check, scoped)) } : {}),
          body: await visit(e.body, scoped),
        }
      : { ...e, name, len: await visit(e.len), guard: await visit(e.guard, scoped), body: await visit(e.body, scoped) }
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
    return { ...e, vars, body: await visit(e.body, scoped, atEntry) }
  }
  if (e.kind === "binop" && e.op === "/" && division) return { ...e, left: await visit(e.left), right: await visit(e.right), division: e.division ?? division }
  return await mapOperands(e, async (part) => await visit(part))
}

export const renameCallBody = async (list: readonly IrStmt[], initial: Names, fresh: Fresh, division: "number" | "bigint", oldNames?: Names): Promise<readonly IrStmt[]> => {
  const names = new Map(initial)
  const visit = async (e: IrExpr) => await renameCallExpr(e, names, fresh, division, undefined, oldNames)
  const body = async (b: readonly IrStmt[]) => await renameCallBody(b, names, fresh, division, oldNames)
  const declare = (raw: string): string => {
    const name = fresh("spCallLocal")
    names.set(raw, name)
    return name
  }
  return await mapAsync(list, async (s) => {
    switch (s.kind) {
      case "varDecl": {
        const init = s.init && (await visit(s.init))
        return { ...s, name: declare(s.name), ...(init ? { init } : {}) }
      }
      case "ghost": {
        const expr = await visit(s.expr)
        return { ...s, name: s.declare ? declare(s.name) : renamed(s.name, names), expr }
      }
      case "havoc":
        return { ...s, target: declare(s.target) }
      case "assign": {
        const receiver = s.referenceTarget && (await visit(s.referenceTarget))
        const replace = s.referenceTarget && receiver ? { from: s.referenceTarget, to: receiver } : undefined
        return {
          ...s,
          target: renamed(s.target, names),
          value: await renameCallExpr(s.value, names, fresh, division, replace, oldNames),
          ...(s.index ? { index: await visit(s.index) } : {}),
          ...(receiver ? { referenceTarget: receiver } : {}),
        }
      }
      case "assert":
      case "expr":
        return { ...s, expr: await visit(s.expr) }
      case "return":
        return s.value ? { ...s, value: await visit(s.value) } : s
      case "if":
        return { ...s, cond: await visit(s.cond), thenBranch: await body(s.thenBranch), ...(s.elseBranch ? { elseBranch: await body(s.elseBranch) } : {}) }
      case "while":
        return {
          ...s,
          cond: await visit(s.cond),
          invariants: await mapAsync(s.invariants, visit),
          decreases: await mapAsync(s.decreases, visit),
          body: await body(s.body),
          ...(s.step ? { step: await body(s.step) } : {}),
        }
      case "block":
        return { ...s, stmts: await body(s.stmts) }
      case "throw":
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

export const transferredCalls = (fn: IrFunction) => {
  const targets = new Set<string>()
  visitStatements(fn.body, (s) => {
    if (s.kind === "varDecl" && s.mapResult && s.effects?.length && s.init?.kind === "call") targets.add(s.init.name)
  })
  return targets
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

export const ownExpressions = (s: IrStmt): readonly IrExpr[] => {
  switch (s.kind) {
    case "varDecl":
      return s.init ? [s.init] : []
    case "assign":
      return [...(s.referenceTarget ? [s.referenceTarget] : []), ...(s.index ? [s.index] : []), s.value]
    case "return":
      return s.value ? [s.value] : []
    case "if":
      return [s.cond]
    case "while":
      return [s.cond, ...s.invariants, ...s.decreases]
    case "expr":
    case "assert":
    case "ghost":
      return [s.expr]
    default:
      return []
  }
}

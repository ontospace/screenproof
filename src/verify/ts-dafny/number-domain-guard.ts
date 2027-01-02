import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { instDecl, typeKey } from "./lower-type-shapes"
import { resolveTypeAlias } from "./lower-types"
import type { IrExpr, IrFunction, IrModule, IrType } from "./types"

/** A failure to translate some unrelated subexpression must never change
 * an unrestricted JS Number back into an unbounded mathematical integer.
 * Check the source signature, before introducing heap metadata. Follow
 * calls as well: an unused return type does not erase a callee obligation. */
export const createNumberDomainGuard = (mod: IrModule) => {
  const decls = new Map(mod.types.map((t) => [t.name, t]))
  const functions = new Map([...(mod.helperFunctions ?? []), ...mod.functions].map((f) => [f.dafnyName, f]))
  const numberIn = (t: IrType, path = new Set<string>()): boolean => {
    const b = resolveTypeAlias(t, decls, true)
    switch (b.kind) {
      case "prim":
        return !b.mathematical && !b.runtime && (b.name === "int" || b.name === "real" || b.name === "nat")
      case "option":
        return !b.absentOnly && numberIn(b.inner, path)
      case "seq":
      case "set":
        return numberIn(b.elem, path)
      case "map":
        return numberIn(b.key, path) || numberIn(b.value, path)
      case "tuple":
        return b.elems.some((x) => numberIn(x, path))
      case "result":
        return numberIn(b.ok, path) || numberIn(b.err, path)
      case "literal":
        return typeof b.value === "number" && !Number.isSafeInteger(b.value)
      case "named": {
        const key = typeKey(b)
        if (path.has(key)) return false
        if (path.size > 32) return true
        const next = new Set(path).add(key)
        const d = instDecl(b, decls)
        if (d?.kind === "record") return d.fields.some((f) => numberIn(f.type, next))
        if (d?.kind === "datatype") return d.variants.some((v) => v.fields.some((f) => numberIn(f.type, next)))
        return b.typeArgs?.some((x) => numberIn(x, next)) ?? false
      }
      default:
        return false
    }
  }
  const direct = new Map<string, boolean>()
  const edges = new Map<string, Set<string>>()
  const needs = (root: IrFunction): boolean => {
    const queue = [root]
    const visited = new Set<string>()
    while (queue.length) {
      const fn = queue.pop()!
      if (visited.has(fn.dafnyName)) continue
      visited.add(fn.dafnyName)
      if (!direct.has(fn.dafnyName)) {
        const source = mod.sourceFunctions?.get(fn.dafnyName) ?? fn
        const calls = new Set(source.expandedCalls)
        const seen = new Set<IrExpr>()
        let sensitive = source.params.some((p) => numberIn(p.type))
        const visit = (expr: IrExpr): void => {
          if (seen.has(expr)) return
          seen.add(expr)
          if (expr.kind === "call") calls.add(expr.name)
          if (expr.kind === "call" && expr.numberToString) sensitive = true
          if (expr.kind === "real" || (expr.kind === "int" && !expr.raw && !Number.isSafeInteger(expr.value))) sensitive = true
          for (const child of childrenOf(expr)) visit(child)
        }
        for (const expr of [...source.requires, ...source.ensures, ...source.decreases, ...collectExprsFromStmts(source.body)]) visit(expr)
        if (source.bodyExpr) visit(source.bodyExpr)
        direct.set(fn.dafnyName, sensitive)
        edges.set(fn.dafnyName, calls)
      }
      if (direct.get(fn.dafnyName)) return true
      for (const name of edges.get(fn.dafnyName) ?? []) {
        const callee = functions.get(name)
        if (callee) queue.push(callee)
      }
    }
    return false
  }
  return { needs, numberIn }
}

// IR substitution, null-narrowing guard extraction, and statement expression collection helpers for lower-soundness.
import type { IrExpr, IrStmt } from "./types"

/** Complete recursive substitution for destructured parameter mappings, covering quant/let/seq/set/map/record. */
export const substExprDeep = (e: IrExpr, map: ReadonlyMap<string, IrExpr>): IrExpr => {
  if (map.size === 0) return e
  switch (e.kind) {
    case "var":
      return map.get(e.name) ?? e
    case "unop":
      return { ...e, expr: substExprDeep(e.expr, map) }
    case "binop":
      return { ...e, left: substExprDeep(e.left, map), right: substExprDeep(e.right, map) }
    case "ternary":
      return { ...e, cond: substExprDeep(e.cond, map), thenExpr: substExprDeep(e.thenExpr, map), elseExpr: substExprDeep(e.elseExpr, map) }
    case "field":
      return { ...e, target: substExprDeep(e.target, map) }
    case "index":
      return { ...e, target: substExprDeep(e.target, map), index: substExprDeep(e.index, map) }
    case "indexUpdate":
      return { ...e, target: substExprDeep(e.target, map), index: substExprDeep(e.index, map), value: substExprDeep(e.value, map) }
    case "tupleItem":
      return { ...e, target: substExprDeep(e.target, map) }
    case "seqInit": {
      const filtered = new Map(map)
      filtered.delete(e.name)
      return { ...e, len: substExprDeep(e.len, map), guard: substExprDeep(e.guard, filtered), body: substExprDeep(e.body, filtered) }
    }
    case "len":
      return { ...e, target: substExprDeep(e.target, map) }
    case "old":
      return { ...e, expr: substExprDeep(e.expr, map) }
    case "call":
      return { ...e, args: e.args.map((a) => substExprDeep(a, map)) }
    case "quant": {
      const bound = new Set(e.vars.map((v) => v.name))
      const filtered = new Map([...map.entries()].filter(([k]) => !bound.has(k)))
      return filtered.size === 0 ? e : { ...e, body: substExprDeep(e.body, filtered) }
    }
    case "let": {
      const filtered = new Map([...map.entries()].filter(([k]) => k !== e.name))
      return { ...e, value: substExprDeep(e.value, map), body: substExprDeep(e.body, filtered) }
    }
    case "seq":
      return { ...e, elems: e.elems.map((el) => substExprDeep(el, map)) }
    case "set":
      return { ...e, elems: e.elems.map((el) => substExprDeep(el, map)) }
    case "tuple":
      return { ...e, elems: e.elems.map((el) => substExprDeep(el, map)) }
    case "map":
      return { ...e, entries: e.entries.map((en) => ({ key: substExprDeep(en.key, map), value: substExprDeep(en.value, map) })) }
    case "record":
      return { ...e, fields: e.fields.map((f) => ({ name: f.name, value: substExprDeep(f.value, map) })) }
    case "recordUpdate":
      return { ...e, base: substExprDeep(e.base, map), updates: e.updates.map((u) => ({ name: u.name, value: substExprDeep(u.value, map) })) }
    case "datatypeCtor":
      return { ...e, args: e.args.map((a) => ({ name: a.name, value: substExprDeep(a.value, map) })) }
    case "isVariant":
      return { ...e, target: substExprDeep(e.target, map) }
    default:
      return e
  }
}

const extractSingleNotNullPath = (cond: IrExpr): string | undefined => {
  if (cond.kind === "call" && cond.name === "OptionIsSome" && cond.args.length === 1) {
    const arg = cond.args[0]!
    if (arg.kind === "var") return arg.name
    if (arg.kind === "field" && arg.target.kind === "var") return `${arg.target.name}.${arg.field}`
    return undefined
  }
  if (cond.kind !== "binop" || cond.op !== "!=") return undefined
  const side = cond.right.kind === "null" ? cond.left : cond.left.kind === "null" ? cond.right : undefined
  if (side === undefined) return undefined
  if (side.kind === "var") return side.name
  if (side.kind === "field" && side.target.kind === "var") return `${side.target.name}.${side.field}`
  return undefined
}

/** Extract all `x` / `obj.prop` paths guaranteed non-null by `cond` (including `&&` conjunctions). */
export const extractNotNullGuardPaths = (cond: IrExpr): readonly string[] => {
  if (cond.kind === "binop" && cond.op === "&&") {
    return [...extractNotNullGuardPaths(cond.left), ...extractNotNullGuardPaths(cond.right)]
  }
  const single = extractSingleNotNullPath(cond)
  return single !== undefined ? [single] : []
}

/** Extract `x` from `x != None` / `x != null` / `x != undefined` for simple flow narrowing to `x.value`. */
export const extractNotNullGuardPath = (cond: IrExpr): string | undefined => extractNotNullGuardPaths(cond)[0]

/** Collect all `IrExpr` nodes directly contained in a lowered statement list. */
export const collectExprsFromStmts = (stmts: readonly IrStmt[]): readonly IrExpr[] => {
  const out: IrExpr[] = []
  for (const s of stmts) {
    switch (s.kind) {
      case "varDecl":
        if (s.init !== undefined) out.push(s.init)
        break
      case "assign":
        if (s.referenceTarget !== undefined) out.push(s.referenceTarget)
        if (s.index !== undefined) out.push(s.index)
        out.push(s.value)
        break
      case "if":
        out.push(s.cond, ...collectExprsFromStmts(s.thenBranch))
        if (s.elseBranch !== undefined) out.push(...collectExprsFromStmts(s.elseBranch))
        break
      case "while":
        out.push(s.cond, ...s.invariants, ...s.decreases, ...collectExprsFromStmts(s.body))
        if (s.step !== undefined) out.push(...collectExprsFromStmts(s.step))
        break
      case "return":
        if (s.value !== undefined) out.push(s.value)
        break
      case "assert":
      case "ghost":
      case "expr":
        out.push(s.expr)
        break
      case "block":
        out.push(...collectExprsFromStmts(s.stmts))
        break
      default:
        break
    }
  }
  return out
}

const flattenConj = (e: IrExpr, out: IrExpr[]): void => {
  if (e.kind === "binop" && e.op === "&&") {
    flattenConj(e.left, out)
    flattenConj(e.right, out)
  } else out.push(e)
}

const unwrapDoWhileInv = (e: IrExpr): IrExpr => (e.kind === "binop" && e.op === "||" && e.left.kind === "var" && /^sp_do_\d+$/.test(e.left.name) ? e.right : e)

const FLIP_BOUND_OP: Readonly<Record<string, string>> = { "<": ">", "<=": ">=", ">": "<", ">=": "<=" }

const boundLitOrVar = (e: IrExpr, env: ReadonlyMap<string, readonly [bigint, bigint]>): readonly [bigint, bigint] | undefined => {
  if (e.kind === "int") return [BigInt(e.value), BigInt(e.value)]
  if (e.kind === "unop" && e.op === "-" && e.expr.kind === "int") return [-BigInt(e.expr.value), -BigInt(e.expr.value)]
  if (e.kind === "var") return env.get(e.name)
  return undefined
}

/** Extend `baseRanges` with loop variables explicitly bounded by safe-int `while`/`do...while` invariants (verified by Dafny). */
export const collectLoopSafeRanges = (stmts: readonly IrStmt[], baseRanges: ReadonlyMap<string, readonly [bigint, bigint]>): Map<string, readonly [bigint, bigint]> => {
  const out = new Map<string, readonly [bigint, bigint]>(baseRanges)
  const visit = (list: readonly IrStmt[]): void => {
    for (const s of list) {
      if (s.kind === "while") {
        const conj: IrExpr[] = []
        for (const inv of s.invariants) flattenConj(unwrapDoWhileInv(inv), conj)
        const los = new Map<string, bigint>()
        const his = new Map<string, bigint>()
        for (const c of conj) {
          if (c.kind !== "binop") continue
          const lb = boundLitOrVar(c.left, out),
            rb = boundLitOrVar(c.right, out)
          const [v, op, b] =
            c.left.kind === "var" && rb !== undefined && !out.has(c.left.name)
              ? [c.left.name, c.op, rb]
              : c.right.kind === "var" && lb !== undefined && !out.has(c.right.name)
                ? [c.right.name, FLIP_BOUND_OP[c.op] ?? "", lb]
                : []
          if (v === undefined || b === undefined) continue
          if (op === ">=") los.set(v, los.has(v) && los.get(v)! > b[0] ? los.get(v)! : b[0])
          else if (op === ">") los.set(v, los.has(v) && los.get(v)! > b[0] + 1n ? los.get(v)! : b[0] + 1n)
          else if (op === "<=") his.set(v, his.has(v) && his.get(v)! < b[1] ? his.get(v)! : b[1])
          else if (op === "<") his.set(v, his.has(v) && his.get(v)! < b[1] - 1n ? his.get(v)! : b[1] - 1n)
        }
        for (const [v, lo] of los) {
          const hi = his.get(v)
          if (hi !== undefined && lo <= hi && lo >= -9007199254740991n && hi <= 9007199254740991n) out.set(v, [lo, hi])
        }
        visit(s.body)
      } else if (s.kind === "if") {
        visit(s.thenBranch)
        if (s.elseBranch !== undefined) visit(s.elseBranch)
      } else if (s.kind === "block") {
        visit(s.stmts)
      }
    }
  }
  visit(stmts)
  return out
}

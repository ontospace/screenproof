// Write-side TOCTOU facts: SET/ORM write operand, atomic WHERE guard, and optimistic CAS from lowered SQL with bound placeholders.
import { unwrapExpr, type TsExpression } from "../../verify/ast-utils"
import type { ToctouAnalysis, WriteHit } from "./toctou-classify"
import { lowerSql, sqlColumnIn, type SqlPredicate, type SqlScalar, type SqlTable, type SqlWriteFact } from "./sql-ir"
import { extractSqlCalls, type SqlCall } from "./toctou-sql"

export interface ToctouOperand {
  readonly kind: "param" | "field" | "literal"
  readonly name?: string
  readonly value?: number
  /** Identity of the bound value (TS symbol path or `sql:<token>`); placeholders are never assumed equal to TS values. */
  readonly key?: string
}
export interface ToctouWhereGuard {
  readonly op: ">=" | ">"
  readonly rhsKind: "param" | "literal"
  readonly rhsName?: string
  readonly rhsKey?: string
  readonly rhsValue?: number
}
export type ToctouWriteOp = "sub" | "add" | "set" | "delete"
export interface WriteFactCtx {
  readonly an: ToctouAnalysis
  readonly opnd: (e: TsExpression) => ToctouOperand
}
type ObjLit = import("typescript").ObjectLiteralExpression

const scalarLabel = (value: SqlScalar): string =>
  value.kind === "column" ? value.path.join(".") : value.kind === "parameter" ? `$${value.index + 1}` : "value" in value ? JSON.stringify(value.value) : value.kind

const sqlOperand = (ctx: WriteFactCtx, value: SqlScalar, sc: SqlCall): ToctouOperand | undefined => {
  if (value.kind === "arithmetic") return undefined
  if (value.kind === "integer") return { kind: "literal", value: value.value }
  const arg = value.kind === "parameter" ? sc.params[value.index] : undefined
  const label = scalarLabel(value)
  return arg !== undefined ? ctx.opnd(arg) : { kind: "param", name: label, key: `sql:${label}` }
}
const writeFacts = (sc: SqlCall): readonly SqlWriteFact[] => {
  const lowering = lowerSql(sc)
  return "writes" in lowering ? lowering.writes : []
}
const isColumn = (value: SqlScalar, table: SqlTable, column: string): boolean => sqlColumnIn(value, table)?.toLowerCase() === column.toLowerCase()
const isLit = (o: ToctouOperand): boolean => o.kind === "literal"

const propName = (ctx: WriteFactCtx, p: import("typescript").ObjectLiteralElementLike): string | undefined => {
  const { ts } = ctx.an.prog
  if (ts.isShorthandPropertyAssignment(p)) return p.name.text
  return ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name)) ? p.name.text : undefined
}
const findProp = (ctx: WriteFactCtx, obj: ObjLit, key: string, ci = false): TsExpression | undefined => {
  const { ts } = ctx.an.prog
  const want = ci ? key.toLowerCase() : key
  for (let i = obj.properties.length - 1; i >= 0; i -= 1) {
    const p = obj.properties[i]!
    const n = propName(ctx, p)
    if (n !== undefined && (ci ? n.toLowerCase() : n) === want) return ts.isPropertyAssignment(p) ? p.initializer : ts.isShorthandPropertyAssignment(p) ? p.name : undefined
    if (ts.isSpreadAssignment(p)) {
      const sp = ctx.an.constValue(p.expression)
      const hit = ts.isObjectLiteralExpression(sp) ? findProp(ctx, sp, key, ci) : undefined
      if (hit !== undefined) return hit
    }
  }
  return undefined
}
const objAt = (ctx: WriteFactCtx, e: TsExpression | undefined): ObjLit | undefined => {
  const v = e !== undefined ? ctx.an.constValue(e) : undefined
  return v !== undefined && ctx.an.prog.ts.isObjectLiteralExpression(v) ? v : undefined
}
const ormArgs = (ctx: WriteFactCtx, w: WriteHit): readonly { readonly m: string; readonly obj: ObjLit }[] =>
  ctx.an.callChain(w.node).flatMap(({ name, call }) => {
    const args = name === "set" ? call.arguments.slice(0, 1) : call.arguments
    return args.map((a) => objAt(ctx, a)).flatMap((obj) => (obj !== undefined ? [{ m: name, obj }] : []))
  })
const writeTarget = (ctx: WriteFactCtx, m: string, obj: ObjLit): ObjLit | undefined =>
  m === "set" ? obj : (objAt(ctx, findProp(ctx, obj, "data")) ?? objAt(ctx, findProp(ctx, obj, "update")) ?? obj)
const whereOf = (ctx: WriteFactCtx, m: string, obj: ObjLit): ObjLit | undefined => (m === "set" ? undefined : objAt(ctx, findProp(ctx, obj, "where")))
const numLit = (ctx: WriteFactCtx, e: TsExpression): number | undefined => {
  const { ts } = ctx.an.prog
  const v = ctx.an.constValue(e)
  if (ts.isNumericLiteral(v)) return Number(v.text)
  return ts.isPrefixUnaryExpression(v) && v.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(v.operand) ? -Number(v.operand.text) : undefined
}
const isConstLit = (ctx: WriteFactCtx, e: TsExpression): boolean => {
  const { ts } = ctx.an.prog
  const v = ctx.an.constValue(e)
  const k = v.kind
  return numLit(ctx, e) !== undefined || ts.isStringLiteralLike(v) || k === ts.SyntaxKind.NullKeyword || k === ts.SyntaxKind.TrueKeyword || k === ts.SyntaxKind.FalseKeyword
}
const isColumnRef = (ctx: WriteFactCtx, e: TsExpression | undefined, col: string): boolean => {
  const { ts } = ctx.an.prog
  const u = e !== undefined ? unwrapExpr(ctx.an.prog.ts, e) : undefined
  return u !== undefined && ts.isPropertyAccessExpression(u) && u.name.text.toLowerCase() === col.toLowerCase()
}
/** `sql\`${t.col} +/- ${x}\`` fragment on the same column: returns the sign and the bound delta. */
const sqlDelta = (ctx: WriteFactCtx, v: TsExpression, col: string): { readonly sign: "+" | "-"; readonly delta: ToctouOperand } | undefined => {
  const sc = extractSqlCalls(ctx.an.prog.ts, v)[0]
  const lowering = sc !== undefined ? lowerSql(sc) : undefined
  const value = lowering?.status === "fragment" ? lowering.expression : undefined
  if (sc === undefined || value?.kind !== "arithmetic" || value.left.kind !== "parameter" || !isColumnRef(ctx, sc.params[value.left.index], col)) return undefined
  const delta = sqlOperand(ctx, value.right, sc)
  return delta !== undefined ? { sign: value.op, delta } : undefined
}

/** Extract the write op and operand applied to `field` by a SQL `SET`, ORM `data`, or Drizzle `.set()`. */
export const extractWrite = (
  ctx: WriteFactCtx,
  w: WriteHit,
  field: string
): { readonly matched: boolean; readonly writeOp?: ToctouWriteOp; readonly writeOperand?: ToctouOperand } => {
  const { ts } = ctx.an.prog
  if (w.isDelete) return { matched: true, writeOp: "delete" }
  // The effects of rejected text are unknown, so it can write the field. The row lowering reports the reason.
  if (w.sqlCalls.some((sc) => lowerSql(sc).status === "unparsed")) return { matched: true }
  for (const sc of w.sqlCalls) {
    for (const { kind, table, assignments } of writeFacts(sc)) {
      if (kind === "merge") return { matched: true }
      const assigned = [...assignments].find(([column]) => column.toLowerCase() === field.toLowerCase())
      if (assigned === undefined) continue
      const value = assigned[1]
      if (value?.kind === "arithmetic" && isColumn(value.left, table, field)) {
        const writeOperand = sqlOperand(ctx, value.right, sc)
        return { matched: true, writeOp: value.op === "-" ? "sub" : "add", ...(writeOperand !== undefined ? { writeOperand } : {}) }
      }
      const writeOperand = value !== undefined ? sqlOperand(ctx, value, sc) : undefined
      return { matched: true, writeOp: "set", ...(writeOperand !== undefined ? { writeOperand } : {}) }
    }
  }
  for (const { m, obj } of ormArgs(ctx, w)) {
    const tgt = writeTarget(ctx, m, obj)
    const prop = tgt !== undefined ? findProp(ctx, tgt, field, true) : undefined
    if (prop === undefined) continue
    const v = ctx.an.constValue(prop)
    if (ts.isObjectLiteralExpression(v)) {
      const [dec, inc] = [findProp(ctx, v, "decrement"), findProp(ctx, v, "increment")]
      if (dec !== undefined) return { matched: true, writeOp: "sub", writeOperand: ctx.opnd(dec) }
      return inc !== undefined ? { matched: true, writeOp: "add", writeOperand: ctx.opnd(inc) } : { matched: true, writeOp: "set" }
    }
    if (ts.isBinaryExpression(v) && (v.operatorToken.kind === ts.SyntaxKind.MinusToken || v.operatorToken.kind === ts.SyntaxKind.PlusToken)) {
      return { matched: true, writeOp: v.operatorToken.kind === ts.SyntaxKind.MinusToken ? "sub" : "add", writeOperand: ctx.opnd(v.right) }
    }
    const sd = sqlDelta(ctx, v, field)
    if (sd !== undefined) return { matched: true, writeOp: sd.sign === "-" ? "sub" : "add", writeOperand: sd.delta }
    return { matched: true, writeOp: "set", writeOperand: ctx.opnd(v) }
  }
  return { matched: false }
}

const mkGuard = (op: ">=" | ">", o: ToctouOperand): ToctouWhereGuard =>
  o.kind === "literal" && o.value !== undefined
    ? { op, rhsKind: "literal", rhsValue: o.value }
    : { op, rhsKind: "param", ...(o.name !== undefined ? { rhsName: o.name } : {}), ...(o.key !== undefined ? { rhsKey: o.key } : {}) }

const FLIPPED = { "<=": ">=", "<": ">" } as const
const sqlGuard = (ctx: WriteFactCtx, p: SqlPredicate, table: SqlTable, field: string, sc: SqlCall): ToctouWhereGuard | undefined => {
  if (p.kind !== "compare") return undefined
  const bound =
    (p.op === ">=" || p.op === ">") && isColumn(p.left, table, field)
      ? { op: p.op, value: p.right }
      : (p.op === "<=" || p.op === "<") && isColumn(p.right, table, field)
        ? { op: FLIPPED[p.op], value: p.left }
        : undefined
  const operand = bound !== undefined ? sqlOperand(ctx, bound.value, sc) : undefined
  return bound !== undefined && operand !== undefined ? mkGuard(bound.op, operand) : undefined
}

/** Extract an atomic `field >= x` / `field > x` WHERE guard on the write (SQL, Prisma `where`, or Drizzle `gte/gt`). */
export const extractWhereGuard = (ctx: WriteFactCtx, w: WriteHit, field: string): ToctouWhereGuard | undefined => {
  const { ts } = ctx.an.prog
  for (const sc of w.sqlCalls) {
    for (const { table, conjuncts } of writeFacts(sc)) {
      const guard = conjuncts.map((p) => sqlGuard(ctx, p, table, field, sc)).find((g) => g !== undefined)
      if (guard !== undefined) return guard
    }
  }
  for (const { m, obj } of ormArgs(ctx, w)) {
    const fo = objAt(
      ctx,
      (() => {
        const wo = whereOf(ctx, m, obj)
        return wo !== undefined ? findProp(ctx, wo, field, true) : undefined
      })()
    )
    const [gte, gt] = fo !== undefined ? [findProp(ctx, fo, "gte"), findProp(ctx, fo, "gt")] : [undefined, undefined]
    const b = gte ?? gt
    if (b !== undefined) return mkGuard(gte !== undefined ? ">=" : ">", ctx.opnd(b))
  }
  let found: ToctouWhereGuard | undefined
  const visit = (n: import("typescript").Node): void => {
    if (found !== undefined) return
    if (ts.isCallExpression(n) && n.arguments.length >= 2) {
      const name = ts.isIdentifier(unwrapExpr(ts, n.expression)) ? (unwrapExpr(ts, n.expression) as import("typescript").Identifier).text : ""
      if ((name === "gte" || name === "gt") && isColumnRef(ctx, n.arguments[0], field)) found = mkGuard(name === "gte" ? ">=" : ">", ctx.opnd(n.arguments[1]!))
      if ((name === "lte" || name === "lt") && isColumnRef(ctx, n.arguments[1], field)) found = mkGuard(name === "lte" ? ">=" : ">", ctx.opnd(n.arguments[0]!))
    }
    ts.forEachChild(n, visit)
  }
  visit(w.node)
  return found
}

const positiveDelta = (o: ToctouOperand): boolean => (o.kind === "literal" ? (o.value ?? 0) > 0 : o.kind === "param" && o.key !== undefined && !o.key.startsWith("sql:"))
const bindsCasValue = (o: ToctouOperand): boolean => !isLit(o) && !(o.key ?? "").startsWith("sql:")

/** Optimistic CAS: some column `c` is compared for equality with a non-constant bound value in WHERE AND incremented (`c = c + k`, k > 0) in SET. */
export const hasOptimisticCas = (ctx: WriteFactCtx, w: WriteHit): boolean => {
  const { ts } = ctx.an.prog
  const sqlHit = w.sqlCalls.some((sc) =>
    writeFacts(sc).some(({ table, assignments, conjuncts }) =>
      [...assignments].some(([column, value]) => {
        if (value?.kind !== "arithmetic" || value.op !== "+" || !isColumn(value.left, table, column)) return false
        const delta = sqlOperand(ctx, value.right, sc)
        if (delta === undefined || !positiveDelta(delta)) return false
        return conjuncts.some((p) => {
          if (p.kind !== "compare" || p.op !== "=") return false
          const other = isColumn(p.left, table, column) ? p.right : isColumn(p.right, table, column) ? p.left : undefined
          const operand = other !== undefined && !isColumn(other, table, column) ? sqlOperand(ctx, other, sc) : undefined
          return operand !== undefined && bindsCasValue(operand)
        })
      })
    )
  )
  if (sqlHit) return true
  return ormArgs(ctx, w).some(({ m, obj }) => {
    const [tgt, wo] = [writeTarget(ctx, m, obj), whereOf(ctx, m, obj) ?? casWhereFromChain(ctx, w)]
    if (tgt === undefined || wo === undefined) return false
    return tgt.properties.some((p) => {
      const col = propName(ctx, p)
      const v = col !== undefined ? findProp(ctx, tgt, col) : undefined
      if (col === undefined || v === undefined) return false
      const cv = ctx.an.constValue(v)
      const incObj = ts.isObjectLiteralExpression(cv) ? findProp(ctx, cv, "increment") : undefined
      const plus = ts.isBinaryExpression(cv) && cv.operatorToken.kind === ts.SyntaxKind.PlusToken ? cv.right : undefined
      const sd = sqlDelta(ctx, cv, col)
      const delta = incObj !== undefined ? ctx.opnd(incObj) : plus !== undefined ? ctx.opnd(plus) : sd?.sign === "+" ? sd.delta : undefined
      if (delta === undefined || !positiveDelta(delta)) return false
      const we = typeof wo === "function" ? wo(col) : findProp(ctx, wo, col)
      const eqObj = we !== undefined ? objAt(ctx, we) : undefined
      const cmp = eqObj !== undefined ? findProp(ctx, eqObj, "equals") : we
      return cmp !== undefined && !isConstLit(ctx, cmp) && !isColumnRef(ctx, cmp, col) && bindsCasValue(ctx.opnd(cmp))
    })
  })
}
/** Drizzle `.where(eq(t.col, x))` lookup for CAS columns (returns a per-column resolver). */
const casWhereFromChain = (ctx: WriteFactCtx, w: WriteHit): ((col: string) => TsExpression | undefined) | undefined => {
  const { ts } = ctx.an.prog
  const whereLink = ctx.an.callChain(w.node).find((l) => l.name === "where")
  if (whereLink === undefined) return undefined
  return (col) => {
    let hit: TsExpression | undefined
    const visit = (n: import("typescript").Node): void => {
      if (hit !== undefined) return
      if (ts.isCallExpression(n) && ts.isIdentifier(unwrapExpr(ts, n.expression)) && (unwrapExpr(ts, n.expression) as import("typescript").Identifier).text === "eq") {
        if (isColumnRef(ctx, n.arguments[0], col) && n.arguments[1] !== undefined) hit = n.arguments[1]
      }
      ts.forEachChild(n, visit)
    }
    whereLink.call.arguments.forEach(visit)
    return hit
  }
}

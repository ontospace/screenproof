// Write-side TOCTOU facts: SET/ORM write operand, atomic WHERE guard, and optimistic CAS from comment-stripped SQL with bound placeholders.
import { unwrapExpr, type TsExpression } from "../../verify/ast-utils"
import type { ToctouAnalysis, WriteHit } from "./toctou-classify"
import { extractSqlCalls, sanitizeSqlForScan, type SqlCall } from "./toctou-sql"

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

const NUM_RE = /^-?\d+(?:\.\d+)?$/
const SET_RE = /\bSET\b([\s\S]*?)(?:\bWHERE\b|$)/i
const WHERE_RE = /\bWHERE\b([\s\S]*)$/i
const TOK = "([^\\s,;)]+)"
const esc = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")
const colOf = (tok: string): string => (tok.split(".").pop() ?? tok).replace(/["`]/g, "").toLowerCase()

const sqlTokOp = (ctx: WriteFactCtx, tok: string, sc: SqlCall): ToctouOperand => {
  if (NUM_RE.test(tok)) return { kind: "literal", value: Number(tok) }
  const pm = /^\$(\d+)$/.exec(tok)
  const arg = pm?.[1] !== undefined ? sc.params[Number(pm[1]) - 1] : undefined
  return arg !== undefined ? ctx.opnd(arg) : { kind: "param", name: tok, key: `sql:${tok}` }
}
const isLit = (o: ToctouOperand): boolean => o.kind === "literal"
const clause = (sql: string, re: RegExp): string => re.exec(sanitizeSqlForScan(sql))?.[1] ?? ""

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
  const m = sc !== undefined ? /^\s*\$1\s*([+-])\s*(\S+)\s*$/.exec(sanitizeSqlForScan(sc.sql)) : null
  if (sc === undefined || m?.[1] === undefined || m[2] === undefined || !isColumnRef(ctx, sc.params[0], col)) return undefined
  return { sign: m[1] as "+" | "-", delta: sqlTokOp(ctx, m[2], sc) }
}

/** Extract the write op and operand applied to `field` by a SQL `SET`, ORM `data`, or Drizzle `.set()`. */
export const extractWrite = (
  ctx: WriteFactCtx,
  w: WriteHit,
  field: string
): { readonly matched: boolean; readonly writeOp?: ToctouWriteOp; readonly writeOperand?: ToctouOperand } => {
  const { ts } = ctx.an.prog
  if (w.isDelete) return { matched: true, writeOp: "delete" }
  const f = esc(field)
  for (const sc of w.sqlCalls) {
    const set = clause(sc.sql, SET_RE)
    const d = new RegExp(`(?:^|[\\s,])(?:\\w+\\.)?${f}\\s*=\\s*(?:\\w+\\.)?${f}\\s*([+-])\\s*${TOK}`, "i").exec(set)
    if (d?.[2] !== undefined) return { matched: true, writeOp: d[1] === "-" ? "sub" : "add", writeOperand: sqlTokOp(ctx, d[2], sc) }
    const eq = new RegExp(`(?:^|[\\s,])(?:\\w+\\.)?${f}\\s*=\\s*${TOK}`, "i").exec(set)
    if (eq?.[1] !== undefined) return { matched: true, writeOp: "set", writeOperand: sqlTokOp(ctx, eq[1], sc) }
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

/** Extract an atomic `field >= x` / `field > x` WHERE guard on the write (SQL, Prisma `where`, or Drizzle `gte/gt`). */
export const extractWhereGuard = (ctx: WriteFactCtx, w: WriteHit, field: string): ToctouWhereGuard | undefined => {
  const { ts } = ctx.an.prog
  const f = esc(field)
  for (const sc of w.sqlCalls) {
    const where = clause(sc.sql, WHERE_RE)
    const fwd = new RegExp(`(?:^|[\\s(])(?:\\w+\\.)?${f}\\s*(>=|>)\\s*${TOK}`, "i").exec(where)
    if (fwd?.[1] !== undefined && fwd[2] !== undefined) return mkGuard(fwd[1] as ">=" | ">", sqlTokOp(ctx, fwd[2], sc))
    const rev = new RegExp(`(?:^|[\\s(])([^\\s(,;]+)\\s*(<=|<)\\s*(?:\\w+\\.)?${f}\\b`, "i").exec(where)
    if (rev?.[1] !== undefined && rev[2] !== undefined) return mkGuard(rev[2] === "<=" ? ">=" : ">", sqlTokOp(ctx, rev[1], sc))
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
  const sqlHit = w.sqlCalls.some((sc) => {
    const [set, where] = [clause(sc.sql, SET_RE), clause(sc.sql, WHERE_RE)]
    for (const inc of set.matchAll(new RegExp(`(?:^|[\\s,])(?:\\w+\\.)?(\\w+)\\s*=\\s*(?:\\w+\\.)?(\\w+)\\s*\\+\\s*${TOK}`, "gi"))) {
      const [col, self, tok] = [inc[1]?.toLowerCase(), inc[2]?.toLowerCase(), inc[3]]
      if (col === undefined || col !== self || tok === undefined || !positiveDelta(sqlTokOp(ctx, tok, sc))) continue
      const cmpFwd = [...where.matchAll(new RegExp(`(?:^|[\\s(])(?:\\w+\\.)?${esc(col)}\\s*=\\s*${TOK}`, "gi"))].map((c) => c[1])
      const cmpRev = [...where.matchAll(new RegExp(`(?:^|[\\s(])${TOK}\\s*=\\s*(?:\\w+\\.)?${esc(col)}(?=$|[\\s),;])`, "gi"))].map((c) => c[1])
      if ([...cmpFwd, ...cmpRev].some((tok) => tok !== undefined && colOf(tok) !== col && bindsCasValue(sqlTokOp(ctx, tok, sc)))) return true
    }
    return false
  })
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

// Lower SQL and ORM operations to row predicates and updates. Parameters and
// snapshots are explicit terms, independent of SQL placeholder spelling.
import { mapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression } from "../../verify/ast-utils"
import { accessOf, isPooledReceiver, nodeKey, sourceValueOf, stableAccess, type ScalarLiteral } from "./source-identity"
import { lowerSql, sqlColumnIn, type SqlComparison, type SqlPredicate, type SqlScalar, type SqlStatement, type SqlTable } from "./sql-ir"
import type { CallNode, ReadVar, ToctouAnalysis, WriteHit } from "./toctou-classify"
import { extractSqlCalls, type SqlCall } from "./toctou-sql"

export type RowTerm =
  | { readonly kind: "constant"; readonly value: ScalarLiteral }
  | { readonly kind: "input"; readonly key: string; readonly label: string }
  | { readonly kind: "column" | "observed"; readonly column: string }
  | { readonly kind: "arithmetic"; readonly op: "+" | "-"; readonly left: RowTerm; readonly right: RowTerm }

export type RowPredicate =
  | { readonly kind: "compare"; readonly op: SqlComparison; readonly left: RowTerm; readonly right: RowTerm }
  | { readonly kind: "and" | "or"; readonly left: RowPredicate; readonly right: RowPredicate }
  | { readonly kind: "not"; readonly inner: RowPredicate }
  | { readonly kind: "is-null"; readonly value: RowTerm }
  | { readonly kind: "truth"; readonly value: RowTerm }
  | { readonly kind: "exists"; readonly relation: string; readonly condition: RowPredicate }

export interface RowUpdate {
  readonly where?: RowPredicate
  readonly assignments: readonly (readonly [string, RowTerm])[]
}

export interface RelationalSpend {
  readonly readWhere?: RowPredicate
  readonly singleResult?: boolean
  readonly check: RowPredicate
  readonly update: RowUpdate
  readonly lockRead: boolean
  readonly serializable: boolean
  readonly field: string
  readonly limit?: RowTerm
  readonly debit?: RowTerm
}

export interface RowContext {
  readonly an: ToctouAnalysis
  readonly reads: ReadonlyMap<string, ReadVar>
  readonly read: ReadVar
  readonly substitutions?: ReadonlyMap<string, TsExpression>
}

export class UnmodeledRow extends Error {}
const fail = (reason: string): never => {
  throw new UnmodeledRow(reason)
}
export const col = (column: string): RowTerm => ({ kind: "column", column })
export const constant = (value: ScalarLiteral): RowTerm => ({ kind: "constant", value })
const truth = (value: boolean): RowPredicate => ({ kind: "truth", value: constant(value) })
export const compare = (op: SqlComparison, left: RowTerm, right: RowTerm): RowPredicate => ({ kind: "compare", op, left, right })
const join = (kind: "and" | "or", xs: readonly RowPredicate[]): RowPredicate => xs.reduce((left, right) => ({ kind, left, right }) as RowPredicate, truth(kind === "and"))

const numericConstant = (value: ScalarLiteral): RowTerm => {
  if (typeof value === "number" && !Number.isSafeInteger(value)) return fail("value is outside the exact integer model")
  return constant(value)
}

export const rowTerm = async (ctx: RowContext, raw: TsExpression): Promise<RowTerm> => {
  const { prog } = ctx.an
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  const root = ts.isIdentifier(expr) ? await prog.symbolId(expr) : undefined
  const substituted = root !== undefined ? ctx.substitutions?.get(root) : undefined
  if (substituted !== undefined) return await rowTerm({ ...ctx, substitutions: undefined }, substituted)
  const read = await ctx.an.readFieldOf({ kind: "expr", node: expr, path: [] }, ctx.reads)
  if (read !== undefined && read.read.node === ctx.read.node) return { kind: "observed", column: read.field }
  if (ts.isBinaryExpression(expr) && (expr.operatorToken.kind === ts.SyntaxKind.PlusToken || expr.operatorToken.kind === ts.SyntaxKind.MinusToken)) {
    // JavaScript arithmetic is admitted only where replay can keep values in
    // the exact integer domain. SQL arithmetic uses the same lowered operator.
    return { kind: "arithmetic", op: expr.operatorToken.kind === ts.SyntaxKind.PlusToken ? "+" : "-", left: await rowTerm(ctx, expr.left), right: await rowTerm(ctx, expr.right) }
  }
  const value = await sourceValueOf(prog, expr)
  if (value.kind === "literal") return numericConstant(value.value)
  if (value.kind === "evaluation") return fail(`dynamic scalar ${value.label}`)
  return { kind: "input", key: value.key, label: value.label }
}

const sqlTerm = async (ctx: RowContext, sql: SqlCall, table: SqlTable, term: SqlScalar, outer?: SqlTable): Promise<RowTerm> => {
  if (term.kind === "transaction-time") return fail("transaction time is outside the row arithmetic domain")
  if (term.kind === "column") {
    const column = sqlColumnIn(term, table)
    if (column !== undefined) return col(column)
    const correlated = outer !== undefined ? sqlColumnIn(term, outer) : undefined
    // Prefix correlated names so a nested predicate cannot turn into a
    // constraint on the outer balance column.
    return correlated !== undefined ? col(`outer.${correlated}`) : fail(`column ${term.path.join(".")} has an unresolved relation`)
  }
  if (term.kind === "parameter") {
    const expr = sql.params[term.index]
    return expr === undefined ? fail(`SQL parameter $${term.index + 1} has no source binding`) : await rowTerm(ctx, expr)
  }
  if (term.kind === "arithmetic")
    return { kind: "arithmetic", op: term.op, left: await sqlTerm(ctx, sql, table, term.left, outer), right: await sqlTerm(ctx, sql, table, term.right, outer) }
  return term.kind === "null" ? constant(null) : constant(term.value)
}

const sqlPredicate = async (ctx: RowContext, sql: SqlCall, table: SqlTable, p: SqlPredicate, outer?: SqlTable): Promise<RowPredicate> => {
  switch (p.kind) {
    case "compare":
      return compare(p.op, await sqlTerm(ctx, sql, table, p.left, outer), await sqlTerm(ctx, sql, table, p.right, outer))
    case "truth":
    case "is-null":
      return { kind: p.kind, value: await sqlTerm(ctx, sql, table, p.value, outer) }
    case "not":
      return { kind: "not", inner: await sqlPredicate(ctx, sql, table, p.inner, outer) }
    case "and":
    case "or":
      return { kind: p.kind, left: await sqlPredicate(ctx, sql, table, p.left, outer), right: await sqlPredicate(ctx, sql, table, p.right, outer) }
    case "exists":
      if (outer !== undefined || p.select.table.name === table.name || p.select.lock) return fail("nested or self-referencing SQL EXISTS or locking subquery")
      return {
        kind: "exists",
        relation: p.select.table.name,
        condition: p.select.where === undefined ? truth(true) : await sqlPredicate(ctx, sql, p.select.table, p.select.where, table),
      }
  }
}

const statementOf = (sql: SqlCall): SqlStatement => {
  const lowering = lowerSql(sql)
  if (lowering.status === "statement") return lowering.statement
  return fail(lowering.status === "fragment" ? "dynamic SQL statement" : lowering.reason)
}

const sqlCallOf = (ctx: RowContext, node: CallNode, calls: readonly SqlCall[]): SqlCall | undefined => {
  const matching = calls.filter((sql) => sql.node === node || ctx.an.prog.ts.isTaggedTemplateExpression(sql.node))
  if (matching.length > 1) return fail("multiple SQL operations at one call site")
  return matching[0]
}

const object = async (ctx: RowContext, node: TsExpression | undefined): Promise<ReadonlyMap<string, TsExpression>> => {
  if (node === undefined) return new Map()
  const { ts } = ctx.an.prog
  const expr = await ctx.an.constValue(node)
  if (!ts.isObjectLiteralExpression(expr)) return fail(`dynamic ORM object ${node.getText()}`)
  const props = new Map<string, TsExpression>()
  for (const p of expr.properties) {
    if (ts.isSpreadAssignment(p)) {
      for (const [key, value] of await object(ctx, p.expression)) props.set(key, value)
    } else if (ts.isShorthandPropertyAssignment(p)) props.set(p.name.text, p.name)
    else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteralLike(p.name))) props.set(p.name.text, p.initializer)
    else return fail(`dynamic ORM key ${p.getText()}`)
  }
  return props
}

const ORM_FILTER_OPS: Readonly<Record<string, SqlComparison>> = { equals: "=", lt: "<", lte: "<=", gt: ">", gte: ">=" }
const ormFilter = async (ctx: RowContext, field: string, raw: TsExpression): Promise<RowPredicate> => {
  const { ts } = ctx.an.prog
  const expr = await ctx.an.constValue(raw)
  if (!ts.isObjectLiteralExpression(expr)) return compare("=", col(field), await rowTerm(ctx, raw))
  return join(
    "and",
    await mapAsync([...(await object(ctx, expr))], async ([key, value]) => {
      const op = ORM_FILTER_OPS[key]
      if (op !== undefined) return compare(op, col(field), await rowTerm(ctx, value))
      if (key === "not") return { kind: "not", inner: await ormFilter(ctx, field, value) }
      if ((key === "in" || key === "notIn") && ts.isArrayLiteralExpression(value)) {
        const inner = join("or", await mapAsync(value.elements, async (el) => compare("=", col(field), await rowTerm(ctx, el))))
        return key === "in" ? inner : { kind: "not", inner }
      }
      return fail(`ORM field filter ${key}`)
    })
  )
}

const ormWhere = async (ctx: RowContext, raw: TsExpression): Promise<RowPredicate> =>
  join(
    "and",
    await mapAsync([...(await object(ctx, raw))], async ([key, value]) => {
      if (key !== "AND" && key !== "OR" && key !== "NOT") return await ormFilter(ctx, key, value)
      const expr = await ctx.an.constValue(value)
      const parts = ctx.an.prog.ts.isArrayLiteralExpression(expr) ? expr.elements : [expr]
      const nodes = await mapAsync(parts, async (p) => await ormWhere(ctx, p))
      return key === "NOT"
        ? join(
            "and",
            nodes.map((inner) => ({ kind: "not", inner }))
          )
        : join(key === "AND" ? "and" : "or", nodes)
    })
  )

const DRIZZLE_FILTER_OPS: Readonly<Record<string, SqlComparison>> = { eq: "=", ne: "!=", lt: "<", lte: "<=", gt: ">", gte: ">=" }
const drizzleWhere = async (ctx: RowContext, raw: TsExpression, table: TsExpression): Promise<RowPredicate> => {
  const { prog } = ctx.an
  const { ts } = prog
  const expr = await ctx.an.constValue(raw)
  if (!ts.isCallExpression(expr)) return fail(`dynamic Drizzle predicate ${expr.getText()}`)
  const name = ts.isIdentifier(expr.expression) ? expr.expression.text : accessOf(prog, expr.expression)?.key
  if (name === "and" || name === "or") return join(name, await mapAsync(expr.arguments, async (part) => await drizzleWhere(ctx, part, table)))
  if (name === "not" && expr.arguments.length === 1) return { kind: "not", inner: await drizzleWhere(ctx, expr.arguments[0]!, table) }
  const operator = name !== undefined ? DRIZZLE_FILTER_OPS[name] : undefined
  if (operator === undefined || expr.arguments.length !== 2) return fail(`Drizzle filter ${name ?? expr.getText()}`)
  const tableKey = await stableAccess(prog, table)
  const term = async (arg: TsExpression): Promise<RowTerm> => {
    const ref = accessOf(prog, arg)
    return ref !== undefined && tableKey !== undefined && (await stableAccess(prog, ref.object)) === tableKey ? col(ref.key) : await rowTerm(ctx, arg)
  }
  return compare(operator, await term(expr.arguments[0]!), await term(expr.arguments[1]!))
}

const getWhere = async (ctx: RowContext, call: CallNode, table?: TsExpression): Promise<RowPredicate | undefined> => {
  if (table !== undefined) {
    const chainWhere = ctx.an.callChain(call).find((c) => c.name === "where")?.call.arguments[0]
    return chainWhere === undefined ? undefined : await drizzleWhere(ctx, chainWhere, table)
  }
  const where = (await object(ctx, call.arguments[0])).get("where")
  return where !== undefined ? await ormWhere(ctx, where) : undefined
}

export const lowerReadWhere = async (ctx: RowContext): Promise<RowPredicate | undefined> => {
  const read = ctx.read
  const sql = sqlCallOf(ctx, read.node, read.sqlCalls)
  if (sql !== undefined) {
    const statement = statementOf(sql)
    if (statement.kind !== "select") return fail("SQL SELECT has unsupported clauses")
    return statement.where !== undefined ? await sqlPredicate(ctx, sql, statement.table, statement.where) : undefined
  }
  const chain = ctx.an.callChain(read.node)
  const from = chain.find((link) => link.name === "from")
  return await getWhere(ctx, read.node, from?.call.arguments[0])
}

const ormAssignments = async (ctx: RowContext, w: WriteHit, field: string): Promise<readonly (readonly [string, RowTerm])[]> => {
  const { ts } = ctx.an.prog
  const chain = ctx.an.callChain(w.node)
  const set = chain.find((link) => link.name === "set")
  const data = set?.call.arguments[0] ?? (await object(ctx, w.node.arguments[0])).get("data")
  if (data === undefined) return fail("missing ORM update data")
  const values = await object(ctx, data)
  if (!values.has(field)) return fail(`missing exact update column ${field}`)
  return await mapAsync([...values], async ([column, raw]) => {
    const value = await ctx.an.constValue(raw)
    if (ts.isObjectLiteralExpression(value)) {
      const ops = await object(ctx, value)
      if (ops.size !== 1) return fail(`dynamic ORM update on ${column}`)
      const setValue = ops.get("set")
      if (setValue !== undefined) return [column, await rowTerm(ctx, setValue)]
      const dec = ops.get("decrement")
      const delta = dec ?? ops.get("increment")
      if (delta !== undefined) return [column, { kind: "arithmetic", op: dec !== undefined ? "-" : "+", left: col(column), right: await rowTerm(ctx, delta) }]
      return fail(`unsupported ORM update on ${column}`)
    }
    if (set !== undefined && ts.isTaggedTemplateExpression(value)) {
      const table = ctx.an.callChain(w.node).find((link) => link.name === "update")?.call.arguments[0]
      const fragment = extractSqlCalls(ts, value)[0]
      const lowering = fragment !== undefined ? lowerSql(fragment) : undefined
      const delta = lowering?.status === "fragment" ? lowering.expression : undefined
      const base = fragment?.params[0] !== undefined ? accessOf(ctx.an.prog, fragment.params[0]) : undefined
      const objectRef = table !== undefined ? await stableAccess(ctx.an.prog, table) : undefined
      if (
        delta?.kind === "arithmetic" &&
        delta.left.kind === "parameter" &&
        delta.left.index === 0 &&
        delta.right.kind === "parameter" &&
        base?.key === column &&
        objectRef !== undefined &&
        (await stableAccess(ctx.an.prog, base.object)) === objectRef
      ) {
        const operand = fragment?.params[delta.right.index]
        if (operand !== undefined) return [column, { kind: "arithmetic", op: delta.op, left: col(column), right: await rowTerm(ctx, operand) }]
      }
      return fail("unsupported Drizzle SQL assignment")
    }
    return [column, await rowTerm(ctx, value)]
  })
}

export const lowerRowUpdate = async (ctx: RowContext, w: WriteHit, field: string): Promise<RowUpdate> => {
  const sql = sqlCallOf(ctx, w.node, w.sqlCalls)
  if (sql !== undefined) {
    const statement = statementOf(sql)
    if (statement.kind !== "update" && statement.kind !== "delete") return fail("SQL UPDATE/DELETE has unsupported clauses")
    const assignments = await mapAsync([...statement.assignments], async ([key, value]) => [key, await sqlTerm(ctx, sql, statement.table, value)] as const)
    if (statement.kind === "update" && !statement.assignments.has(field)) return fail(`missing exact SQL update column ${field}`)
    return { assignments, ...(statement.where !== undefined ? { where: await sqlPredicate(ctx, sql, statement.table, statement.where) } : {}) }
  }
  const chain = ctx.an.callChain(w.node)
  const table = chain.some((part) => part.name === "set") ? chain.find((part) => part.name === "update")?.call.arguments[0] : undefined
  const where = await getWhere(ctx, w.node, table)
  return { assignments: w.isDelete ? [] : await ormAssignments(ctx, w, field), ...(where !== undefined ? { where } : {}) }
}

export const identityOfReceiver = async (an: ToctouAnalysis, call: CallNode, delegate: boolean): Promise<string | undefined> => {
  const { prog } = an
  const last = an.callChain(call).at(-1)?.call ?? call
  const access = accessOf(prog, last.expression)
  const object = delegate && access !== undefined ? accessOf(prog, access.object)?.object : access?.object
  if (object === undefined) return undefined
  if (await isPooledReceiver(prog, object)) return nodeKey(call)
  return (await stableAccess(prog, object)) ?? (object.kind === prog.ts.SyntaxKind.CallExpression ? nodeKey(object) : undefined)
}

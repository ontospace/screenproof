// PostgreSQL statement fragment used by the DB workflow models, lowered from the
// libpg-query tree. The lowering is an allow-list: a clause without a model
// gives a reason, never a simplified statement.
import { parseSql, type SqlAst } from "../../lang/sql/parser"
import { dialectConflict, type SqlDialect } from "./sql-dialect"

export type SqlScalar =
  | { readonly kind: "transaction-time" }
  | { readonly kind: "column"; readonly path: readonly string[] }
  | { readonly kind: "parameter"; readonly index: number }
  | { readonly kind: "integer"; readonly value: number }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "boolean"; readonly value: boolean }
  | { readonly kind: "null" }
  | { readonly kind: "arithmetic"; readonly op: "+" | "-"; readonly left: SqlScalar; readonly right: SqlScalar }

export type SqlComparison = "=" | "!=" | "<" | "<=" | ">" | ">="
export type SqlPredicate =
  | { readonly kind: "compare"; readonly op: SqlComparison; readonly left: SqlScalar; readonly right: SqlScalar }
  | { readonly kind: "is-null"; readonly value: SqlScalar }
  | { readonly kind: "not"; readonly inner: SqlPredicate }
  | { readonly kind: "and" | "or"; readonly left: SqlPredicate; readonly right: SqlPredicate }
  | { readonly kind: "exists"; readonly select: SqlSelect }
  | { readonly kind: "truth"; readonly value: SqlScalar }

export interface SqlTable {
  readonly name: string
  readonly alias?: string
}

export interface SqlSelect {
  readonly kind: "select"
  readonly table: SqlTable
  readonly fields: readonly SqlScalar[]
  readonly where?: SqlPredicate
  readonly lock: boolean
}

export interface SqlWrite {
  readonly kind: "update" | "delete"
  readonly table: SqlTable
  readonly assignments: ReadonlyMap<string, SqlScalar>
  readonly where?: SqlPredicate
}

export interface SqlInsert {
  readonly kind: "insert"
  readonly table: SqlTable
  readonly values: ReadonlyMap<string, SqlScalar>
  readonly returnsRows: boolean
  readonly conflict?: { readonly columns: readonly string[]; readonly action: "nothing" }
}

type Control = "begin" | "commit" | "rollback" | "serializable"
export type SqlStatement = SqlSelect | SqlWrite | SqlInsert | { readonly kind: Control }
/** One data change anywhere in the text, including inside a CTE or an ON CONFLICT clause. */
export interface SqlWriteFact {
  readonly kind: "insert" | "update" | "delete" | "merge"
  readonly table: SqlTable
  /** Assigned columns. The value is undefined when its expression has no model. */
  readonly assignments: ReadonlyMap<string, SqlScalar | undefined>
  /** Top-level AND operands of the WHERE clause that have a model. */
  readonly conjuncts: readonly SqlPredicate[]
}

export type SqlLowering =
  | { readonly status: "statement"; readonly statement: SqlStatement; readonly writes: readonly SqlWriteFact[] }
  /** Valid PostgreSQL that the IR does not model. */
  | {
      readonly status: "unsupported"
      readonly reason: string
      readonly writes: readonly SqlWriteFact[]
      readonly selects: boolean
      readonly control: boolean
      /** The client can read the text in another way than PostgreSQL. */
      readonly ambiguous?: boolean
      /** The only relation in the text, or undefined when there are several or none. */
      readonly table?: string
    }
  /** An SQL expression from a `sql` tag that other code embeds in a statement. */
  | { readonly status: "fragment"; readonly expression?: SqlScalar }
  /** The PostgreSQL parser rejects the text, so its effects are unknown. */
  | { readonly status: "unparsed"; readonly reason: string }

export interface SqlText {
  readonly sql: string
  /** Number of template substitutions, when the text comes from a template. */
  readonly holes?: number
  readonly isFragment?: boolean
  /** Dialect of the client that runs the text. The default is an unresolved client. */
  readonly dialect?: SqlDialect
}

const unsupported = (what: string): never => {
  throw new Error(`unsupported SQL ${what}`)
}
const asAst = (value: unknown): SqlAst => (typeof value === "object" && value !== null ? (value as SqlAst) : {})
const listOf = (value: unknown): readonly SqlAst[] => (Array.isArray(value) ? value.map(asAst) : [])
const textOf = (value: unknown): string => (typeof value === "string" ? value : unsupported("name"))
const nodeOf = (value: unknown): readonly [string, SqlAst] => {
  const entry = Object.entries(asAst(value))[0]
  return entry === undefined ? unsupported("empty node") : [entry[0], asAst(entry[1])]
}
const bodyOf = (value: unknown, kind: string): SqlAst => {
  const [actual, body] = nodeOf(value)
  return actual === kind ? body : unsupported(actual)
}
/** Reject each key that the lowering does not read, and each defaulted key with another value. */
const only = (kind: string, body: SqlAst, read: readonly string[], defaults: SqlAst = {}): void => {
  for (const [key, value] of Object.entries(body)) {
    if (key.endsWith("location") || read.includes(key) || (key in defaults && defaults[key] === value)) continue
    unsupported(`${kind} ${key}`)
  }
}
const stringOf = (value: unknown): string => textOf(bodyOf(value, "String").sval ?? "")

const tableOf = (body: SqlAst): SqlTable => {
  only("relation", body, ["catalogname", "schemaname", "relname", "alias", "inh"], { relpersistence: "p" })
  if (body.inh !== true) unsupported("ONLY")
  const name = [body.catalogname, body.schemaname, body.relname].filter((part) => part !== undefined).join(".")
  if (body.alias === undefined) return { name }
  const alias = asAst(body.alias)
  only("alias", alias, ["aliasname"])
  return { name, alias: textOf(alias.aliasname) }
}

const constantOf = (body: SqlAst): SqlScalar => {
  only("constant", body, ["isnull", "ival", "fval", "sval", "boolval"])
  if (body.isnull === true) return { kind: "null" }
  if (body.sval !== undefined) return { kind: "string", value: textOf(asAst(body.sval).sval ?? "") }
  if (body.boolval !== undefined) return { kind: "boolean", value: asAst(body.boolval).boolval === true }
  // A zero value has no field in the protobuf JSON. Integers above 32 bits arrive as decimal text.
  const raw = body.ival !== undefined ? (asAst(body.ival).ival ?? 0) : asAst(body.fval).fval
  const value = Number(raw)
  return Number.isSafeInteger(value) && String(value) === String(raw) ? { kind: "integer", value } : unsupported("number outside the safe-integer model")
}

const operatorOf = (body: SqlAst): string => {
  only("operator", body, ["name", "lexpr", "rexpr"], { kind: "AEXPR_OP" })
  const names = listOf(body.name)
  return names.length === 1 && body.lexpr !== undefined && body.rexpr !== undefined ? stringOf(names[0]) : unsupported("operator")
}

const scalarOf = (value: unknown): SqlScalar => {
  const [kind, body] = nodeOf(value)
  switch (kind) {
    case "A_Const":
      return constantOf(body)
    case "ParamRef":
      only("parameter", body, ["number"])
      return { kind: "parameter", index: Number(body.number ?? 0) - 1 }
    case "ColumnRef":
      only("column", body, ["fields"])
      return { kind: "column", path: listOf(body.fields).map(stringOf) }
    case "SQLValueFunction":
      only("value function", body, [], { op: "SVFOP_CURRENT_TIMESTAMP", typmod: -1 })
      return { kind: "transaction-time" }
    case "FuncCall": {
      only("function call", body, ["funcname"], { funcformat: "COERCE_EXPLICIT_CALL" })
      const name = listOf(body.funcname).map(stringOf).join(".")
      return name === "now" || name === "transaction_timestamp" ? { kind: "transaction-time" } : unsupported(`function ${name}`)
    }
    case "A_Expr": {
      const op = operatorOf(body)
      return op === "+" || op === "-" ? { kind: "arithmetic", op, left: scalarOf(body.lexpr), right: scalarOf(body.rexpr) } : unsupported(`operator ${op}`)
    }
    default:
      return unsupported(`expression ${kind}`)
  }
}

const COMPARISONS: Readonly<Record<string, SqlComparison>> = { "=": "=", "<>": "!=", "<": "<", "<=": "<=", ">": ">", ">=": ">=" }

const predicateOf = (value: unknown): SqlPredicate => {
  const [kind, body] = nodeOf(value)
  if (kind === "BoolExpr") {
    only("boolean expression", body, ["boolop", "args"])
    const args = listOf(body.args).map(predicateOf)
    if (body.boolop === "NOT_EXPR" && args.length === 1) return { kind: "not", inner: args[0]! }
    const op = body.boolop === "AND_EXPR" ? "and" : body.boolop === "OR_EXPR" ? "or" : unsupported("boolean operator")
    return args.reduce((left, right) => ({ kind: op, left, right }))
  }
  if (kind === "NullTest") {
    only("null test", body, ["arg", "nulltesttype"])
    const inner = { kind: "is-null", value: scalarOf(body.arg) } as const
    return body.nulltesttype === "IS_NULL" ? inner : body.nulltesttype === "IS_NOT_NULL" ? { kind: "not", inner } : unsupported("null test")
  }
  if (kind === "SubLink") {
    only("subquery", body, ["subselect"], { subLinkType: "EXISTS_SUBLINK" })
    if (body.subLinkType !== "EXISTS_SUBLINK") unsupported("subquery")
    return { kind: "exists", select: selectOf(bodyOf(body.subselect, "SelectStmt")) }
  }
  if (kind === "A_Expr") {
    const op = COMPARISONS[operatorOf(body)]
    if (op !== undefined) return { kind: "compare", op, left: scalarOf(body.lexpr), right: scalarOf(body.rexpr) }
  }
  return { kind: "truth", value: scalarOf(value) }
}

/** Unaliased output columns. `*` alone gives an empty list. */
const outputOf = (value: unknown): readonly SqlScalar[] => {
  const targets = listOf(value).map((target) => {
    const body = bodyOf(target, "ResTarget")
    only("output column", body, ["val"])
    return body.val
  })
  const [kind, first] = nodeOf(targets[0])
  const fields = listOf(first.fields)
  if (targets.length === 1 && kind === "ColumnRef" && fields.length === 1 && "A_Star" in fields[0]!) return []
  return targets.map(scalarOf)
}

const whereOf = (body: SqlAst): { readonly where?: SqlPredicate } => (body.whereClause === undefined ? {} : { where: predicateOf(body.whereClause) })
const PLAIN_SELECT = { limitOption: "LIMIT_OPTION_DEFAULT", op: "SETOP_NONE" }

const lockOf = (value: unknown): boolean => {
  const clauses = listOf(value)
  if (clauses.length === 0) return false
  const body = bodyOf(clauses[0], "LockingClause")
  only("locking clause", body, ["strength"], { waitPolicy: "LockWaitBlock" })
  if (clauses.length !== 1 || (body.strength !== "LCS_FORUPDATE" && body.strength !== "LCS_FORNOKEYUPDATE")) unsupported("lock strength")
  return true
}

const selectOf = (body: SqlAst): SqlSelect => {
  only("SELECT", body, ["targetList", "fromClause", "whereClause", "lockingClause"], PLAIN_SELECT)
  const from = listOf(body.fromClause)
  if (from.length !== 1) unsupported("FROM clause")
  return { kind: "select", table: tableOf(bodyOf(from[0], "RangeVar")), fields: outputOf(body.targetList), ...whereOf(body), lock: lockOf(body.lockingClause) }
}

const returningOf = (value: unknown): boolean => {
  if (value === undefined) return false
  const clause = asAst(value)
  only("RETURNING", clause, ["exprs"])
  outputOf(clause.exprs)
  return true
}

const columnOf = (target: SqlAst): readonly [string, unknown] => {
  const body = bodyOf(target, "ResTarget")
  only("target column", body, ["name", "val"])
  return [textOf(body.name), body.val]
}

const writeOf = (kind: "update" | "delete", body: SqlAst): SqlWrite => {
  only(kind.toUpperCase(), body, ["relation", "whereClause", "returningClause", ...(kind === "update" ? ["targetList"] : [])])
  returningOf(body.returningClause)
  const assignments = new Map(listOf(body.targetList).map((target) => [columnOf(target)[0], scalarOf(columnOf(target)[1])] as const))
  return { kind, table: tableOf(asAst(body.relation)), assignments, ...whereOf(body) }
}

const conflictOf = (value: unknown): SqlInsert["conflict"] => {
  if (value === undefined) return undefined
  const clause = asAst(value)
  only("ON CONFLICT", clause, ["infer"], { action: "ONCONFLICT_NOTHING" })
  const infer = asAst(clause.infer)
  only("conflict target", infer, ["indexElems"])
  const columns = listOf(infer.indexElems).map((element) => {
    const body = bodyOf(element, "IndexElem")
    only("conflict column", body, ["name"], { ordering: "SORTBY_DEFAULT", nulls_ordering: "SORTBY_NULLS_DEFAULT" })
    return textOf(body.name)
  })
  return { columns, action: "nothing" }
}

const insertOf = (body: SqlAst): SqlInsert => {
  only("INSERT", body, ["relation", "cols", "selectStmt", "onConflictClause", "returningClause"], { override: "OVERRIDING_NOT_SET" })
  const source = bodyOf(body.selectStmt, "SelectStmt")
  only("INSERT source", source, ["valuesLists"], PLAIN_SELECT)
  const rows = listOf(source.valuesLists)
  const items = rows.length === 1 ? listOf(bodyOf(rows[0], "List").items) : unsupported("multi-row INSERT")
  const columns = listOf(body.cols).map((target) => columnOf(target)[0])
  if (columns.length === 0 || columns.length !== items.length) unsupported("INSERT column list")
  const conflict = conflictOf(body.onConflictClause)
  return {
    kind: "insert",
    table: tableOf(asAst(body.relation)),
    values: new Map(columns.map((column, index) => [column, scalarOf(items[index])])),
    returnsRows: returningOf(body.returningClause),
    ...(conflict === undefined ? {} : { conflict }),
  }
}

const TRANSACTION_KINDS: Readonly<Record<string, Control>> = {
  TRANS_STMT_BEGIN: "begin",
  TRANS_STMT_START: "begin",
  TRANS_STMT_COMMIT: "commit",
  TRANS_STMT_ROLLBACK: "rollback",
}

const isolationOf = (body: SqlAst): SqlStatement => {
  only("SET", body, ["args", "is_local", "jumble_args"], { kind: "VAR_SET_MULTI", name: "TRANSACTION" })
  const args = listOf(body.args)
  const option = args.length === 1 ? bodyOf(args[0], "DefElem") : unsupported("SET TRANSACTION options")
  only("SET TRANSACTION", option, ["arg"], { defname: "transaction_isolation", defaction: "DEFELEM_UNSPEC" })
  const level = constantOf(bodyOf(option.arg, "A_Const"))
  return level.kind === "string" && level.value === "serializable" ? { kind: "serializable" } : unsupported("isolation level")
}

const statementOf = (ast: SqlAst): SqlStatement => {
  const [kind, body] = nodeOf(ast)
  switch (kind) {
    case "SelectStmt":
      return selectOf(body)
    case "UpdateStmt":
      return writeOf("update", body)
    case "DeleteStmt":
      return writeOf("delete", body)
    case "InsertStmt":
      return insertOf(body)
    case "TransactionStmt": {
      only("transaction command", body, ["kind"])
      const control = TRANSACTION_KINDS[textOf(body.kind)]
      return control === undefined ? unsupported("transaction command") : { kind: control }
    }
    case "VariableSetStmt":
      return isolationOf(body)
    default:
      return unsupported(`statement ${kind}`)
  }
}

const attempt = <T>(read: () => T): T | undefined => {
  try {
    return read()
  } catch {
    return undefined
  }
}

const WRITE_KINDS: Readonly<Record<string, SqlWriteFact["kind"]>> = { InsertStmt: "insert", UpdateStmt: "update", DeleteStmt: "delete", MergeStmt: "merge" }

const writeFactOf = (kind: SqlWriteFact["kind"], body: SqlAst): SqlWriteFact => {
  const relation = asAst(body.relation)
  const source = kind === "insert" ? asAst(body.onConflictClause) : body
  const assignments = new Map<string, SqlScalar | undefined>()
  for (const target of listOf(source.targetList)) {
    const { name } = asAst(target.ResTarget)
    if (typeof name === "string")
      assignments.set(
        name,
        attempt(() => scalarOf(columnOf(target)[1]))
      )
  }
  const where = asAst(source.whereClause)
  const and = asAst(where.BoolExpr)
  const operands = source.whereClause === undefined ? [] : and.boolop === "AND_EXPR" ? listOf(and.args) : [where]
  return {
    kind,
    table: attempt(() => tableOf(relation)) ?? { name: String(relation.relname ?? "") },
    assignments,
    conjuncts: operands.flatMap((operand) => attempt(() => [predicateOf(operand)]) ?? []),
  }
}

interface SqlEffects {
  readonly writes: SqlWriteFact[]
  readonly tables: Set<string>
  selects: boolean
  control: boolean
}

const collectEffects = (value: unknown, out: SqlEffects): void => {
  if (Array.isArray(value)) {
    for (const item of value) collectEffects(item, out)
    return
  }
  for (const [kind, child] of Object.entries(asAst(value))) {
    const write = WRITE_KINDS[kind]
    if (write !== undefined) out.writes.push(writeFactOf(write, asAst(child)))
    if (kind === "SelectStmt") out.selects = true
    if (kind === "TransactionStmt") out.control = true
    if (kind === "RangeVar" || kind === "relation") out.tables.add(attempt(() => tableOf(asAst(child)).name) ?? String(asAst(child).relname ?? ""))
    collectEffects(child, out)
  }
}

const fragmentOf = (text: SqlText): SqlLowering | undefined => {
  const parsed = parseSql(`SELECT ${text.sql}`, text.holes)
  if (!parsed.ok || parsed.statements.length !== 1) return undefined
  return attempt(() => {
    const body = bodyOf(parsed.statements[0], "SelectStmt")
    only("fragment", body, ["targetList"], PLAIN_SELECT)
    if (dialectConflict(parsed.statements, parsed.tokens, text.dialect ?? "unresolved") !== undefined) return { status: "fragment" }
    const expression = attempt(() => outputOf(body.targetList))
    return { status: "fragment", ...(expression?.length === 1 ? { expression: expression[0]! } : {}) }
  })
}

const lower = (text: SqlText): SqlLowering => {
  const parsed = parseSql(text.sql, text.holes)
  if (!parsed.ok) return (text.isFragment === true ? fragmentOf(text) : undefined) ?? { status: "unparsed", reason: parsed.reason }
  const effects: SqlEffects = { writes: [], tables: new Set(), selects: false, control: false }
  collectEffects(parsed.statements, effects)
  const { writes, selects, control, tables } = effects
  const conflict = dialectConflict(parsed.statements, parsed.tokens, text.dialect ?? "unresolved")
  const table = tables.size === 1 ? [...tables][0] : undefined
  const known = { writes, selects, ...(table === undefined ? {} : { table }) }
  if (conflict !== undefined) return { status: "unsupported", reason: conflict.reason, ...known, control: control || conflict.hidden, ambiguous: true }
  try {
    const statement = parsed.statements.length === 1 ? statementOf(parsed.statements[0]!) : unsupported("multiple statements")
    return { status: "statement", statement, writes }
  } catch (error) {
    return { status: "unsupported", reason: (error as Error).message, ...known, control }
  }
}

const CACHE_LIMIT = 4096
const cache = new Map<string, SqlLowering>()

/** Lower SQL text to the workflow IR. `loadSqlParser()` must have settled. */
export const lowerSql = (text: SqlText): SqlLowering => {
  const key = `${text.dialect ?? ""}:${text.holes ?? ""}:${text.isFragment === true}:${text.sql}`
  const hit = cache.get(key)
  if (hit !== undefined) return hit
  const lowered = lower(text)
  if (cache.size >= CACHE_LIMIT) cache.clear()
  cache.set(key, lowered)
  return lowered
}

export const sqlColumnIn = (value: SqlScalar, table: SqlTable): string | undefined =>
  value.kind === "column" && (value.path.length === 1 || [table.name, table.alias, table.name.split(".").at(-1)].includes(value.path.slice(0, -1).join(".")))
    ? value.path.at(-1)
    : undefined

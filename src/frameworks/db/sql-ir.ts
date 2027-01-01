// PostgreSQL statement fragment used by the DB workflow models. SQL names and
// values remain separate, so strings, comments and nested clauses cannot
// manufacture a transaction command, lock, or top-level predicate.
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
type Token = { readonly kind: "word" | "identifier" | "string" | "number" | "parameter" | "symbol"; readonly text: string }
const COMPARISONS = new Set<string>(["=", "<>", "!=", "<", "<=", ">", ">="])
const COLUMN_BOUNDARIES = new Set(["set", "where", "for", "returning", "on", "values", "join", "order", "limit", "group", "having"])

const lex = (sql: string): readonly Token[] => {
  const tokens: Token[] = []
  let cursor = 0
  let positional = 0
  while (cursor < sql.length) {
    const rest = sql.slice(cursor)
    const skip = /^(?:\s+|--[^\r\n]*)/.exec(rest)
    if (skip !== null) {
      cursor += skip[0].length
      continue
    }
    if (rest.startsWith("/*")) {
      cursor += 2
      let depth = 1
      while (cursor < sql.length && depth > 0) {
        const pair = sql.slice(cursor, cursor + 2)
        if (pair === "/*" || pair === "*/") {
          depth += pair === "/*" ? 1 : -1
          cursor += 2
        } else cursor += 1
      }
      if (depth !== 0) throw new Error("Unterminated SQL comment")
      continue
    }
    const dollar = /^\$(?:[a-zA-Z_][a-zA-Z_0-9]*)?\$/.exec(rest)
    if (dollar !== null) {
      const end = rest.indexOf(dollar[0], dollar[0].length)
      if (end < 0) throw new Error("Unterminated SQL dollar quote")
      tokens.push({ kind: "string", text: rest.slice(dollar[0].length, end) })
      cursor += end + dollar[0].length
      continue
    }
    const string = /^'(?:''|[^'])*'/.exec(rest)
    const identifier = /^"(?:""|[^"])*"/.exec(rest)
    const parameter = /^\$[1-9][0-9]*/.exec(rest)
    const number = /^[0-9]+/.exec(rest)
    const word = /^[a-zA-Z_][a-zA-Z_0-9$]*/.exec(rest)
    const symbol = /^(?:<=|>=|<>|!=|[?*(),.;=<>+-])/.exec(rest)
    const match = string ?? identifier ?? parameter ?? number ?? word ?? symbol
    if (match === null) throw new Error(`Unsupported SQL token at offset ${cursor}`)
    const raw = match[0]
    const token =
      string !== null
        ? ({ kind: "string", text: raw.slice(1, -1).replaceAll("''", "'") } as const)
        : identifier !== null
          ? ({ kind: "identifier", text: raw.slice(1, -1).replaceAll('""', '"') } as const)
          : parameter !== null || raw === "?"
            ? ({ kind: "parameter", text: raw === "?" ? String(++positional) : raw.slice(1) } as const)
            : number !== null
              ? ({ kind: "number", text: raw } as const)
              : word !== null
                ? ({ kind: "word", text: raw.toLowerCase() } as const)
                : ({ kind: "symbol", text: raw } as const)
    tokens.push(token)
    cursor += raw.length
  }
  return tokens
}

class Parser {
  private cursor = 0
  constructor(private readonly tokens: readonly Token[]) {}
  private token(): Token | undefined {
    return this.tokens[this.cursor]
  }
  private take(text: string): boolean {
    const token = this.token()
    if ((token?.kind !== "word" && token?.kind !== "symbol") || token.text !== text) return false
    this.cursor += 1
    return true
  }
  private require(text: string): void {
    if (!this.take(text)) throw new Error(`Expected SQL ${text}`)
  }
  private name(): string {
    const token = this.token()
    if (token?.kind !== "word" && token?.kind !== "identifier") throw new Error("Expected SQL name")
    this.cursor += 1
    return token.text
  }
  private path(): readonly string[] {
    const out = [this.name()]
    while (this.take(".")) out.push(this.name())
    return out
  }
  private list<T>(read: () => T): readonly T[] {
    const out = [read()]
    while (this.take(",")) out.push(read())
    return out
  }
  private table(): SqlTable {
    const name = this.path().join(".")
    const token = this.token()
    if (this.take("as") || token?.kind === "identifier" || (token?.kind === "word" && !COLUMN_BOUNDARIES.has(token.text))) {
      return { name, alias: this.name() }
    }
    return { name }
  }
  private atom(): SqlScalar {
    if (this.take("(")) {
      const inner = this.scalar()
      this.require(")")
      return inner
    }
    const negative = this.take("-")
    const token = this.token()
    if (token?.kind === "number") {
      this.cursor += 1
      const value = Number(token.text) * (negative ? -1 : 1)
      if (!Number.isSafeInteger(value)) throw new Error("SQL number is outside the safe-integer model")
      return { kind: "integer", value }
    }
    if (negative) throw new Error("Unsupported SQL unary arithmetic")
    if (token?.kind === "parameter" || token?.kind === "string") {
      this.cursor += 1
      return token.kind === "parameter" ? { kind: "parameter", index: Number(token.text) - 1 } : { kind: "string", value: token.text }
    }
    if (this.take("current_timestamp")) return { kind: "transaction-time" }
    if (this.tokens[this.cursor + 1]?.text === "(" && (this.take("now") || this.take("transaction_timestamp"))) {
      this.require("(")
      this.require(")")
      return { kind: "transaction-time" }
    }
    if (this.take("null")) return { kind: "null" }
    if (this.take("true")) return { kind: "boolean", value: true }
    if (this.take("false")) return { kind: "boolean", value: false }
    return { kind: "column", path: this.path() }
  }
  private scalar(): SqlScalar {
    let out = this.atom()
    while (this.token()?.kind === "symbol" && (this.token()?.text === "+" || this.token()?.text === "-")) {
      const op = this.take("+") ? "+" : "-"
      if (op === "-") this.require("-")
      out = { kind: "arithmetic", op, left: out, right: this.atom() }
    }
    return out
  }
  private notExpr(): SqlPredicate {
    if (this.take("not")) return { kind: "not", inner: this.notExpr() }
    if (this.take("exists")) {
      this.require("(")
      this.require("select")
      const select = this.select()
      this.require(")")
      return { kind: "exists", select }
    }
    const before = this.cursor
    if (this.take("(")) {
      const inner = this.predicate()
      this.require(")")
      const next = this.token()
      if (!(next?.kind === "symbol" && (COMPARISONS.has(next.text) || next.text === "+" || next.text === "-")) && next?.text !== "is") return inner
      this.cursor = before
    }
    const left = this.scalar()
    const cmp = this.token()
    if (cmp?.kind === "symbol" && COMPARISONS.has(cmp.text)) {
      this.cursor += 1
      const op = (cmp.text === "<>" ? "!=" : cmp.text) as SqlComparison
      return { kind: "compare", op, left, right: this.scalar() }
    }
    if (this.take("is")) {
      const negated = this.take("not")
      this.require("null")
      const inner = { kind: "is-null", value: left } as const
      return negated ? { kind: "not", inner } : inner
    }
    return { kind: "truth", value: left }
  }
  private conjunction(): SqlPredicate {
    let out = this.notExpr()
    while (this.take("and")) out = { kind: "and", left: out, right: this.notExpr() }
    return out
  }
  private predicate(): SqlPredicate {
    let out = this.conjunction()
    while (this.take("or")) out = { kind: "or", left: out, right: this.conjunction() }
    return out
  }
  private select(): SqlSelect {
    const fields = this.take("*") ? [] : this.list(() => this.scalar())
    this.require("from")
    const table = this.table()
    const where = this.take("where") ? this.predicate() : undefined
    const lock = this.take("for")
    if (lock) {
      if (this.take("no")) this.require("key")
      this.require("update")
    }
    return { kind: "select", table, fields, ...(where === undefined ? {} : { where }), lock }
  }
  private write(kind: "update" | "delete"): SqlWrite {
    if (kind === "delete") this.require("from")
    const table = this.table()
    const assignments = new Map<string, SqlScalar>()
    if (kind === "update") {
      this.require("set")
      for (const [field, value] of this.list(() => {
        const field = this.name()
        this.require("=")
        return [field, this.scalar()] as const
      }))
        assignments.set(field, value)
    }
    const where = this.take("where") ? this.predicate() : undefined
    if (this.take("returning") && !this.take("*")) this.list(() => this.scalar())
    return { kind, table, assignments, ...(where === undefined ? {} : { where }) }
  }
  private insert(): SqlInsert {
    this.require("into")
    const table = this.table()
    this.require("(")
    const columns = this.list(() => this.name())
    this.require(")")
    this.require("values")
    this.require("(")
    const items = this.list(() => this.scalar())
    this.require(")")
    if (columns.length !== items.length) throw new Error("SQL INSERT column/value mismatch")
    const values = new Map(columns.map((col, index) => [col, items[index]!]))
    let conflict: SqlInsert["conflict"]
    if (this.take("on")) {
      this.require("conflict")
      const keys = this.take("(") ? this.list(() => this.name()) : []
      if (keys.length > 0) this.require(")")
      this.require("do")
      this.require("nothing")
      conflict = { columns: keys, action: "nothing" }
    }
    const returnsRows = this.take("returning")
    if (returnsRows && !this.take("*")) this.list(() => this.scalar())
    return { kind: "insert", table, values, returnsRows, ...(conflict === undefined ? {} : { conflict }) }
  }
  private statement(): SqlStatement {
    if (this.take("select")) return this.select()
    if (this.take("update")) return this.write("update")
    if (this.take("delete")) return this.write("delete")
    if (this.take("insert")) return this.insert()
    for (const kind of ["begin", "commit", "rollback"] as const) {
      if (this.take(kind)) {
        if (!this.take("transaction")) this.take("work")
        return { kind }
      }
    }
    if (this.take("set")) {
      this.take("local")
      this.require("transaction")
      this.require("isolation")
      this.require("level")
      this.require("serializable")
      return { kind: "serializable" }
    }
    throw new Error("Unsupported SQL statement")
  }
  parse(): SqlStatement {
    const stmt = this.statement()
    this.take(";")
    if (this.token() !== undefined) throw new Error("Unsupported trailing SQL clause or multiple statements")
    return stmt
  }
}

export const parseSqlStatement = (sql: string): SqlStatement | undefined => {
  try {
    return new Parser(lex(sql)).parse()
  } catch {
    return undefined
  }
}

export const sqlColumnIn = (value: SqlScalar, table: SqlTable): string | undefined =>
  value.kind === "column" && (value.path.length === 1 || [table.name, table.alias, table.name.split(".").at(-1)].includes(value.path.slice(0, -1).join(".")))
    ? value.path.at(-1)
    : undefined

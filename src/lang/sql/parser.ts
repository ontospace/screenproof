// PostgreSQL front end over libpg-query. Loading is asynchronous and happens once; parsing is synchronous afterwards.
import { Buffer } from "node:buffer"

/** One node of the libpg-query JSON tree. Every node object has a single key that names its type. */
export type SqlAst = Readonly<Record<string, unknown>>

/** A scanner token whose spelling matters to another SQL dialect. */
export interface SqlToken {
  readonly kind: "quoted-identifier" | "line-comment" | "block-comment"
  readonly text: string
}

export type SqlParse = { readonly ok: true; readonly statements: readonly SqlAst[]; readonly tokens: readonly SqlToken[] } | { readonly ok: false; readonly reason: string }

type Engine = Pick<typeof import("libpg-query"), "parseSync" | "scanSync">
type EngineState = { readonly engine: Engine } | { readonly unavailable: string }

let state: EngineState | undefined
let pending: Promise<void> | undefined

const messageOf = (error: unknown): string => (error instanceof Error ? error.message : String(error))

const loadEngine = async (): Promise<void> => {
  try {
    const engine = await import("libpg-query")
    await engine.loadModule()
    state = { engine }
  } catch (error) {
    // Every later parse reports this reason, so the affected claims stay inconclusive.
    state = { unavailable: `SQL parser libpg-query is unavailable: ${messageOf(error)}` }
  }
}

/** Load the PostgreSQL grammar. Call this at the asynchronous entry point, before any `parseSql`. */
export const loadSqlParser = (): Promise<void> => (pending ??= loadEngine())

const OPERATOR_CHARS = new Set("+-*/<>=~!@#%^&|`?")
const COMMENT_TOKENS = new Set(["C_COMMENT", "SQL_COMMENT"])
type ScannedTokens = ReturnType<Engine["scanSync"]>["tokens"]

const dialectTokens = (tokens: ScannedTokens): readonly SqlToken[] =>
  tokens.flatMap(({ tokenName, text }): readonly SqlToken[] => {
    if (tokenName === "C_COMMENT") return [{ kind: "block-comment", text }]
    if (tokenName === "SQL_COMMENT") return [{ kind: "line-comment", text }]
    return (tokenName === "IDENT" || tokenName === "UIDENT") && text.endsWith('"') ? [{ kind: "quoted-identifier", text }] : []
  })

/**
 * Rewrite driver `?` placeholders to `$1`, `$2`, ... The PostgreSQL scanner supplies the tokens, so a `?` inside a
 * string, quoted identifier or comment stays as it is. Text that already has `$n` parameters keeps `?` as an operator.
 * `holes` is the number of template substitutions; each must be its own parameter token, in order.
 */
const bindPlaceholders = (tokens: ScannedTokens, sql: string, holes: number | undefined): string => {
  const params = tokens.filter((token) => token.tokenName === "PARAM")
  if (holes !== undefined && (params.length !== holes || params.some((token, index) => token.text !== `$${index + 1}`)))
    throw new Error("a template substitution is not a separate SQL parameter")
  if (params.length > 0) return sql
  // Scanner offsets count UTF-8 bytes.
  const bytes = Buffer.from(sql, "utf8")
  const slice = (start: number, end?: number): string => bytes.toString("utf8", start, end)
  const parts: string[] = []
  let position = 0
  let index = 0
  for (const token of tokens) {
    if (!token.text.includes("?") || COMMENT_TOKENS.has(token.tokenName) || [...token.text].some((char) => !OPERATOR_CHARS.has(char))) continue
    parts.push(slice(position, token.start))
    for (const char of token.text) parts.push(char === "?" ? ` $${++index} ` : char)
    position = token.end
  }
  return index === 0 ? sql : parts.join("") + slice(position)
}

/** Parse SQL text into its statements, or give the parser's reason for the rejection. */
export const parseSql = (sql: string, holes?: number): SqlParse => {
  if (state === undefined) throw new Error("SQL parser is not loaded: await loadSqlParser() first")
  if ("unavailable" in state) return { ok: false, reason: state.unavailable }
  try {
    const { tokens } = state.engine.scanSync(sql)
    const { stmts } = state.engine.parseSync(bindPlaceholders(tokens, sql, holes))
    return { ok: true, statements: (stmts ?? []).map((raw) => (raw.stmt ?? {}) as SqlAst), tokens: dialectTokens(tokens) }
  } catch (error) {
    return { ok: false, reason: `PostgreSQL parser rejects the SQL text: ${messageOf(error)}` }
  }
}

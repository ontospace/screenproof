// SQL comment/literal stripping, placeholder normalization, SQL call extraction, and isolation-option helpers.
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { constInitializer } from "./source-identity"
import { unwrapExpr, type TsExpression, type TsModule, type TsNode } from "../../verify/ast-utils"

export const isStrLit = (ts: TsModule, n: TsNode): n is import("typescript").StringLiteralLike => ts.isStringLiteral(n) || ts.isNoSubstitutionTemplateLiteral(n)

export const calleeName = (ts: TsModule, call: import("typescript").CallExpression): string | undefined => {
  const c = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(c)) return c.text
  return ts.isPropertyAccessExpression(c) ? c.name.text : undefined
}

export interface SqlCall {
  readonly sql: string
  readonly params: readonly (TsExpression | undefined)[]
  readonly node: TsNode
  readonly isFragment: boolean
}

const SQL_COMMENT_TOK_RE = /'(?:''|[^'])*'|"(?:""|[^"])*"|--[^\r\n]*|\/\*|\*\//g
const SQL_LIT_RE = /'(?:''|[^'])*'|"(?:""|[^"])*"/g
const SQL_METHODS = new Set(["query", "execute", "sql", "raw", "$queryRaw", "$executeRaw", "$queryRawUnsafe", "$executeRawUnsafe"])
const SQL_TAG_RE = /^(?:sql|raw|\$queryRaw|\$executeRaw)$/i
const ROW_LOCK_RE = /\bFOR\s+(?:NO\s+KEY\s+)?UPDATE\b/i
export const SQL_FROM_RE = /\bFROM\s+["'`]?([a-zA-Z_][\w.]*)["'`]?/i
export const SQL_UPDATE_RE = /\bUPDATE\s+["'`]?([a-zA-Z_][\w.]*)["'`]?/i
export const SQL_DELETE_RE = /\bDELETE\s+FROM\s+["'`]?([a-zA-Z_][\w.]*)["'`]?/i
export const SET_SERIALIZABLE_SQL_RE = /\bSET\s+(?:LOCAL\s+)?TRANSACTION\s+ISOLATION\s+LEVEL\s+SERIALIZABLE\b/i
export const BEGIN_SQL_RE = /\bBEGIN(?:\s+(?:TRANSACTION|WORK))?\b/i
export const END_TX_SQL_RE = /\b(?:COMMIT|ROLLBACK)(?:\s+(?:TRANSACTION|WORK))?\b/i
export const SQL_METHOD_NAMES: ReadonlySet<string> = SQL_METHODS

export const isFnNode = (ts: TsModule, n: TsNode): n is import("typescript").FunctionLikeDeclaration =>
  ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)

export const unwrapConst = (ts: TsModule, expr: TsExpression): TsExpression => {
  let cur = unwrapExpr(ts, expr)
  while (ts.isTypeAssertionExpression(cur) || ts.isAwaitExpression(cur)) cur = unwrapExpr(ts, cur.expression)
  return cur
}

export const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
  const step = (n: TsNode): void => {
    if (n !== root && isFnNode(ts, n)) return
    visit(n)
    ts.forEachChild(n, step)
  }
  step(root)
}

export const keyText = (ts: TsModule, name: import("typescript").PropertyName): string | undefined => (ts.isIdentifier(name) || ts.isStringLiteral(name) ? name.text : undefined)

export const findConstInit = (ts: TsModule, name: string, scope: TsNode): TsExpression | undefined => {
  for (let cur: TsNode | undefined = scope; cur !== undefined; cur = cur.parent) {
    if (!ts.isBlock(cur) && !ts.isSourceFile(cur)) continue
    for (let i = cur.statements.length - 1; i >= 0; i -= 1) {
      const s = cur.statements[i]!
      if (!ts.isVariableStatement(s) || (s.declarationList.flags & ts.NodeFlags.Const) === 0) continue
      const hit = s.declarationList.declarations.find((d) => ts.isIdentifier(d.name) && d.name.text === name && d.initializer !== undefined)
      if (hit?.initializer !== undefined) return hit.initializer
    }
  }
  return undefined
}

export const findProp = (
  ts: TsModule,
  obj: import("typescript").ObjectLiteralExpression,
  key: string,
  scope: TsNode,
  seen = new Set<string>(),
  ci = false
): TsExpression | undefined => {
  const target = ci ? key.toLowerCase() : key
  for (let i = obj.properties.length - 1; i >= 0; i -= 1) {
    const p = obj.properties[i]!
    const pn = ts.isPropertyAssignment(p) ? keyText(ts, p.name) : ts.isShorthandPropertyAssignment(p) ? p.name.text : undefined
    if (pn !== undefined && (ci ? pn.toLowerCase() : pn) === target) {
      return ts.isPropertyAssignment(p) ? p.initializer : (p as import("typescript").ShorthandPropertyAssignment).name
    }
    if (ts.isSpreadAssignment(p)) {
      const sp = resolveConstExpr(ts, p.expression, scope, new Set(seen))
      const hit = ts.isObjectLiteralExpression(sp) ? findProp(ts, sp, key, scope, seen, ci) : undefined
      if (hit !== undefined) return hit
    }
  }
  return undefined
}

export const resolveConstExpr = (ts: TsModule, expr: TsExpression, scope: TsNode, seen = new Set<string>()): TsExpression => {
  const cur = unwrapConst(ts, expr)
  if (ts.isIdentifier(cur) && !seen.has(cur.text)) {
    const init = findConstInit(ts, cur.text, scope)
    if (init !== undefined) return resolveConstExpr(ts, init, scope, new Set([...seen, cur.text]))
  }
  if (!ts.isPropertyAccessExpression(cur)) return cur
  const obj = resolveConstExpr(ts, cur.expression, scope, seen)
  const prop = ts.isObjectLiteralExpression(obj) ? findProp(ts, obj, cur.name.text, scope, seen) : undefined
  return prop !== undefined ? resolveConstExpr(ts, prop, scope, seen) : cur
}

/** Strip SQL `-- ...` line comments and nested `/* ... *\/` block comments while preserving quoted literals. */
export const stripSqlComments = (sql: string): string => {
  let out = ""
  let pos = 0
  let depth = 0
  for (const m of sql.matchAll(SQL_COMMENT_TOK_RE)) {
    if (depth === 0) out += sql.slice(pos, m.index)
    pos = (m.index ?? 0) + m[0].length
    if (m[0] === "/*") depth += 1
    else if (m[0] === "*/" && depth > 0) depth -= 1
    else if (depth === 0) out += m[0][0] === "'" || m[0][0] === '"' ? m[0] : " "
  }
  return depth === 0 ? out + sql.slice(pos) : `${out} `
}

/** Replace quoted SQL string/identifier literals with empty quotes so keywords inside literals cannot match. */
export const stripSqlLiterals = (sql: string): string => sql.replace(SQL_LIT_RE, (m) => (m[0] === '"' ? '""' : "''"))

/** Strip SQL comments and quoted literals before clause or keyword scanning. */
export const sanitizeSqlForScan = (sql: string): string => stripSqlLiterals(stripSqlComments(sql))

/** Normalize unquoted `?` placeholders to sequential `$1`, `$2`, ... markers after comment stripping. */
export const normSqlQ = (sql: string): string => {
  let idx = 0
  return sql.replace(/'(?:''|[^'])*'|"(?:""|[^"])*"|\?/g, (m) => (m === "?" ? `$${++idx}` : m))
}

const isSqlTag = (ts: TsModule, tag: TsExpression): boolean => {
  const u = unwrapConst(ts, tag)
  if (ts.isIdentifier(u)) return SQL_TAG_RE.test(u.text) || /sql$/i.test(u.text)
  if (ts.isPropertyAccessExpression(u)) return SQL_TAG_RE.test(u.name.text) || /sql$/i.test(u.name.text)
  return false
}

const isFragmentTag = (ts: TsModule, tag: TsExpression): boolean => {
  const u = unwrapConst(ts, tag)
  if (ts.isIdentifier(u)) return u.text === "sql"
  return ts.isPropertyAccessExpression(u) && u.name.text === "raw"
}

const sqlArgList = (ts: TsModule, call: import("typescript").CallExpression): readonly (TsExpression | undefined)[] => {
  const a1 = call.arguments[1] !== undefined ? resolveConstExpr(ts, call.arguments[1], call) : undefined
  if (a1 !== undefined && ts.isArrayLiteralExpression(a1)) {
    return a1.elements.map((el) => (ts.isSpreadElement(el) ? undefined : el))
  }
  if (call.arguments.length > 2) return call.arguments.slice(1).map((el) => (ts.isSpreadElement(el) ? undefined : el))
  return []
}

const tplSqlCall = (t: import("typescript").TemplateLiteral, node: TsNode, isFragment: boolean): SqlCall =>
  "head" in t
    ? {
        sql: `${t.head.text}${t.templateSpans.map((s, i) => `$${i + 1}${s.literal.text}`).join("")}`,
        params: t.templateSpans.map((s) => s.expression),
        node,
        isFragment,
      }
    : { sql: t.text, params: [], node, isFragment }

/** Extract all SQL calls and SQL tagged templates inside a local AST subtree with comments stripped first. */
export const extractSqlCalls = (ts: TsModule, root: TsNode): readonly SqlCall[] => {
  const out: SqlCall[] = []
  walkLocal(ts, root, (n) => {
    if (ts.isTaggedTemplateExpression(n) && isSqlTag(ts, n.tag)) {
      out.push(tplSqlCall(n.template, n, isFragmentTag(ts, n.tag)))
      return
    }
    if (!ts.isCallExpression(n) || !SQL_METHODS.has(calleeName(ts, n) ?? "") || n.arguments[0] === undefined) return
    const e = resolveConstExpr(ts, n.arguments[0], n)
    const isFrag = calleeName(ts, n) === "sql" || calleeName(ts, n) === "raw"
    if (isStrLit(ts, e)) out.push({ sql: e.text, params: sqlArgList(ts, n), node: n, isFragment: isFrag })
    else if (ts.isTemplateExpression(e)) out.push(tplSqlCall(e, n, isFrag))
  })
  return out
}

export const extractSql = (ts: TsModule, root: TsNode): string =>
  extractSqlCalls(ts, root)
    .map((c) => c.sql)
    .join("\n")

export const hasRowLockSql = (sql: string): boolean => ROW_LOCK_RE.test(sanitizeSqlForScan(sql))
export const hasBeginSql = (sql: string): boolean => BEGIN_SQL_RE.test(sanitizeSqlForScan(sql))
export const hasEndTxSql = (sql: string): boolean => END_TX_SQL_RE.test(sanitizeSqlForScan(sql))
export const hasSetSerializableSql = (sql: string): boolean => SET_SERIALIZABLE_SQL_RE.test(sanitizeSqlForScan(sql))

export const isSerializableOptsExpr = (ts: TsModule, expr: TsExpression, scope: TsNode, prog?: DataflowProgram): boolean => {
  const resolve = (raw: TsExpression, visited = new Set<TsExpression>()): TsExpression => {
    const val = unwrapConst(ts, raw)
    if (prog === undefined) return resolveConstExpr(ts, val, scope)
    if (!ts.isIdentifier(val) || visited.has(val)) return val
    const init = constInitializer(prog, val)
    return init !== undefined ? resolve(init, new Set([...visited, val])) : val
  }
  const obj = resolve(expr)
  if (!ts.isObjectLiteralExpression(obj) || obj.properties.some((p) => ts.isSpreadAssignment(p))) return false
  const iso = [...obj.properties].reverse().find((p) => p.name !== undefined && keyText(ts, p.name) === "isolationLevel")
  const val = iso !== undefined && ts.isPropertyAssignment(iso) ? resolve(iso.initializer) : undefined
  if (val === undefined) return false
  if (isStrLit(ts, val)) return val.text.toLowerCase() === "serializable"
  if (!ts.isPropertyAccessExpression(val) || val.name.text !== "Serializable") return false
  const owner = unwrapConst(ts, val.expression)
  if (!ts.isPropertyAccessExpression(owner) || owner.name.text !== "TransactionIsolationLevel") return false
  // When the checker has source provenance, require the Prisma import
  // containing the enum. This rules out any object with the same member name.
  const namespace = unwrapConst(ts, owner.expression)
  if (prog === undefined || !ts.isIdentifier(namespace)) return prog === undefined
  const sym = prog.checker.getSymbolAtLocation(namespace)
  for (const decl of sym?.declarations ?? []) {
    for (let cur: TsNode | undefined = decl; cur !== undefined; cur = cur.parent) {
      if (ts.isImportDeclaration(cur)) return ts.isStringLiteralLike(cur.moduleSpecifier) && cur.moduleSpecifier.text.startsWith("@prisma/client")
    }
  }
  return false
}

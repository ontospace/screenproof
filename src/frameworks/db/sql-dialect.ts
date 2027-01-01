import { heritageExpression } from "../../lang/ts"
// SQL dialect of a database client, resolved from its bindings to the package import, and the constructs whose meaning
// differs from PostgreSQL in that dialect.
import { flatMapAsync, forEachChildAsync, mapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import type { SqlAst, SqlToken } from "../../lang/sql/parser"
import { accessOf } from "./source-identity"

export type SqlDialect = "postgresql" | "mysql" | "sqlite" | "unresolved"

const PACKAGES: Readonly<Record<Exclude<SqlDialect, "unresolved">, readonly string[]>> = {
  postgresql: ["pg", "pg-pool", "postgres", "@neondatabase/serverless", "@vercel/postgres", "@electric-sql/pglite"],
  mysql: ["mysql", "mysql2", "mysql2/promise", "mariadb", "@planetscale/database", "@tidbcloud/serverless"],
  sqlite: ["better-sqlite3", "bun:sqlite", "node:sqlite", "sqlite", "sqlite3", "@libsql/client", "@libsql/client/web", "@libsql/client/node", "expo-sqlite"],
}
const DRIZZLE_MODULES: Readonly<Record<Exclude<SqlDialect, "unresolved">, readonly string[]>> = {
  postgresql: ["node-postgres", "postgres-js", "neon-http", "neon-serverless", "vercel-postgres", "pglite", "pg-proxy", "pg-core", "aws-data-api/pg", "xata-http"],
  mysql: ["mysql2", "planetscale-serverless", "tidb-serverless", "mysql-proxy", "mysql-core"],
  sqlite: ["better-sqlite3", "bun-sqlite", "libsql", "d1", "expo-sqlite", "durable-sqlite", "op-sqlite", "sql-js", "sqlite-proxy", "sqlite-core"],
}
const PRISMA_PROVIDERS: Readonly<Record<string, SqlDialect>> = { postgresql: "postgresql", cockroachdb: "postgresql", mysql: "mysql", sqlite: "sqlite" }
const byModule = new Map<string, SqlDialect>(
  (["postgresql", "mysql", "sqlite"] as const).flatMap((dialect) =>
    [...PACKAGES[dialect], ...DRIZZLE_MODULES[dialect].map((name) => `drizzle-orm/${name}`)].map((name) => [name, dialect] as const)
  )
)

const prismaDialects = new WeakMap<DataflowProgram, SqlDialect>()
/** Bind the datasource provider of the project schema to the Prisma clients in `prog`. */
export const bindPrismaProvider = (prog: DataflowProgram, provider: string | undefined): void => {
  prismaDialects.set(prog, PRISMA_PROVIDERS[provider ?? ""] ?? "unresolved")
}

type TypeNode = import("../../lang/ts").TypeNode
type Declaration = import("../../lang/ts").Declaration

const createResolver = (prog: DataflowProgram) => {
  const { ts } = prog
  const seen = new Set<TsNode>()
  const first = async (...reads: readonly (() => Promise<SqlDialect>)[]): Promise<SqlDialect> => {
    for (const read of reads) {
      const dialect = await read()
      if (dialect !== "unresolved") return dialect
    }
    return "unresolved"
  }
  const agreed = (dialects: readonly SqlDialect[]): SqlDialect => (dialects.length > 0 && dialects.every((d) => d === dialects[0]) ? dialects[0]! : "unresolved")

  const ofName = async (name: TsNode): Promise<SqlDialect> => {
    // The unaliased symbol keeps the import; the aliased one leads to a project declaration.
    for (const declaration of (await prog.checker.getSymbolAtLocation(name))?.declarations ?? []) {
      for (let node: TsNode | undefined = declaration; node !== undefined; node = node.parent) {
        if (!ts.isImportDeclaration(node)) continue
        const specifier = ts.isStringLiteral(node.moduleSpecifier) ? node.moduleSpecifier.text : ""
        if (specifier === "@prisma/client") return prismaDialects.get(prog) ?? "unresolved"
        const known = byModule.get(specifier)
        if (known !== undefined) return known
      }
    }
    const symbol = await prog.symbolOf(name)
    return agreed(await mapAsync(symbol?.declarations ?? [], ofDeclaration))
  }

  const ofType = async (type: TypeNode): Promise<SqlDialect> => {
    if (ts.isUnionTypeNode(type))
      return agreed(
        await mapAsync(
          type.types.filter((part) => !ts.isLiteralTypeNode(part) && part.kind !== ts.SyntaxKind.UndefinedKeyword),
          ofType
        )
      )
    if (ts.isParenthesizedTypeNode(type)) return await ofType(type.type)
    const args = (types: readonly TypeNode[] | undefined) => async () => agreed(await mapAsync(types ?? [], ofType))
    const rooted = async (name: import("../../lang/ts").EntityName): Promise<SqlDialect> => (ts.isIdentifier(name) ? await ofName(name) : await rooted(name.left))
    if (ts.isTypeQueryNode(type)) return await rooted(type.exprName)
    return ts.isTypeReferenceNode(type) ? await first(async () => await rooted(type.typeName), args(type.typeArguments)) : "unresolved"
  }

  const ofFunction = async (fn: import("../../lang/ts").FunctionLikeDeclaration): Promise<SqlDialect> => {
    if (fn.type !== undefined) return await ofType(fn.type)
    if (fn.body === undefined) return "unresolved"
    if (!ts.isBlock(fn.body)) return await ofExpression(fn.body)
    const results: SqlDialect[] = []
    const visit = async (node: TsNode): Promise<void> => {
      if (ts.isFunctionLike(node)) return
      if (ts.isReturnStatement(node) && node.expression !== undefined) results.push(await ofExpression(node.expression))
      await forEachChildAsync(node, visit)
    }
    await visit(fn.body)
    return agreed(results)
  }

  /** A callback parameter without a type, as in `db.transaction(async (tx) => ...)`, comes from the called client. */
  const ofCallbackParameter = async (parameter: import("../../lang/ts").ParameterDeclaration): Promise<SqlDialect> => {
    let call: TsNode = parameter.parent.parent
    while (ts.isParenthesizedExpression(call)) call = call.parent
    const access = ts.isCallExpression(call) ? accessOf(prog, call.expression) : undefined
    return access !== undefined ? await ofExpression(access.object) : "unresolved"
  }

  const ofDeclaration = async (declaration: Declaration): Promise<SqlDialect> => {
    if (seen.has(declaration)) return "unresolved"
    seen.add(declaration)
    try {
      if (ts.isBindingElement(declaration)) {
        let owner: TsNode = declaration
        while (ts.isBindingElement(owner) || ts.isObjectBindingPattern(owner) || ts.isArrayBindingPattern(owner)) owner = owner.parent
        // A destructured member belongs to its own property, which an opaque container does not identify.
        return ts.isVariableDeclaration(owner) && owner.initializer !== undefined && owner.type === undefined ? await ofExpression(owner.initializer) : "unresolved"
      }
      if (ts.isParameter(declaration)) return declaration.type !== undefined ? await ofType(declaration.type) : await ofCallbackParameter(declaration)
      if (ts.isVariableDeclaration(declaration)) {
        if (declaration.type !== undefined) return await ofType(declaration.type)
        const fixed = ts.isVariableDeclarationList(declaration.parent) && (declaration.parent.flags & ts.NodeFlags.Const) !== 0
        return fixed && declaration.initializer !== undefined ? await ofExpression(declaration.initializer) : "unresolved"
      }
      if (ts.isPropertyDeclaration(declaration) || ts.isPropertySignature(declaration)) {
        if (declaration.type !== undefined) return await ofType(declaration.type)
        const fixed = ts.isPropertyDeclaration(declaration) && declaration.modifiers?.some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword) === true
        return fixed && declaration.initializer !== undefined ? await ofExpression(declaration.initializer) : "unresolved"
      }
      if (ts.isPropertyAssignment(declaration)) return await ofExpression(declaration.initializer)
      if (ts.isShorthandPropertyAssignment(declaration)) {
        const value = await prog.checker.getShorthandAssignmentValueSymbol(declaration)
        return agreed(await mapAsync(value?.declarations ?? [], ofDeclaration))
      }
      if (ts.isTypeAliasDeclaration(declaration)) return await ofType(declaration.type)
      if (ts.isInterfaceDeclaration(declaration) || ts.isClassDeclaration(declaration))
        return agreed(
          await flatMapAsync(
            declaration.heritageClauses ?? [],
            async (clause) =>
              await mapAsync(clause.types, async (base) => {
                const target = heritageExpression(base)
                return await ofExpression(ts.isQualifiedName(target) ? target.right : target)
              })
          )
        )
      if (ts.isExportAssignment(declaration)) return await ofExpression(declaration.expression)
      return ts.isFunctionDeclaration(declaration) || ts.isMethodDeclaration(declaration) ? await ofFunction(declaration) : "unresolved"
    } finally {
      seen.delete(declaration)
    }
  }

  const ofExpression = async (raw: TsExpression): Promise<SqlDialect> => {
    const node = unwrapExpr(ts, raw)
    if (ts.isAwaitExpression(node)) return await ofExpression(node.expression)
    if (ts.isIdentifier(node)) return await ofName(node)
    if (ts.isNewExpression(node)) return await ofExpression(node.expression)
    if (ts.isConditionalExpression(node)) return agreed([await ofExpression(node.whenTrue), await ofExpression(node.whenFalse)])
    if (ts.isBinaryExpression(node) && (node.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || node.operatorToken.kind === ts.SyntaxKind.BarBarToken))
      return agreed([await ofExpression(node.left), await ofExpression(node.right)])
    if (ts.isCallExpression(node)) {
      const target = await prog.resolveCalleeDecl(node)
      return await first(
        async () => (target !== undefined ? await ofFunction(target) : "unresolved"),
        async () => await ofExpression(node.expression)
      )
    }
    if (ts.isPropertyAccessExpression(node)) {
      // A project declaration of the member decides. A member of a package value belongs to that package.
      const declared = (await prog.checker.getSymbolAtLocation(node.name))?.declarations ?? []
      return declared.length > 0 ? agreed(await mapAsync(declared, ofDeclaration)) : await ofExpression(node.expression)
    }
    const access = accessOf(prog, node)
    return access !== undefined ? await ofExpression(access.object) : "unresolved"
  }
  return ofExpression
}

const resolved = new WeakMap<TsNode, SqlDialect>()

/** The dialect of the client that runs an SQL call or tagged template. */
export const dialectOf = async (prog: DataflowProgram, node: TsNode): Promise<SqlDialect> => {
  const hit = resolved.get(node)
  if (hit !== undefined) return hit
  const callee = prog.ts.isCallExpression(node) ? node.expression : prog.ts.isTaggedTemplateExpression(node) ? node.tag : undefined
  const dialect = callee === undefined ? "unresolved" : await createResolver(prog)(accessOf(prog, callee)?.object ?? callee)
  resolved.set(node, dialect)
  return dialect
}

const TITLES: Readonly<Record<SqlDialect, string>> = { postgresql: "PostgreSQL", mysql: "MySQL", sqlite: "SQLite", unresolved: "the unresolved client dialect" }
const isRecord = (value: unknown): value is SqlAst => typeof value === "object" && value !== null

const visitAst = (value: unknown, visit: (kind: string, body: SqlAst) => void): void => {
  if (Array.isArray(value)) for (const item of value) visitAst(item, visit)
  else if (isRecord(value))
    for (const [kind, body] of Object.entries(value)) {
      if (isRecord(body) && !Array.isArray(body)) visit(kind, body)
      visitAst(body, visit)
    }
}
const namesIn = (value: unknown): readonly string[] => {
  const out: string[] = []
  visitAst(value, (kind, body) => {
    if (kind === "String" && typeof body.sval === "string") out.push(body.sval)
  })
  return out
}

/** MySQL applies SET items from left to right, so a later value reads the new value of an earlier column. */
const readsAssignedColumn = (targets: unknown): boolean => {
  const assigned = new Set<string>()
  for (const target of Array.isArray(targets) ? (targets as readonly SqlAst[]) : []) {
    const body = isRecord(target.ResTarget) ? target.ResTarget : {}
    let reads = false
    visitAst(body.val, (kind, column) => {
      if (kind === "ColumnRef" && namesIn(column.fields).some((name) => assigned.has(name.toLowerCase()))) reads = true
    })
    if (reads) return true
    if (typeof body.name === "string") assigned.add(body.name.toLowerCase())
  }
  return false
}

const ROW_LOCK = "row lock FOR UPDATE"

export interface DialectConflict {
  readonly reason: string
  /** The server can run text that PostgreSQL skips, so the statement can also change the transaction. */
  readonly hidden: boolean
}

/** The first construct that `dialect` can read in another way than PostgreSQL, from parser tokens and AST nodes. */
export const dialectConflict = (statements: readonly SqlAst[], tokens: readonly SqlToken[], dialect: SqlDialect): DialectConflict | undefined => {
  if (dialect === "postgresql") return undefined
  const mysql = dialect !== "sqlite"
  const found: string[] = []
  for (const { kind, text } of tokens) {
    if (kind === "quoted-identifier") found.push(`double-quoted token ${text}`)
    if (!mysql) continue
    if (kind === "block-comment" && text.startsWith("/*!")) return { reason: conflictReason("executable comment /*! */", dialect), hidden: true }
    if (kind === "line-comment" && text.length > 2 && text[2]!.trim() !== "") return { reason: conflictReason("comment -- without a space", dialect), hidden: true }
  }
  visitAst(statements, (kind, body) => {
    if (kind === "A_Expr" && namesIn(body.name).includes("||")) found.push("operator ||")
    // An unresolved client matters only where a proof relies on the lock. `rowLockConflict` covers that use.
    if (kind === "LockingClause" && dialect === "sqlite") found.push(ROW_LOCK)
    if (kind === "VariableSetStmt") found.push("SET TRANSACTION isolation level")
    if (kind === "TransactionStmt" && body.options !== undefined) found.push("BEGIN with transaction options")
    // MySQL compares text without case by default and reads a backslash as an escape.
    if (mysql && kind === "sval" && typeof body.sval === "string" && (body.sval.includes("\\") || body.sval.toLowerCase() !== body.sval.toUpperCase())) found.push("text literal")
    if (mysql && kind === "UpdateStmt" && readsAssignedColumn(body.targetList)) found.push("SET item that reads an assigned column")
  })
  return found[0] === undefined ? undefined : { reason: conflictReason(found[0], dialect), hidden: false }
}

const conflictReason = (construct: string, dialect: SqlDialect): string => `SQL ${construct} can have another meaning in ${TITLES[dialect]} than in PostgreSQL`

/** The reason that a row lock cannot support a proof when its client is unresolved or has no row locks. */
export const rowLockConflict = (dialect: SqlDialect): string | undefined => (dialect === "postgresql" || dialect === "mysql" ? undefined : conflictReason(ROW_LOCK, dialect))

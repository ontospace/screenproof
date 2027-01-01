// Source-bound identity and persistence contracts. A spelling can select a review candidate;
// only a declaration, recognized framework export, or explicit configuration supplies evidence.
import type * as ts from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { constInitializer, declarationOf, hasContractTag, moduleExportOf, resolveSourceFn, staticMemberName } from "./source"

const ASSERTION_TAG = "screenproof-auth"
const IDENTITY_TAG = "screenproof-identity"
const MUTATION_TAG = "screenproof-write"
const STORE_TAG = "screenproof-persistence"

const WRITE_METHODS = new Set([
  "insert",
  "insertOne",
  "insertMany",
  "create",
  "createMany",
  "update",
  "updateOne",
  "updateMany",
  "delete",
  "deleteOne",
  "deleteMany",
  "upsert",
  "destroy",
  "save",
  "remove",
  "replaceOne",
  "writeFile",
  "writeFileSync",
  "unlink",
  "unlinkSync",
  "rename",
  "renameSync",
])

const KNOWN_STORE_IMPORTS: Readonly<Record<string, readonly string[]>> = {
  "@prisma/client": ["PrismaClient"],
  knex: ["default", "knex"],
  "drizzle-orm/node-postgres": ["drizzle"],
  "drizzle-orm/postgres-js": ["drizzle"],
  "drizzle-orm/better-sqlite3": ["drizzle"],
  mongodb: ["MongoClient"],
  fs: ["*", "default", "promises"],
  "node:fs": ["*", "default", "promises"],
  "node:fs/promises": ["*", "default"],
}

const AUTH_LIBRARY_EXPORTS: Readonly<Record<string, readonly string[]>> = {
  "next-auth": ["getServerSession"],
  "next-auth/next": ["getServerSession"],
  "@clerk/nextjs/server": ["currentUser"],
}

const CONVENTIONAL_STORES = new Set(["db", "prisma", "sql", "tx", "knex", "drizzle", "store", "repo"])

const memberRoot = (prog: DataflowProgram, raw: ts.Expression): ts.Expression => {
  const { ts } = prog
  let expr = unwrapExpr(ts, raw)
  while (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) expr = unwrapExpr(ts, expr.expression)
  return expr
}

const persistence = async (prog: DataflowProgram, raw: ts.Expression, seen = new Set<ts.Node>()): Promise<boolean> => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  if (seen.has(expr) || seen.size >= 12) return false
  seen.add(expr)
  if (hasContractTag(prog, await declarationOf(prog, expr), STORE_TAG)) return true
  const api = await moduleExportOf(prog, expr)
  if (api !== undefined && KNOWN_STORE_IMPORTS[api.module]?.includes(api.name) === true) return true
  if (ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr)) return await persistence(prog, expr.expression, seen)
  if (ts.isCallExpression(expr) || ts.isNewExpression(expr)) {
    const maker = await moduleExportOf(prog, expr.expression)
    return maker !== undefined && KNOWN_STORE_IMPORTS[maker.module]?.includes(maker.name) === true
  }
  if (!ts.isIdentifier(expr)) return false
  const init = constInitializer(prog, await declarationOf(prog, expr))
  return init !== undefined && (await persistence(prog, init, seen))
}

export const writeContract = async (prog: DataflowProgram, raw: ts.Expression): Promise<"write" | "candidate" | undefined> => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  const access = ts.isPropertyAccessExpression(expr) || ts.isElementAccessExpression(expr) ? expr : undefined
  const decl = await declarationOf(prog, ts.isPropertyAccessExpression(expr) ? expr.name : expr)
  if (hasContractTag(prog, decl, MUTATION_TAG)) return "write"
  const callExpr = access === undefined ? undefined : access.expression
  const method = ts.isPropertyAccessExpression(expr) ? expr.name.text : ts.isElementAccessExpression(expr) ? staticMemberName(prog, expr.argumentExpression) : undefined
  if (callExpr === undefined || method === undefined || !WRITE_METHODS.has(method)) return undefined
  if (await persistence(prog, callExpr)) return "write"
  const root = memberRoot(prog, callExpr)
  if (ts.isIdentifier(root) && CONVENTIONAL_STORES.has(root.text)) return "candidate"
  return undefined
}

export const configuredAuth = async (prog: DataflowProgram, raw: ts.Expression, config: ReadonlySet<string>): Promise<boolean> => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  if ((await resolveSourceFn(prog, expr))?.body !== undefined) return false
  const api = await moduleExportOf(prog, expr)
  if (api !== undefined && config.has(`${api.module}#${api.name}`)) return true
  const decl = await declarationOf(prog, expr)
  if (ts.isIdentifier(expr) && config.has(expr.text)) {
    return decl === undefined || ts.isFunctionDeclaration(decl) || api !== undefined
  }
  return false
}

type Absence = "null" | "undefined" | "false"

export interface IdentityContract {
  readonly kind: "assert" | "nullable"
  readonly absent: readonly Absence[]
  readonly boolean?: true
}

const DEFAULT_ABSENCE: readonly Absence[] = ["null", "undefined", "false"]

export const absenceFor = (prog: DataflowProgram, type: ts.Type): readonly Absence[] => {
  const { ts } = prog
  if ((type.flags & (ts.TypeFlags.Any | ts.TypeFlags.Unknown)) !== 0) return DEFAULT_ABSENCE
  return (type.isUnion() ? type.types : [type]).flatMap((t): Absence[] => {
    if ((t.flags & ts.TypeFlags.Null) !== 0) return ["null"]
    if ((t.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Void)) !== 0) return ["undefined"]
    return (t.flags & ts.TypeFlags.BooleanLike) !== 0 ? ["false"] : []
  })
}

export const callIdentityContract = async (prog: DataflowProgram, call: ts.CallExpression, config: ReadonlySet<string>): Promise<IdentityContract | undefined> => {
  const decl = await declarationOf(prog, call.expression)
  if ((await resolveSourceFn(prog, call.expression))?.body !== undefined) return undefined
  if ((await configuredAuth(prog, call.expression, config)) || hasContractTag(prog, decl, ASSERTION_TAG)) return { kind: "assert", absent: [] }
  const api = await moduleExportOf(prog, call.expression)
  if (api !== undefined && AUTH_LIBRARY_EXPORTS[api.module]?.includes(api.name) === true) return { kind: "nullable", absent: ["null"] }
  if (!hasContractTag(prog, decl, IDENTITY_TAG)) return undefined
  const t = await prog.checker.getTypeAtLocation(call)
  const awaited = (await prog.checker.getAwaitedType(t)) ?? t
  const boolean = (awaited.flags & prog.ts.TypeFlags.BooleanLike) !== 0 || (awaited.isUnion() && awaited.types.some((v) => (v.flags & prog.ts.TypeFlags.BooleanLike) !== 0))
  return { kind: "nullable", absent: absenceFor(prog, awaited), ...(boolean ? { boolean: true } : {}) }
}

export const persistentRead = async (prog: DataflowProgram, raw: ts.Expression): Promise<boolean> => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  return ts.isPropertyAccessExpression(expr) && (await persistence(prog, expr.expression)) && ["findUnique", "findFirst", "findMany", "get", "read"].includes(expr.name.text)
}

export const declaredNonIdentity = async (prog: DataflowProgram, expr: ts.Expression): Promise<boolean> =>
  hasContractTag(prog, await declarationOf(prog, expr), "screenproof-non-auth")

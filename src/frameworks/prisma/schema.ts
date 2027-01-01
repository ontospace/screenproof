// Reads single-file and multi-file Prisma schemas through the Prisma engine into model, unique, tenant, and sensitive field metadata.
import {
  loadPrismaEngine,
  prismaDatasources,
  readPrismaSchema,
  type PrismaDmmfModel,
  type PrismaEngine,
  type PrismaSchemaError,
  type PrismaSchemaResult,
  type PrismaSource,
} from "../../lang/prisma/engine"
import type { FrameworkSourceFile, FrameworkVerifyContext } from "../types"

export interface PrismaCompositeUnique {
  readonly name: string
  readonly fields: readonly string[]
}

export interface PrismaModelSchema {
  readonly modelName: string
  readonly delegateName: string
  readonly fields: readonly string[]
  readonly uniqueFields: readonly string[]
  readonly generatedUniqueFields: readonly string[]
  readonly compositeUniques: readonly PrismaCompositeUnique[]
  readonly tenantFields: readonly string[]
  readonly sensitiveFields: readonly string[]
}

export interface PrismaSchemaInfo {
  readonly byDelegate: ReadonlyMap<string, PrismaModelSchema>
  readonly byModel: ReadonlyMap<string, PrismaModelSchema>
  readonly sourcePaths: readonly string[]
  readonly provider?: string
}

export type PrismaSchemaLoad =
  | { readonly status: "none" }
  | { readonly status: "valid"; readonly schema: PrismaSchemaInfo }
  /** The Prisma validator rejects at least one schema, so no fact about its models is known. */
  | { readonly status: "invalid"; readonly errors: readonly PrismaSchemaError[] }

export const TENANT_FIELD_NAMES: ReadonlySet<string> = new Set(["tenantId", "organizationId", "orgId", "workspaceId"])

export const SENSITIVE_FIELD_NAMES: ReadonlySet<string> = new Set(["passwordHash", "password", "hashedPassword", "secret", "apiKey", "refreshToken", "mfaSecret", "ssn"])

const PRISMA_PATH_RE = /(?:^|\/)schema\.prisma$|\/prisma\/schema\/[^/]+\.prisma$|^prisma\/schema\/[^/]+\.prisma$|\.prisma$/i
const NODE_MODULES_RE = /(?:^|\/)node_modules(?:\/|$)/
const freshDefaults = new Set(["autoincrement", "auto", "cuid", "nanoid", "ulid", "uuid"])
const delegateNameOf = (modelName: string): string => `${modelName.slice(0, 1).toLowerCase()}${modelName.slice(1)}`

const defaultFunctionOf = (value: unknown): string | undefined => {
  const name = typeof value === "object" && value !== null && "name" in value ? value.name : undefined
  return typeof name === "string" ? name : undefined
}

const buildModelSchema = (model: PrismaDmmfModel): PrismaModelSchema => {
  const fields = model.fields.map((field) => field.name)
  const unique = model.fields.filter((field) => field.isId || field.isUnique)
  const keys = [...(model.primaryKey !== null ? [model.primaryKey] : []), ...model.uniqueIndexes]
  return {
    modelName: model.name,
    delegateName: delegateNameOf(model.name),
    fields,
    uniqueFields: unique.map((field) => field.name),
    generatedUniqueFields: unique.filter((field) => freshDefaults.has(defaultFunctionOf(field.default) ?? "")).map((field) => field.name),
    compositeUniques: keys.map((key) => ({ name: key.name ?? key.fields.join("_"), fields: key.fields })),
    tenantFields: fields.filter((field) => TENANT_FIELD_NAMES.has(field)),
    sensitiveFields: fields.filter((field) => SENSITIVE_FIELD_NAMES.has(field)),
  }
}

const dedupeStrings = (items: readonly string[]): readonly string[] => [...new Set(items)]

const sameComposite = (a: PrismaCompositeUnique, b: PrismaCompositeUnique): boolean => a.name === b.name && a.fields.join() === b.fields.join()

// Separate schemas in one project can declare the same model name. A key holds only when each declaration has it.
const mergePair = (a: PrismaModelSchema, b: PrismaModelSchema): PrismaModelSchema => ({
  modelName: a.modelName,
  delegateName: a.delegateName,
  fields: dedupeStrings([...a.fields, ...b.fields]),
  uniqueFields: a.uniqueFields.filter((field) => b.uniqueFields.includes(field)),
  generatedUniqueFields: a.generatedUniqueFields.filter((field) => b.generatedUniqueFields.includes(field)),
  compositeUniques: a.compositeUniques.filter((key) => b.compositeUniques.some((other) => sameComposite(key, other))),
  tenantFields: dedupeStrings([...a.tenantFields, ...b.tenantFields]),
  sensitiveFields: dedupeStrings([...a.sensitiveFields, ...b.sensitiveFields]),
})

const insertModel = (byModel: Map<string, PrismaModelSchema>, model: PrismaModelSchema): void => {
  const existing = byModel.get(model.modelName)
  byModel.set(model.modelName, existing === undefined ? model : mergePair(existing, model))
}

const finalizeSchemaInfo = (byModel: Map<string, PrismaModelSchema>, sourcePaths: readonly string[], provider?: string): PrismaSchemaInfo => {
  const byDelegate = new Map<string, PrismaModelSchema>()
  for (const model of byModel.values()) {
    byDelegate.set(model.delegateName, model)
    byDelegate.set(model.modelName.toLowerCase(), model)
  }
  return { byDelegate, byModel, sourcePaths, ...(provider !== undefined ? { provider } : {}) }
}

const mergeSchemas = (schemas: readonly Extract<PrismaSchemaResult, { ok: true }>[], sourcePaths: readonly string[]): PrismaSchemaInfo => {
  const byModel = new Map<string, PrismaModelSchema>()
  for (const model of schemas.flatMap((schema) => schema.models)) insertModel(byModel, buildModelSchema(model))
  const providers = new Set(schemas.map((schema) => schema.provider))
  return finalizeSchemaInfo(byModel, sourcePaths, providers.size === 1 ? [...providers][0] : undefined)
}

/** Parse one `schema.prisma` document into indexed model metadata. Throws the validator message for an invalid schema. */
export const parsePrismaSchemaText = async (text: string, sourcePath = "schema.prisma"): Promise<PrismaSchemaInfo> => {
  const result = readPrismaSchema(await loadPrismaEngine(), [[sourcePath, text]])
  if (!result.ok) throw new Error(`${result.error.path}:${result.error.line}: ${result.error.message}`)
  return mergeSchemas([result], [sourcePath])
}

const directoryOf = (path: string): readonly string[] => path.split("/").slice(0, -1)
const sharedDepth = (a: readonly string[], b: readonly string[]): number => {
  const end = a.findIndex((part, index) => part !== b[index])
  return end === -1 ? a.length : end
}

/**
 * Split the schema files of a project into separate schemas. Each file with a datasource block starts a schema. Another
 * file joins the schema whose directory is nearest. Files without such a schema form one schema together.
 */
const groupSources = (engine: PrismaEngine, sources: readonly PrismaSource[]): readonly (readonly PrismaSource[])[] => {
  const roots = new Set(sources.filter((source) => prismaDatasources(engine, [source]).length > 0).map(([path]) => path))
  const groups = new Map([...roots].map((path) => [path, [] as PrismaSource[]]))
  const loose: PrismaSource[] = []
  for (const source of sources) {
    const [path] = source
    if (roots.has(path)) {
      groups.get(path)!.push(source)
      continue
    }
    const near = [...roots].map((root) => ({ root, atTop: directoryOf(root).length === 0, depth: sharedDepth(directoryOf(root), directoryOf(path)) }))
    const best = Math.max(0, ...near.map(({ depth }) => depth))
    const owners = near.filter(({ atTop, depth }) => depth === best && (depth > 0 || atTop))
    if (owners.length === 0) loose.push(source)
    for (const { root } of owners) groups.get(root)!.push(source)
  }
  return [...groups.values(), ...(loose.length > 0 ? [loose] : [])]
}

/** Return true if a relative path looks like a Prisma schema file outside `node_modules`. */
export const isPrismaSchemaPath = (relPath: string): boolean => !NODE_MODULES_RE.test(relPath) && PRISMA_PATH_RE.test(relPath)

const collectFromCodeFiles = (files: readonly FrameworkSourceFile[], out: Map<string, string>): void => {
  for (const file of files) {
    if (isPrismaSchemaPath(file.path)) out.set(file.path, file.code)
  }
}

const readProjectPrismaFile = (ctx: FrameworkVerifyContext, relPath: string, out: Map<string, string>): void => {
  if (out.has(relPath)) return
  const text = ctx.project?.readFile(relPath)
  if (text !== undefined) out.set(relPath, text)
}

const collectFromProject = (ctx: FrameworkVerifyContext, out: Map<string, string>): void => {
  const files = ctx.project?.files
  if (files === undefined) return
  for (const relPath of files) {
    if (isPrismaSchemaPath(relPath)) readProjectPrismaFile(ctx, relPath, out)
  }
}

/** Load and validate all Prisma schema files visible in a `FrameworkVerifyContext`. */
export const loadPrismaSchemaFromContext = async (ctx: FrameworkVerifyContext): Promise<PrismaSchemaLoad> => {
  const files = new Map<string, string>()
  collectFromCodeFiles(ctx.codeFiles, files)
  collectFromProject(ctx, files)
  if (files.size === 0) return { status: "none" }
  const sources: readonly PrismaSource[] = [...files]
  try {
    const engine = await loadPrismaEngine(ctx.project?.rootDir)
    const results = groupSources(engine, sources).map((group) => readPrismaSchema(engine, group))
    const errors = results.flatMap((result) => (result.ok ? [] : [result.error]))
    if (errors.length > 0) return { status: "invalid", errors }
    return {
      status: "valid",
      schema: mergeSchemas(
        results.flatMap((result) => (result.ok ? [result] : [])),
        [...files.keys()]
      ),
    }
  } catch (error) {
    const message = `Prisma schema engine failed: ${error instanceof Error ? error.message : String(error)}`
    return { status: "invalid", errors: [{ path: sources[0]![0], line: 1, message }] }
  }
}

/** Look up a model schema by its Prisma client delegate name (e.g. `user`, `invoice`, `apiKey`). */
export const lookupPrismaModel = (schema: PrismaSchemaInfo | undefined, delegateName: string): PrismaModelSchema | undefined => {
  if (schema === undefined) return undefined
  return schema.byDelegate.get(delegateName) ?? schema.byDelegate.get(delegateName.toLowerCase())
}

/** Return true if a `where` key matches a composite unique key containing at least one tenant field. */
export const isTenantCompositeKey = (model: PrismaModelSchema, keyName: string): boolean => {
  const tenantSet = new Set(model.tenantFields)
  return model.compositeUniques.some((u) => u.name === keyName && u.fields.some((f) => tenantSet.has(f)))
}

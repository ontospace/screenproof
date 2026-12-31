// lemmascript-exempt(io-adapter): Parses single-file and multi-file Prisma schemas into model, unique, tenant, and sensitive field metadata.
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
  readonly compositeUniques: readonly PrismaCompositeUnique[]
  readonly tenantFields: readonly string[]
  readonly sensitiveFields: readonly string[]
}

export interface PrismaSchemaInfo {
  readonly byDelegate: ReadonlyMap<string, PrismaModelSchema>
  readonly byModel: ReadonlyMap<string, PrismaModelSchema>
  readonly sourcePaths: readonly string[]
}

export const TENANT_FIELD_NAMES: ReadonlySet<string> = new Set(["tenantId", "organizationId", "orgId", "workspaceId"])

export const SENSITIVE_FIELD_NAMES: ReadonlySet<string> = new Set(["passwordHash", "password", "hashedPassword", "secret", "apiKey", "refreshToken", "mfaSecret", "ssn"])

const MODEL_HEADER_RE = /\bmodel\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{/g
const FIELD_LINE_RE = /^([A-Za-z_][A-Za-z0-9_]*)\s+[A-Za-z_][A-Za-z0-9_?[\]]*/
const UNIQUE_ATTR_RE = /@unique\b/
const COMPOSITE_RE = /^@@(?:unique|id)\s*\(([^)]+)\)/
const BRACKET_LIST_RE = /\[([^\]]+)\]/
const EXPLICIT_NAME_RE = /\bname\s*:\s*["']([^"']+)["']/
const PRISMA_PATH_RE = /(?:^|\/)schema\.prisma$|\/prisma\/schema\/[^/]+\.prisma$|^prisma\/schema\/[^/]+\.prisma$|\.prisma$/i
const NODE_MODULES_RE = /(?:^|\/)node_modules(?:\/|$)/

const delegateNameOf = (modelName: string): string => `${modelName.slice(0, 1).toLowerCase()}${modelName.slice(1)}`

const stripPrismaComments = (raw: string): string => raw.replace(/\/\*[\s\S]*?\*\//g, "").replace(/\/\/[^\n]*/g, "")

const braceDelta = (ch: string | undefined): number => (ch === "{" ? 1 : ch === "}" ? -1 : 0)

const findClosingBrace = (text: string, openIndex: number): number => {
  let depth = 0
  for (let i = openIndex; i < text.length; i += 1) {
    depth += braceDelta(text[i])
    if (depth === 0) return i
  }
  return -1
}

const extractBlockAt = (text: string, match: RegExpExecArray): { readonly name: string; readonly body: string } | undefined => {
  const modelName = match[1]
  const openIdx = match.index + match[0].length - 1
  const closeIdx = findClosingBrace(text, openIdx)
  if (modelName === undefined) return undefined
  return closeIdx === -1 ? undefined : { name: modelName, body: text.slice(openIdx + 1, closeIdx) }
}

const extractModelBlocks = (cleaned: string): readonly { readonly name: string; readonly body: string }[] => {
  MODEL_HEADER_RE.lastIndex = 0
  const blocks: { name: string; body: string }[] = []
  let match = MODEL_HEADER_RE.exec(cleaned)
  while (match !== null) {
    const block = extractBlockAt(cleaned, match)
    if (block !== undefined) blocks.push(block)
    match = MODEL_HEADER_RE.exec(cleaned)
  }
  return blocks
}

const parseFieldList = (rawList: string): readonly string[] =>
  rawList
    .split(",")
    .map((part) => part.trim().split(/[\s(:]/)[0] ?? "")
    .filter((f) => f.length > 0)

const compositeKeyName = (args: string, fields: readonly string[]): string => {
  const explicit = EXPLICIT_NAME_RE.exec(args)
  if (explicit?.[1] !== undefined) return explicit[1]
  return fields.join("_")
}

const parseCompositeUnique = (line: string): PrismaCompositeUnique | undefined => {
  const compMatch = COMPOSITE_RE.exec(line)
  const args = compMatch?.[1]
  if (args === undefined) return undefined
  const listMatch = BRACKET_LIST_RE.exec(args)
  const rawList = listMatch?.[1]
  if (rawList === undefined) return undefined
  const fields = parseFieldList(rawList)
  return fields.length === 0 ? undefined : { name: compositeKeyName(args, fields), fields }
}

const parseFieldLine = (line: string): { readonly name: string; readonly isUnique: boolean } | undefined => {
  const trimmed = line.trim()
  if (trimmed.startsWith("@@")) return undefined
  const match = FIELD_LINE_RE.exec(trimmed)
  const name = match?.[1]
  return name === undefined ? undefined : { name, isUnique: UNIQUE_ATTR_RE.test(trimmed) }
}

interface ModelAccum {
  readonly fields: string[]
  readonly uniqueFields: string[]
  readonly compositeUniques: PrismaCompositeUnique[]
  readonly tenantFields: string[]
  readonly sensitiveFields: string[]
}

const createAccum = (): ModelAccum => ({ fields: [], uniqueFields: [], compositeUniques: [], tenantFields: [], sensitiveFields: [] })

const addFieldToAccum = (acc: ModelAccum, field: { readonly name: string; readonly isUnique: boolean }): void => {
  acc.fields.push(field.name)
  if (field.isUnique) acc.uniqueFields.push(field.name)
  if (TENANT_FIELD_NAMES.has(field.name)) acc.tenantFields.push(field.name)
  if (SENSITIVE_FIELD_NAMES.has(field.name)) acc.sensitiveFields.push(field.name)
}

const consumeModelLine = (acc: ModelAccum, rawLine: string): void => {
  const line = rawLine.trim()
  if (line.length === 0) return
  const comp = parseCompositeUnique(line)
  if (comp !== undefined) {
    acc.compositeUniques.push(comp)
    return
  }
  const field = parseFieldLine(line)
  if (field !== undefined) addFieldToAccum(acc, field)
}

const buildModelSchema = (name: string, body: string): PrismaModelSchema => {
  const acc = createAccum()
  for (const line of body.split(/\r?\n/)) consumeModelLine(acc, line)
  return {
    modelName: name,
    delegateName: delegateNameOf(name),
    fields: acc.fields,
    uniqueFields: acc.uniqueFields,
    compositeUniques: acc.compositeUniques,
    tenantFields: acc.tenantFields,
    sensitiveFields: acc.sensitiveFields,
  }
}

const parseModelsFromText = (text: string): readonly PrismaModelSchema[] => {
  const cleaned = stripPrismaComments(text)
  return extractModelBlocks(cleaned).map((block) => buildModelSchema(block.name, block.body))
}

const dedupeStrings = (items: readonly string[]): readonly string[] => [...new Set(items)]

const dedupeComposites = (items: readonly PrismaCompositeUnique[]): readonly PrismaCompositeUnique[] => {
  const seen = new Set<string>()
  const out: PrismaCompositeUnique[] = []
  for (const item of items) {
    const key = `${item.name}:${item.fields.join(",")}`
    if (seen.has(key)) continue
    seen.add(key)
    out.push(item)
  }
  return out
}

const mergePair = (a: PrismaModelSchema, b: PrismaModelSchema): PrismaModelSchema => ({
  modelName: a.modelName,
  delegateName: a.delegateName,
  fields: dedupeStrings([...a.fields, ...b.fields]),
  uniqueFields: dedupeStrings([...a.uniqueFields, ...b.uniqueFields]),
  compositeUniques: dedupeComposites([...a.compositeUniques, ...b.compositeUniques]),
  tenantFields: dedupeStrings([...a.tenantFields, ...b.tenantFields]),
  sensitiveFields: dedupeStrings([...a.sensitiveFields, ...b.sensitiveFields]),
})

const insertModel = (byModel: Map<string, PrismaModelSchema>, model: PrismaModelSchema): void => {
  const existing = byModel.get(model.modelName)
  byModel.set(model.modelName, existing === undefined ? model : mergePair(existing, model))
}

const finalizeSchemaInfo = (byModel: Map<string, PrismaModelSchema>, sourcePaths: readonly string[]): PrismaSchemaInfo => {
  const byDelegate = new Map<string, PrismaModelSchema>()
  for (const model of byModel.values()) {
    byDelegate.set(model.delegateName, model)
    byDelegate.set(model.modelName.toLowerCase(), model)
  }
  return { byDelegate, byModel, sourcePaths }
}

/** Parse a single `schema.prisma` document into indexed model metadata. */
export const parsePrismaSchemaText = (text: string, sourcePath = "schema.prisma"): PrismaSchemaInfo => {
  const byModel = new Map<string, PrismaModelSchema>()
  for (const model of parseModelsFromText(text)) insertModel(byModel, model)
  return finalizeSchemaInfo(byModel, [sourcePath])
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

/** Load and merge all Prisma schema files visible in a `FrameworkVerifyContext`. */
export const loadPrismaSchemaFromContext = (ctx: FrameworkVerifyContext): PrismaSchemaInfo | undefined => {
  const sources = new Map<string, string>()
  collectFromCodeFiles(ctx.codeFiles, sources)
  collectFromProject(ctx, sources)
  if (sources.size === 0) return undefined
  const byModel = new Map<string, PrismaModelSchema>()
  for (const text of sources.values()) {
    for (const model of parseModelsFromText(text)) insertModel(byModel, model)
  }
  return finalizeSchemaInfo(byModel, [...sources.keys()])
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

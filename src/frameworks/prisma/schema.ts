// Parses single-file and multi-file Prisma schemas into model, unique, tenant, and sensitive field metadata.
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

export const TENANT_FIELD_NAMES: ReadonlySet<string> = new Set(["tenantId", "organizationId", "orgId", "workspaceId"])

export const SENSITIVE_FIELD_NAMES: ReadonlySet<string> = new Set(["passwordHash", "password", "hashedPassword", "secret", "apiKey", "refreshToken", "mfaSecret", "ssn"])

const PRISMA_PATH_RE = /(?:^|\/)schema\.prisma$|\/prisma\/schema\/[^/]+\.prisma$|^prisma\/schema\/[^/]+\.prisma$|\.prisma$/i
const NODE_MODULES_RE = /(?:^|\/)node_modules(?:\/|$)/
const freshDefaults = new Set(["autoincrement", "auto", "cuid", "nanoid", "ulid", "uuid"])
const delegateNameOf = (modelName: string): string => `${modelName.slice(0, 1).toLowerCase()}${modelName.slice(1)}`

type Token = { readonly kind: "word" | "symbol" | "string" | "newline"; readonly text: string }
const lexSchema = (text: string): readonly Token[] => {
  const tokens: Token[] = []
  let cursor = 0
  while (cursor < text.length) {
    const rest = text.slice(cursor)
    const space = /^[ \t\r]+/.exec(rest)
    if (space !== null) {
      cursor += space[0].length
      continue
    }
    if (rest.startsWith("//")) {
      const next = text.indexOf("\n", cursor)
      cursor = next === -1 ? text.length : next
      continue
    }
    if (rest.startsWith("/*")) {
      const end = text.indexOf("*/", cursor + 2)
      if (end === -1) return tokens
      if (text.slice(cursor, end).includes("\n")) tokens.push({ kind: "newline", text: "\n" })
      cursor = end + 2
      continue
    }
    const quoted = /^"(?:\\.|[^"\\])*"/.exec(rest)
    if (quoted !== null) {
      let data: string
      try {
        data = JSON.parse(quoted[0]) as string
      } catch {
        data = quoted[0].slice(1, -1)
      }
      tokens.push({ kind: "string", text: data })
      cursor += quoted[0].length
      continue
    }
    const ident = /^[A-Za-z_][A-Za-z_0-9]*/.exec(rest)
    if (ident !== null) {
      tokens.push({ kind: "word", text: ident[0] })
      cursor += ident[0].length
      continue
    }
    const symbol = rest.startsWith("@@") ? "@@" : rest[0]!
    tokens.push({ kind: symbol === "\n" ? "newline" : "symbol", text: symbol })
    cursor += symbol.length
  }
  return tokens
}

const is = (token: Token | undefined, text: string): boolean => token !== undefined && token.kind !== "string" && token.text === text
const paired = (tokens: readonly Token[], start: number, open: string, close: string): number => {
  let depth = 0
  for (let i = start; i < tokens.length; i += 1) {
    if (is(tokens[i], open)) depth += 1
    else if (is(tokens[i], close)) depth -= 1
    if (depth === 0) return i
  }
  return -1
}

const blocksOf = (tokens: readonly Token[], kind: "model" | "datasource"): readonly { readonly name: string; readonly body: readonly Token[] }[] => {
  const out: { name: string; body: readonly Token[] }[] = []
  const inline = tokens.filter((t) => t.kind !== "newline")
  let flat = 0
  for (let i = 0; i < tokens.length; i += 1) {
    const first = tokens[i]!
    if (first.kind === "newline") continue
    const name = inline[flat + 1]
    const left = inline[flat + 2]
    flat += 1
    if (!is(first, kind) || name?.kind !== "word" || !is(left, "{")) continue
    let start = i
    while (start < tokens.length && tokens[start] !== left) start += 1
    const end = paired(tokens, start, "{", "}")
    if (end !== -1) out.push({ name: name.text, body: tokens.slice(start + 1, end) })
  }
  return out
}

const modelRows = (body: readonly Token[]): readonly (readonly Token[])[] => {
  const rows: Token[][] = [[]]
  let depth = 0
  for (const token of body) {
    if (token.kind === "newline") {
      if (depth === 0 && rows.at(-1)!.length > 0) rows.push([])
    } else {
      if (is(token, "(") || is(token, "[")) depth += 1
      if (is(token, ")") || is(token, "]")) depth -= 1
      rows.at(-1)!.push(token)
    }
  }
  return rows.filter((row) => row.length > 0)
}

const parseComposite = (tokens: readonly Token[]): PrismaCompositeUnique | undefined => {
  if (!is(tokens[0], "@@") || (!is(tokens[1], "id") && !is(tokens[1], "unique")) || !is(tokens[2], "(") || !is(tokens[3], "[")) return undefined
  const close = paired(tokens, 3, "[", "]")
  if (close < 0) return undefined
  const keys: string[] = []
  for (let i = 4; i < close; i += 1) {
    if (tokens[i]?.kind === "word") {
      keys.push(tokens[i]!.text)
      if (is(tokens[i + 1], "(")) {
        const next = paired(tokens, i + 1, "(", ")")
        if (next < 0) return undefined
        i = next
      }
    } else if (!is(tokens[i], ",")) return undefined
  }
  const name = tokens.findIndex((t, i) => i > close && is(t, "name") && is(tokens[i + 1], ":") && tokens[i + 2]?.kind === "string")
  return keys.length === 0 ? undefined : { name: name === -1 ? keys.join("_") : tokens[name + 2]!.text, fields: keys }
}

const buildModelSchema = (name: string, body: readonly Token[]): PrismaModelSchema => {
  const fields: string[] = []
  const uniqueFields: string[] = []
  const generatedUniqueFields: string[] = []
  const compositeUniques: PrismaCompositeUnique[] = []
  for (const row of modelRows(body)) {
    const composite = parseComposite(row)
    if (composite !== undefined) compositeUniques.push(composite)
    if (row[0]?.kind !== "word" || row[1]?.kind !== "word") continue
    const field = row[0].text
    fields.push(field)
    if (row.some((t, i) => is(t, "@") && (is(row[i + 1], "id") || is(row[i + 1], "unique")))) {
      uniqueFields.push(field)
      if (row.some((t, i) => is(t, "@") && is(row[i + 1], "default") && is(row[i + 2], "(") && row[i + 3]?.kind === "word" && freshDefaults.has(row[i + 3]!.text)))
        generatedUniqueFields.push(field)
    }
  }
  return {
    modelName: name,
    delegateName: delegateNameOf(name),
    fields,
    uniqueFields,
    generatedUniqueFields,
    compositeUniques,
    tenantFields: fields.filter((field) => TENANT_FIELD_NAMES.has(field)),
    sensitiveFields: fields.filter((field) => SENSITIVE_FIELD_NAMES.has(field)),
  }
}

const parseModelsFromText = (text: string): readonly PrismaModelSchema[] => blocksOf(lexSchema(text), "model").map((block) => buildModelSchema(block.name, block.body))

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
  generatedUniqueFields: dedupeStrings([...a.generatedUniqueFields, ...b.generatedUniqueFields]),
  compositeUniques: dedupeComposites([...a.compositeUniques, ...b.compositeUniques]),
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

const schemaProvider = (text: string): string | undefined => {
  for (const block of blocksOf(lexSchema(text), "datasource")) {
    const body = block.body.filter((t) => t.kind !== "newline")
    const provider = body.findIndex((t, i) => is(t, "provider") && is(body[i + 1], "=") && body[i + 2]?.kind === "string")
    if (provider !== -1) return body[provider + 2]!.text
  }
  return undefined
}

/** Parse a single `schema.prisma` document into indexed model metadata. */
export const parsePrismaSchemaText = (text: string, sourcePath = "schema.prisma"): PrismaSchemaInfo => {
  const byModel = new Map<string, PrismaModelSchema>()
  for (const model of parseModelsFromText(text)) insertModel(byModel, model)
  return finalizeSchemaInfo(byModel, [sourcePath], schemaProvider(text))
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
  return finalizeSchemaInfo(
    byModel,
    [...sources.keys()],
    [...sources.values()].map(schemaProvider).find((provider) => provider !== undefined)
  )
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

// Prisma schema front end over @prisma/prisma-schema-wasm. It validates a schema and returns its DMMF model.
import { createRequire } from "node:module"
import { join } from "node:path"

/** One schema file as `[path, content]`, the form that the Prisma engine takes. */
export type PrismaSource = readonly [path: string, content: string]

export interface PrismaDmmfField {
  readonly name: string
  readonly isId: boolean
  readonly isUnique: boolean
  readonly default?: unknown
}
interface PrismaDmmfKey {
  readonly name: string | null
  readonly fields: readonly string[]
}
export interface PrismaDmmfModel {
  readonly name: string
  readonly fields: readonly PrismaDmmfField[]
  readonly primaryKey: PrismaDmmfKey | null
  readonly uniqueIndexes: readonly PrismaDmmfKey[]
}
export interface PrismaSchemaError {
  readonly path: string
  readonly line: number
  readonly message: string
}
export type PrismaSchemaResult =
  | { readonly ok: true; readonly models: readonly PrismaDmmfModel[]; readonly provider?: string }
  | { readonly ok: false; readonly error: PrismaSchemaError }

export type PrismaEngine = Pick<typeof import("@prisma/prisma-schema-wasm"), "get_dmmf" | "get_config" | "lint">

interface Diagnostic {
  readonly file_name: string
  readonly start: number
  readonly end: number
  readonly text: string
  readonly is_warning: boolean
}
interface Datasource {
  readonly activeProvider: string
  readonly sourceFilePath: string
}

const PACKAGE = "@prisma/prisma-schema-wasm"
const PROBE: PrismaSource = ["probe.prisma", "model Probe {\n  id Int @id\n}\n"]

const messageOf = (error: unknown): string => (error instanceof Error ? error.message : String(error))

const isEngine = (value: unknown): value is PrismaEngine => {
  const engine = value as Partial<PrismaEngine> | undefined
  if (typeof engine?.get_dmmf !== "function" || typeof engine.get_config !== "function" || typeof engine.lint !== "function") return false
  try {
    // An older engine may not take a list of files.
    return readModels(engine as PrismaEngine, [PROBE]).length === 1 && Array.isArray(diagnosticsOf(engine as PrismaEngine, [PROBE]))
  } catch {
    return false
  }
}

const readModels = (engine: PrismaEngine, sources: readonly PrismaSource[]): readonly PrismaDmmfModel[] => {
  const dmmf = JSON.parse(engine.get_dmmf(JSON.stringify({ prismaSchema: sources, noColor: true }))) as { datamodel: { models: readonly PrismaDmmfModel[] } }
  return dmmf.datamodel.models
}
const diagnosticsOf = (engine: PrismaEngine, sources: readonly PrismaSource[]): readonly Diagnostic[] =>
  (JSON.parse(engine.lint(JSON.stringify(sources))) as readonly Diagnostic[]).filter((item) => !item.is_warning)

/** Load the engine of the checked project when it has the same API, otherwise the bundled engine. */
export const loadPrismaEngine = async (root?: string): Promise<PrismaEngine> => {
  if (root !== undefined) {
    try {
      const installed: unknown = createRequire(join(root, "package.json"))(PACKAGE)
      if (isEngine(installed)) return installed
    } catch {
      // The project has no standalone engine package.
    }
  }
  const bundled = (await import("@prisma/prisma-schema-wasm")) as unknown as PrismaEngine & { readonly default?: PrismaEngine }
  return bundled.default ?? bundled
}

/** The datasource blocks of a set of files, which mark the root file of each schema. */
export const prismaDatasources = (engine: PrismaEngine, sources: readonly PrismaSource[]): readonly Datasource[] => {
  const { config } = JSON.parse(engine.get_config(JSON.stringify({ prismaSchema: sources, datasourceOverrides: {}, ignoreEnvVarErrors: true, env: {} }))) as {
    config: { datasources: readonly Datasource[] }
  }
  return config.datasources
}

const CONNECTION_PROPERTIES = ["url", "directUrl", "shadowDatabaseUrl"]

/**
 * Prisma 7 rejects the connection properties that Prisma 6 requires. They do not change the data model. Blank the
 * exact range that the validator reports for them, and keep every other character at its position.
 */
const withoutConnectionProperties = (sources: readonly PrismaSource[], diagnostics: readonly Diagnostic[]): readonly PrismaSource[] =>
  sources.map(([path, content]) => {
    let text = content
    for (const { file_name, start, end, text: message } of diagnostics) {
      if (file_name !== path) continue
      const property = CONNECTION_PROPERTIES.find((name) => message.startsWith(`The datasource property \`${name}\` is no longer supported`))
      if (property === undefined || !content.startsWith(property, start)) continue
      const range = content.slice(start, end)
      text = text.slice(0, start) + [...range].map((char) => (char === "\n" ? char : " ".repeat(char.length))).join("") + text.slice(end)
    }
    return [path, text] as const
  })

/** Validate one schema, which can span several files, and return its models or the first validator error. */
export const readPrismaSchema = (engine: PrismaEngine, input: readonly PrismaSource[]): PrismaSchemaResult => {
  try {
    const sources = withoutConnectionProperties(input, diagnosticsOf(engine, input))
    const problem = diagnosticsOf(engine, sources)[0]
    if (problem !== undefined) {
      const content = sources.find(([path]) => path === problem.file_name)?.[1] ?? ""
      return { ok: false, error: { path: problem.file_name, line: content.slice(0, problem.start).split("\n").length, message: problem.text } }
    }
    const provider = prismaDatasources(engine, sources)[0]?.activeProvider
    return { ok: true, models: readModels(engine, sources), ...(provider !== undefined ? { provider } : {}) }
  } catch (error) {
    return { ok: false, error: { path: input[0]?.[0] ?? "schema.prisma", line: 1, message: messageOf(error) } }
  }
}

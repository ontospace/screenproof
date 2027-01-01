// Language registry. Every source language maps its file extensions to one existing parser behind a lazy adapter.

/** Languages with a registered front end. */
export type LanguageId = "ts" | "js" | "css" | "scss" | "sass" | "html" | "vue" | "svelte" | "prisma" | "sql"

/** What a parsed model of a language can answer. */
export type LanguageCapability = "syntax" | "types" | "cascade" | "schema" | "embedded"

export interface LanguageDefinition {
  readonly id: LanguageId
  readonly displayName: string
  /** Lowercase extensions with the leading dot. */
  readonly extensions: readonly string[]
  readonly capabilities: readonly LanguageCapability[]
  /** Package whose parser produces the model. */
  readonly parser: string
}

const DEFINITIONS: readonly LanguageDefinition[] = [
  { id: "ts", displayName: "TypeScript", extensions: [".ts", ".tsx", ".mts", ".cts"], capabilities: ["syntax", "types"], parser: "tsrs" },
  { id: "js", displayName: "JavaScript", extensions: [".js", ".jsx", ".mjs", ".cjs"], capabilities: ["syntax", "types"], parser: "tsrs" },
  { id: "css", displayName: "CSS", extensions: [".css"], capabilities: ["syntax", "cascade"], parser: "lightningcss" },
  { id: "scss", displayName: "SCSS", extensions: [".scss"], capabilities: ["syntax", "cascade"], parser: "sass-embedded" },
  { id: "sass", displayName: "Sass", extensions: [".sass"], capabilities: ["syntax", "cascade"], parser: "sass-embedded" },
  { id: "html", displayName: "HTML", extensions: [".html", ".htm"], capabilities: ["syntax", "embedded"], parser: "parse5" },
  { id: "vue", displayName: "Vue SFC", extensions: [".vue"], capabilities: ["syntax", "embedded"], parser: "@vue/compiler-sfc" },
  { id: "svelte", displayName: "Svelte SFC", extensions: [".svelte"], capabilities: ["syntax", "embedded"], parser: "svelte/compiler" },
  { id: "prisma", displayName: "Prisma schema", extensions: [".prisma"], capabilities: ["syntax", "schema"], parser: "@prisma/prisma-schema-wasm" },
  { id: "sql", displayName: "SQL", extensions: [".sql"], capabilities: ["syntax"], parser: "libpg-query" },
]

const byId: ReadonlyMap<LanguageId, LanguageDefinition> = new Map(DEFINITIONS.map((definition) => [definition.id, definition]))
const byExtension: ReadonlyMap<string, LanguageDefinition> = new Map(
  DEFINITIONS.flatMap((definition) => definition.extensions.map((extension) => [extension, definition] as const))
)

/** Every registered language, in a stable order. */
export const languages = (): readonly LanguageDefinition[] => DEFINITIONS

export const languageById = (id: LanguageId): LanguageDefinition => byId.get(id)!

/** The language that owns a project path, or undefined when no front end reads it. */
export const languageOf = (path: string): LanguageDefinition | undefined => {
  const name = path.slice(Math.max(path.lastIndexOf("/"), path.lastIndexOf("\\")) + 1)
  const dot = name.lastIndexOf(".")
  return dot < 0 ? undefined : byExtension.get(name.slice(dot).toLowerCase())
}

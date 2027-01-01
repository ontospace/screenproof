// Language registry. Every source language maps its file extensions to one existing parser behind a lazy adapter.
// This module is plain data, so browser entries can import it. The adapters are in ./sources.ts.

/** What a parsed model of a language can answer. */
export type LanguageCapability = "syntax" | "types" | "cascade" | "schema" | "embedded"

interface LanguageEntry {
  readonly id: string
  readonly displayName: string
  /** Lowercase extensions with the leading dot. */
  readonly extensions: readonly string[]
  readonly capabilities: readonly LanguageCapability[]
  /** Package whose parser produces the model. */
  readonly parser: string
}

/** To add a language, add one entry. Discovery, `languages`, `ctx.files` and the plugin fixtures then accept it. */
const DEFINITIONS = [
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
] as const satisfies readonly LanguageEntry[]

/** Languages in the registry. */
export type LanguageId = (typeof DEFINITIONS)[number]["id"]

export interface LanguageDefinition extends LanguageEntry {
  readonly id: LanguageId
}

const definitions: readonly LanguageDefinition[] = DEFINITIONS
const byId: ReadonlyMap<string, LanguageDefinition> = new Map(definitions.map((definition) => [definition.id, definition]))
const byExtension: ReadonlyMap<string, LanguageDefinition> = new Map(
  definitions.flatMap((definition) => definition.extensions.map((extension) => [extension, definition] as const))
)

/** Every registered language, in a stable order. */
export const languages = (): readonly LanguageDefinition[] => definitions

export const languageById = (id: LanguageId): LanguageDefinition => byId.get(id)!

export const isLanguageId = (id: string): id is LanguageId => byId.has(id)

/** Lowercase final extension of a path with its dot, or an empty string. */
export const extensionOf = (path: string): string => {
  const name = path.slice(Math.max(path.lastIndexOf("/"), path.lastIndexOf("\\")) + 1)
  const dot = name.lastIndexOf(".")
  return dot < 0 ? "" : name.slice(dot).toLowerCase()
}

/** The language that owns a project path, or undefined when no front end reads it. */
export const languageOf = (path: string): LanguageDefinition | undefined => byExtension.get(extensionOf(path))

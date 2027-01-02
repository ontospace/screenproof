import { dirname, resolve } from "node:path"
import type { TsNode, TsSourceFile } from "../ast-utils"
import type { ImportBindings } from "./cross-module"
import type { TypeEnv } from "./lower-types"
import type { createModuleSymbols } from "./module-symbols"

/** Link an explicit model of an unavailable package's type to other imports
 * of that export from the same module-resolution directory. Package names can
 * resolve to different packages from separate directories. Source declarations
 * and locally authored type models keep precedence. */
export const externalTypeModels = async (
  sources: readonly TsSourceFile[],
  bindings: ImportBindings | undefined,
  symbols: Pick<ReturnType<typeof createModuleSymbols>, "typeImport" | "typeDeclaration">,
  env: TypeEnv
): Promise<(sf: TsSourceFile, raw: string, scope?: TsNode) => Promise<string | undefined>> => {
  const models = new Map<string, Set<string>>()
  const identity = async (sf: TsSourceFile, raw: string, scope?: TsNode): Promise<string | undefined> => {
    if ((await symbols.typeDeclaration(sf, raw, scope)) !== undefined) return undefined
    const imported = await symbols.typeImport(sf, raw, scope)
    if (!imported || imported.packageName.startsWith(".") || imported.packageName.startsWith("/") || bindings?.get(sf.fileName)?.has(imported.packageName)) return undefined
    return JSON.stringify([dirname(resolve(sf.fileName)), imported.packageName, imported.exportName])
  }
  for (const sf of sources) {
    for (const [raw, name] of env.annotationNames?.get(sf) ?? []) {
      const key = await identity(sf, raw)
      if (key === undefined) continue
      const candidates = models.get(key) ?? new Set<string>()
      candidates.add(name)
      models.set(key, candidates)
    }
  }
  return async (sf, raw, scope) => {
    if (!models.size) return undefined
    const key = await identity(sf, raw, scope)
    const candidates = key === undefined ? undefined : models.get(key)
    return candidates?.size === 1 ? candidates.values().next().value : undefined
  }
}

// lemmascript-exempt(io-adapter): Config file loader supporting .json (zero code exec), .mjs, and .ts with Node 22.5 fallback.
import { existsSync, readFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import type { ScreenproofConfig } from "../kernel/types"

const CONFIG_FILES = ["screenproof.config.json", "screenproof.config.mjs", "screenproof.config.ts"] as const

export interface LoadedConfig {
  readonly path: string | undefined
  readonly config: ScreenproofConfig
}

const loadTsViaTranspile = async (absPath: string): Promise<ScreenproofConfig> => {
  const tsMod = await import("typescript")
  const source = readFileSync(absPath, "utf8")
  const transpiled = tsMod.transpileModule(source, {
    fileName: absPath,
    compilerOptions: { module: tsMod.ModuleKind.ESNext, target: tsMod.ScriptTarget.ES2022 },
  })
  const encoded = Buffer.from(transpiled.outputText, "utf8").toString("base64")
  const mod = (await import(`data:text/javascript;base64,${encoded}`)) as { default?: ScreenproofConfig }
  return mod.default ?? {}
}

/** Load `screenproof.config.{json,mjs,ts}` from `rootDir` or return defaults under `noConfig`. */
export const loadScreenproofConfig = async (
  rootDir: string,
  options: { readonly configPath?: string; readonly noConfig?: boolean } = {}
): Promise<LoadedConfig> => {
  if (options.noConfig === true) return { path: undefined, config: { extends: ["recommended"] } }
  const target = options.configPath ? resolve(rootDir, options.configPath) : CONFIG_FILES.map((f) => join(rootDir, f)).find((p) => existsSync(p))
  if (target === undefined || !existsSync(target)) return { path: undefined, config: { extends: ["recommended"] } }
  if (target.endsWith(".json")) {
    return { path: target, config: JSON.parse(readFileSync(target, "utf8")) as ScreenproofConfig }
  }
  try {
    const mod = (await import(pathToFileURL(target).href)) as { default?: ScreenproofConfig }
    return { path: target, config: mod.default ?? {} }
  } catch (err: unknown) {
    const code = (err as { code?: string })?.code
    if (target.endsWith(".ts") && code === "ERR_UNKNOWN_FILE_EXTENSION") {
      try {
        return { path: target, config: await loadTsViaTranspile(target) }
      } catch {
        throw new Error(`Cannot load TypeScript config ${target} on this Node version. Use Node >= 22.18.0, install optional "typescript", or use screenproof.config.json.`)
      }
    }
    throw err
  }
}

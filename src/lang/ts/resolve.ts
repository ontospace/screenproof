// Module resolution and tsconfig reading over a caller-supplied reader. A second tsrs server asks for each file
// through callbacks. Every host has its own path prefix, and the callbacks use it to find the right reader.
import type { API, ModuleResolver, RawCompilerOptions, ResolveModuleNameResult } from "tsrs/async"
import { nodeBuiltin } from "../host"
import { closeApiBounded, holdHostWhilePending, isApiLost } from "./client"

export type ResolvedModule = NonNullable<ResolveModuleNameResult["resolvedModule"]>
type Read = (path: string) => string | undefined

export interface ModuleHost {
  /** Compiler options of a tsconfig file, with its `extends` chain applied. */
  readonly readConfig: (path: string) => Promise<RawCompilerOptions>
  /** `options` must come from `readConfig` of this host, or contain no absolute path. */
  readonly resolve: (specifier: string, fromDirectory: string, options: RawCompilerOptions) => Promise<ResolvedModule | undefined>
  readonly dispose: () => Promise<void>
}

const ROOT = "/__screenproof"
const readers = new Map<number, Read>()
let nextHost = 1
let server: Promise<API> | undefined

const readVirtual = (path: string): string | undefined => {
  const match = /^\/__screenproof\/(\d+)(\/.*)$/.exec(path)
  return match === null ? undefined : readers.get(Number(match[1]))?.(match[2]!)
}

const start = async (): Promise<API> => {
  const { API: Server } = await import("tsrs/async")
  const api = new Server({
    cwd: "/",
    fs: {
      readFile: readVirtual,
      fileExists: (path) => readVirtual(path) !== undefined,
      directoryExists: (path) => path.startsWith(ROOT),
      getAccessibleEntries: () => ({ files: [], directories: [], symlinks: undefined }),
      realpath: (path) => path,
      stat: () => undefined,
      // Resolution never writes. The server still requires these callbacks.
      writeFile: () => undefined,
      removeFile: () => undefined,
    },
  })
  holdHostWhilePending(api)
  return api
}

const running = async (): Promise<API> => {
  const current = server
  if (current !== undefined && isApiLost(await current) && server === current) server = undefined
  server ??= start().catch((error: unknown) => {
    server = undefined
    throw error
  })
  return server
}

export const closeResolver = async (): Promise<void> => {
  const current = server
  server = undefined
  readers.clear()
  if (current !== undefined) await closeApiBounded(await current)
}

/** Parse JSON with comments and trailing commas. An error starts with its line and column. */
export const parseJsonc = async (path: string, text: string): Promise<{ readonly config: unknown; readonly error: string | undefined }> => {
  const { config, error } = await (await running()).parseConfigFileTextToJson(path, text)
  const at = error?.startPosition
  return { config, error: error && `${at ? `${at.line + 1}:${at.character + 1}: ` : ""}${error.text}` }
}

/** tsrs keeps `baseUrl` but does not resolve with it. State the same lookups as `paths` from an absolute base. */
const withoutBaseUrl = ({ baseUrl, ...options }: RawCompilerOptions): RawCompilerOptions => {
  if (baseUrl === undefined) return options
  const { posix } = nodeBuiltin("node:path")!
  const fromBase = (target: string): string => posix.resolve(baseUrl, target)
  const paths = Object.fromEntries(Object.entries(options.paths ?? {}).map(([key, targets]) => [key, targets.map(fromBase)]))
  return { ...options, paths: { ...paths, "*": [...(paths["*"] ?? []), fromBase("*")] } }
}

export const createModuleHost = (read: Read): ModuleHost => {
  const prefix = `${ROOT}/${nextHost}`
  readers.set(nextHost++, read)
  const resolvers = new Map<RawCompilerOptions, Promise<ModuleResolver>>()
  return {
    readConfig: async (path) => withoutBaseUrl((await (await running()).parseConfigFile(prefix + path)).options as RawCompilerOptions),
    resolve: async (specifier, fromDirectory, options) => {
      const api = await running()
      let resolver = resolvers.get(options)
      if (resolver === undefined) resolvers.set(options, (resolver = api.createModuleResolver(options)))
      const hit = (await (await resolver).resolveModuleName(specifier, prefix + fromDirectory)).resolvedModule
      return hit?.resolvedFileName.startsWith(prefix + "/") ? { ...hit, resolvedFileName: hit.resolvedFileName.slice(prefix.length) } : undefined
    },
    dispose: async () => {
      readers.delete(Number(prefix.slice(ROOT.length + 1)))
      await Promise.all([...resolvers.values()].map(async (resolver) => (await resolver).dispose()))
    },
  }
}

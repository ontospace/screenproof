// One shared tsrs server for the process. Each program gets its own in-memory file system.
import type * as ast from "tsrs/ast"
import type { API, CreateProgramOptions, Diagnostic, Program as RemoteProgram, RawCompilerOptions, Snapshot } from "tsrs/async"
import { TypeChecker } from "./checker"
import { installBodyGetterFix } from "./compat"
import { closeResolver } from "./resolve"

export type CompilerOptions = RawCompilerOptions
export type { Diagnostic }

export interface SourceInput {
  readonly path: string
  readonly code: string
  /** The language of code from another file type, such as a script of an HTML file. The default is `.ts`. */
  readonly as?: ".ts" | ".tsx" | ".js" | ".jsx"
}

/** One import edge that the caller already resolved. */
export type ImportEdge = { readonly specifier: string; readonly target: string } & ({ readonly importer: string } | { readonly directory: string })

export interface CompilerProgram {
  readonly checker: TypeChecker
  readonly getCompilerOptions: () => CompilerOptions
  readonly getSourceFile: (path: string) => ast.SourceFile | undefined
  readonly getSourceFiles: () => readonly ast.SourceFile[]
  readonly getSyntacticDiagnostics: (file?: ast.SourceFile) => readonly Diagnostic[]
  readonly getSemanticDiagnostics: () => Promise<readonly Diagnostic[]>
  /** Release the server state now. A program that is not disposed is released after its checker is collected. */
  readonly dispose: () => Promise<void>
}

interface Refable {
  readonly ref?: () => void
  readonly unref?: () => void
}
type Send = (...args: readonly unknown[]) => Promise<unknown>
interface KillableProcess extends Refable {
  readonly stdin?: (Refable & { readonly end?: () => void }) | null
  readonly stdout?: Refable | null
  readonly exitCode?: number | null
  readonly signalCode?: NodeJS.Signals | null
  readonly kill?: (signal?: NodeJS.Signals | number) => boolean
  readonly once?: (event: "exit", listener: () => void) => unknown
  readonly off?: (event: "exit", listener: () => void) => unknown
}
interface ClientInternals {
  readonly failure?: Error
  apiRequest: Send
  apiRequestBinary: Send
  readonly process?: KillableProcess
}

/** The compiler process ended during a request. The request has no answer, so no result can rest on it. */
export class CompilerLostError extends Error {
  override readonly name = "CompilerLostError"
}

/** A compiler request was cancelled by the caller's AbortSignal before completion. */
export class CompilerAbortedError extends Error {
  override readonly name = "CompilerAbortedError"
}

export interface ParseSourcesOptions {
  readonly signal?: AbortSignal
  readonly skipDiagnostics?: boolean
}

const GET_SOURCE_FILE_CHUNK = 128

const throwIfAborted = (signal: AbortSignal | undefined): void => {
  if (signal?.aborted) throw new CompilerAbortedError("The TypeScript compiler request was cancelled.", { cause: signal.reason })
}

const asAbortedIfSignal = (error: unknown, signal: AbortSignal | undefined): unknown =>
  signal?.aborted && error instanceof CompilerLostError ? new CompilerAbortedError("The TypeScript compiler request was cancelled.", { cause: error }) : error

const LOST_ERROR_CODES = new Set(["EPIPE", "ECONNRESET", "ERR_STREAM_WRITE_AFTER_END", "ERR_STREAM_DESTROYED"])
const DEFAULT_CLOSE_GRACE_MS = 250

// A write to a stopped server can fail before the client sees that the server closed the connection.
const stopped = new WeakSet<ClientInternals>()
// Clients explicitly closed by closeCompiler() must not respawn a replacement during shutdown.
const closingClients = new WeakSet<ClientInternals>()
const knownProcesses = new WeakMap<ClientInternals, KillableProcess>()
const activeChildren = new Set<KillableProcess>()
let exitHookInstalled = false

const installExitHook = (): void => {
  const proc = (globalThis as { readonly process?: { readonly once?: (event: "exit", listener: () => void) => unknown } }).process
  if (exitHookInstalled || proc === undefined || typeof proc.once !== "function") return
  exitHookInstalled = true
  proc.once("exit", () => {
    for (const child of activeChildren) {
      if (child.exitCode === null && child.signalCode === null) {
        try {
          child.kill?.("SIGKILL")
        } catch {
          // Process may have already exited.
        }
      }
    }
    activeChildren.clear()
  })
}

const rememberProcess = (client: ClientInternals): KillableProcess | undefined => {
  const child = client.process
  if (child === undefined) return knownProcesses.get(client)
  if (knownProcesses.get(client) !== child) {
    knownProcesses.set(client, child)
    activeChildren.add(child)
    installExitHook()
    child.once?.("exit", () => {
      activeChildren.delete(child)
    })
  }
  return child
}

const hasStopped = (client: ClientInternals): boolean => client.failure !== undefined || stopped.has(client) || closingClients.has(client)
const clientOf = (api: API): ClientInternals => (api as unknown as { readonly client: ClientInternals }).client

/** Return true when `api` was intentionally closed (must not trigger transparent respawn). */
export const isApiClosing = (api: API): boolean => closingClients.has(clientOf(api))

/** Return true when `api` has lost its connection or been stopped. */
export const isApiLost = (api: API): boolean => hasStopped(clientOf(api))

/** Close a tsrs API server gracefully, then SIGKILL if its child ignores stdin EOF past `graceMs`. */
export const closeApiBounded = async (api: API, graceMs = DEFAULT_CLOSE_GRACE_MS): Promise<void> => {
  const client = clientOf(api)
  closingClients.add(client)
  stopped.add(client)
  const child = rememberProcess(client)
  await Promise.resolve()
    .then(() => api.close())
    .catch(() => undefined)
  if (child === undefined || child.exitCode !== null || child.signalCode !== null) {
    if (child !== undefined) activeChildren.delete(child)
    return
  }
  await new Promise<void>((resolve) => {
    let done = false
    const finish = (): void => {
      if (done) return
      done = true
      globalThis.clearTimeout(timer)
      child.off?.("exit", finish)
      resolve()
    }
    const timer = globalThis.setTimeout(() => {
      if (child.exitCode === null && child.signalCode === null) {
        try {
          child.kill?.("SIGKILL")
        } catch {
          // Process may have already exited.
        }
      }
      activeChildren.delete(child)
      finish()
    }, graceMs)
    // Keep this bounded grace timer ref'd so worker threads finish closing and post results before exiting.
    child.once?.("exit", finish)
    // Re-check after subscribing in case it exited between checks.
    if (child.exitCode !== null || child.signalCode !== null) {
      activeChildren.delete(child)
      finish()
    }
  })
}

const isLostError = (error: unknown): boolean => {
  const code = (error as { readonly code?: unknown } | undefined)?.code
  return typeof code === "string" && LOST_ERROR_CODES.has(code)
}

/** The server must not keep an idle host alive, and the host must not exit while a request is pending. */
export const holdHostWhilePending = (api: API): void => {
  const client = clientOf(api)
  let pending = 0
  const each = (act: "ref" | "unref"): void => {
    const child = rememberProcess(client)
    for (const handle of [child, child?.stdin, child?.stdout]) handle?.[act]?.()
  }
  const wrap = (send: Send): Send => {
    return async (...args) => {
      if (pending++ === 0) each("ref")
      try {
        const result = await send.apply(client, [...args])
        rememberProcess(client)
        return result
      } catch (error) {
        if (isLostError(error)) stopped.add(client)
        if (!hasStopped(client)) throw error
        throw new CompilerLostError(`The TypeScript compiler stopped. ${client.failure?.message ?? String(error)}`, { cause: error })
      } finally {
        if (--pending === 0) each("unref")
      }
    }
  }
  client.apiRequest = wrap(client.apiRequest)
  client.apiRequestBinary = wrap(client.apiRequestBinary)
}

interface Loaded {
  readonly api: API
  readonly createFileSystem: typeof import("tsrs/fs").createFileSystem
}
let loaded: Promise<Loaded> | undefined
const resolvedApis = new WeakMap<Promise<Loaded>, API>()

const load = async (): Promise<Loaded> => {
  const [{ API }, { createFileSystem }] = await Promise.all([import("tsrs/async"), import("tsrs/fs")])
  const api = new API({ cwd: "/" })
  holdHostWhilePending(api)
  return { api, createFileSystem }
}

const isLost = ({ api }: Loaded): boolean => isApiLost(api)

/** Start the server on first use. After a failed start or a lost server, the next call starts a new one. */
export const compilerApi = async (): Promise<Loaded> => {
  const current = loaded
  if (current !== undefined && isLost(await current) && loaded === current) loaded = undefined
  if (loaded === undefined) {
    const next = load().then(
      (server) => {
        resolvedApis.set(next, server.api)
        return server
      },
      (error: unknown) => {
        if (loaded === next) loaded = undefined
        throw error
      }
    )
    loaded = next
  }
  return loaded
}

/** Run a request that holds all its inputs. When the server dies unexpectedly, run it once more on a new server. */
const onServer = async <T>(request: (server: Loaded) => Promise<T>): Promise<T> => {
  const server = await compilerApi()
  try {
    return await request(server)
  } catch (error) {
    if (!(error instanceof CompilerLostError) || isApiClosing(server.api)) throw error
    return await request(await compilerApi())
  }
}

/** Start the compiler and give its package version. */
export const compilerVersion = async (): Promise<string> => {
  const [{ default: manifest }] = await Promise.all([import("tsrs/package.json", { with: { type: "json" } }), compilerApi()])
  return `tsrs v${manifest.version}`
}

export const closeCompiler = async (): Promise<void> => {
  const current = loaded
  loaded = undefined
  // Mark closing synchronously before awaiting so concurrent onServer calls never respawn during teardown.
  const api = current !== undefined ? resolvedApis.get(current) : undefined
  if (api !== undefined) {
    const client = clientOf(api)
    closingClients.add(client)
    stopped.add(client)
  }
  await Promise.all([current?.then(({ api: serverApi }) => closeApiBounded(serverApi)), closeResolver()])
}

/** TypeScript 7 switches `strict` on by default. Callers name the checks that they want. */
const withOldDefaults = (options: CompilerOptions): CompilerOptions => ({ strict: false, ...options })

/** Emit JavaScript. A file without imports or exports starts with a `"use strict"` directive. */
export const transpileModule = async (code: string, fileName: string, compilerOptions: CompilerOptions): Promise<string> =>
  onServer(async ({ api }) => (await api.transpileModule(code, { fileName, compilerOptions: withOldDefaults(compilerOptions) })).outputText)

// The server reads the language from the extension and shares one tree between equal
// inputs. Two projects can hold equal files with different meanings, so each batch gets a
// root directory of its own, and no tree or symbol belongs to two programs.
let batches = 0
const newRoot = (): string => `/__sp${(++batches).toString(36)}`
const compiled = /\.(?:[cm]?[jt]s|[jt]sx|json)$/i
const compilerPath = (root: string, path: string, as: SourceInput["as"] = ".ts"): string => {
  const rooted = path.startsWith("/") ? root + path : `${root}/-/${path.replaceAll("../", "__up__/")}`
  return compiled.test(path) ? rooted : `${rooted}.__sp${as}`
}
/** Give the names that the caller used in text from the server. */
const callerText = (root: string) => {
  const scope = new RegExp(root + "_file[0-9]+(?=/)", "g")
  return (text: string): string =>
    text.includes(root)
      ? text
          .replaceAll(scope, root)
          .replaceAll(`${root}/-/`, "")
          .replaceAll(root, "")
          .replaceAll(/\.__sp(?:\.[jt]sx?)?/g, "")
          .replaceAll("__up__/", "../")
      : text
}

// The compiler caches module names per containing directory. Two files in
// the same source directory can have different caller-resolved import maps.
// Put each explicitly mapped file in a private virtual directory, including
// all incoming edges to that file. Keep the original path on the source tree.
const importLayout = (root: string, sources: readonly SourceInput[], edges: readonly ImportEdge[]) => {
  const perFile = new Map<string, Map<string, string>>()
  const perDir = new Map<string, Map<string, string>>()
  for (const edge of edges) {
    const file = "importer" in edge
    const byOwner = file ? perFile : perDir
    const owner = file ? edge.importer : edge.directory
    const entries = byOwner.get(owner) ?? new Map<string, string>()
    const old = entries.get(edge.specifier)
    if (old !== undefined && old !== edge.target) throw new TypeError("Conflicting import targets for " + edge.specifier + " in " + owner)
    entries.set(edge.specifier, edge.target)
    byOwner.set(owner, entries)
  }
  const paths = new Map(sources.map(({ path, as }, i) => [path, compilerPath(perFile.has(path) ? root + "_file" + i : root, path, as)]))
  const physical = (path: string) => paths.get(path) ?? compilerPath(root, path)
  const entries = new Map<string, { moduleName: string; containingDirectory: string; result: { resolvedFileName: string } }>()
  for (const { path } of sources) {
    const file = physical(path)
    const containingDirectory = file.slice(0, file.lastIndexOf("/"))
    const directory = path.slice(0, Math.max(0, path.lastIndexOf("/"))) || "/"
    for (const imports of [perDir.get(directory), perFile.get(path)]) {
      if (!imports) continue
      for (const [moduleName, target] of imports)
        entries.set(containingDirectory + "\0" + moduleName, { moduleName, containingDirectory, result: { resolvedFileName: physical(target) } })
    }
  }
  return { physical, entries: [...entries.values()] }
}

const rename = (item: ast.SourceFile | Diagnostic, path: string): void => void Object.defineProperty(item, "fileName", { value: path, enumerable: true, configurable: true })

const errorsByFile = new WeakMap<ast.SourceFile, readonly Diagnostic[]>()
/** Syntax errors of a file that this module parsed. */
export const syntaxErrorsOf = (file: ast.SourceFile): readonly Diagnostic[] => {
  const errors = errorsByFile.get(file)
  if (errors === undefined) throw new Error(`No parse result is recorded for ${file.fileName}`)
  return errors
}

interface Opened {
  readonly snapshot: Snapshot
  readonly program: RemoteProgram
  readonly files: ReadonlyMap<string, ast.SourceFile>
  readonly errors: readonly Diagnostic[]
}

const open = async (
  { api, createFileSystem }: Loaded,
  root: string,
  sources: readonly SourceInput[],
  compilerOptions: CompilerOptions,
  options?: CreateProgramOptions,
  physical: (path: string, as?: SourceInput["as"]) => string = (path, as) => compilerPath(root, path, as),
  control?: ParseSourcesOptions
): Promise<Opened> => {
  const signal = control?.signal
  throwIfAborted(signal)
  const snapshot = await api.createSnapshot({
    fileSystem: createFileSystem(sources.map(({ path, code, as }) => [physical(path, as), code] as const)),
    createPrograms: [
      {
        rootFiles: sources.map(({ path, as }) => physical(path, as)),
        compilerOptions: withOldDefaults(compilerOptions),
        ...(options === undefined ? {} : { options }),
      },
    ],
  })
  try {
    throwIfAborted(signal)
    const program = snapshot.operation.createdPrograms[0] as RemoteProgram
    const errors: readonly Diagnostic[] = control?.skipDiagnostics ? [] : await program.getSyntacticDiagnostics()
    throwIfAborted(signal)
    const files: (readonly [string, ast.SourceFile])[] = []
    for (let i = 0; i < sources.length; i += GET_SOURCE_FILE_CHUNK) {
      throwIfAborted(signal)
      const chunk = sources.slice(i, i + GET_SOURCE_FILE_CHUNK)
      const parsed = await Promise.all(
        chunk.map(async ({ path, as }) => {
          const file = await program.getSourceFile(physical(path, as))
          if (file === undefined) throw new Error(`tsrs did not return a tree for ${path}`)
          installBodyGetterFix(file)
          rename(file, path)
          return [path, file] as const
        })
      )
      for (const entry of parsed) files.push(entry)
    }
    throwIfAborted(signal)
    const byPath = new Map(files)
    if (!control?.skipDiagnostics) {
      const grouped = Map.groupBy(errors, (error) => String(error.fileName))
      for (const { path, as } of sources) errorsByFile.set(byPath.get(path)!, grouped.get(physical(path, as)) ?? [])
      const text = callerText(root)
      for (const error of errors) if (error.fileName !== undefined) rename(error, text(error.fileName))
    }
    return { snapshot, program, files: byPath, errors }
  } catch (error) {
    // After a lost server this fails too, and the first error is the useful one.
    await snapshot.dispose().catch(() => undefined)
    throw asAbortedIfSignal(error, signal)
  }
}

/** Parse many files with one request. The trees stay valid after the snapshot is released. */
export const parseSources = async (sources: readonly SourceInput[], opts?: ParseSourcesOptions): Promise<ReadonlyMap<string, ast.SourceFile>> => {
  throwIfAborted(opts?.signal)
  if (sources.length === 0) return new Map()
  const parseOpts = { noLib: true, noResolve: true, allowJs: true, noEmit: true, jsx: 1, target: 99, module: 99 } as const
  try {
    return await onServer(async (server) => {
      throwIfAborted(opts?.signal)
      const opened = await open(server, newRoot(), sources, parseOpts, undefined, undefined, opts)
      await opened.snapshot.dispose()
      throwIfAborted(opts?.signal)
      return opened.files
    })
  } catch (error) {
    throw asAbortedIfSignal(error, opts?.signal)
  }
}

/** Parse one file. The extension of `path` selects the language, and `as` selects it for code from another file type. */
export const parseSource = async (path: string, code: string, as?: SourceInput["as"]): Promise<ast.SourceFile> => (await parseSources([{ path, code, as }])).get(path)!

// Callers share cached programs, so no caller can know when the last one is finished.
const abandoned = new FinalizationRegistry<Snapshot>((snapshot) => {
  if (loaded !== undefined && !snapshot.isDisposed()) snapshot.dispose().catch(() => undefined)
})

/** Create a type-checked program from in-memory files. `edges` replaces resolution when it is present. */
export const createProgram = async (sources: readonly SourceInput[], options: CompilerOptions, edges?: readonly ImportEdge[], signal?: AbortSignal): Promise<CompilerProgram> => {
  throwIfAborted(signal)
  try {
    return await onServer((server) => programOn(server, sources, options, edges, signal))
  } catch (error) {
    throw asAbortedIfSignal(error, signal)
  }
}

const programOn = async (
  server: Loaded,
  sources: readonly SourceInput[],
  options: CompilerOptions,
  edges?: readonly ImportEdge[],
  signal?: AbortSignal
): Promise<CompilerProgram> => {
  throwIfAborted(signal)
  const root = newRoot()
  const text = callerText(root)
  const layout = edges === undefined ? undefined : importLayout(root, sources, edges)
  const resolver = layout === undefined ? undefined : await server.api.createModuleResolver(options, { moduleResolutions: { fallback: "unresolved", entries: layout.entries } })
  try {
    throwIfAborted(signal)
    const opened = await open(server, root, sources, options, resolver ? { moduleResolver: resolver } : undefined, layout?.physical, signal ? { signal } : undefined)
    const project = opened.program.getProject()
    const checker = new TypeChecker(project.checker, project, opened.files, text)
    abandoned.register(checker, opened.snapshot)
    return {
      checker,
      getCompilerOptions: () => options,
      getSourceFile: (path) => opened.files.get(path),
      getSourceFiles: () => [...opened.files.values()],
      getSyntacticDiagnostics: (file) => (file === undefined ? opened.errors : syntaxErrorsOf(file)),
      getSemanticDiagnostics: async () => {
        const errors = await opened.program.getSemanticDiagnostics()
        for (const error of errors) if (error.fileName?.startsWith(root)) rename(error, text(error.fileName))
        return errors
      },
      dispose: () => opened.snapshot.dispose(),
    }
  } finally {
    await resolver?.dispose().catch(() => undefined)
  }
}

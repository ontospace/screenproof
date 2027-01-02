// One shared tsrs server for the process. Each program gets its own in-memory file system.
import type * as ast from "tsrs/ast"
import type { API, CreateProgramOptions, Diagnostic, Program as RemoteProgram, RawCompilerOptions, Snapshot } from "tsrs/async"
import { TypeChecker } from "./checker"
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
interface ClientInternals {
  readonly failure?: Error
  apiRequest: Send
  apiRequestBinary: Send
  readonly process?: Refable & { readonly stdin?: Refable | null; readonly stdout?: Refable | null }
}

/** The compiler process ended during a request. The request has no answer, so no result can rest on it. */
export class CompilerLostError extends Error {
  override readonly name = "CompilerLostError"
}

// A write to a stopped server can fail before the client sees that the server closed the connection.
const stopped = new WeakSet<ClientInternals>()
const hasStopped = (client: ClientInternals): boolean => client.failure !== undefined || stopped.has(client)

/** The server must not keep an idle host alive, and the host must not exit while a request is pending. */
export const holdHostWhilePending = (api: API): void => {
  const { client } = api as unknown as { readonly client: ClientInternals }
  let pending = 0
  const each = (act: "ref" | "unref"): void => {
    const child = client.process
    for (const handle of [child, child?.stdin, child?.stdout]) handle?.[act]?.()
  }
  const wrap = (send: Send): Send => {
    return async (...args) => {
      if (pending++ === 0) each("ref")
      try {
        return await send.apply(client, [...args])
      } catch (error) {
        if ((error as { readonly code?: unknown } | undefined)?.code === "EPIPE") stopped.add(client)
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

const load = async (): Promise<Loaded> => {
  const [{ API }, { createFileSystem }] = await Promise.all([import("tsrs/async"), import("tsrs/fs")])
  const api = new API({ cwd: "/" })
  holdHostWhilePending(api)
  return { api, createFileSystem }
}

const isLost = ({ api }: Loaded): boolean => hasStopped((api as unknown as { readonly client: ClientInternals }).client)

/** Start the server on first use. After a failed start or a lost server, the next call starts a new one. */
export const compilerApi = async (): Promise<Loaded> => {
  const current = loaded
  if (current !== undefined && isLost(await current) && loaded === current) loaded = undefined
  loaded ??= load().catch((error: unknown) => {
    loaded = undefined
    throw error
  })
  return loaded
}

/** Run a request that holds all its inputs. When the server is lost during the request, run it once more on a new server. */
const onServer = async <T>(request: (server: Loaded) => Promise<T>): Promise<T> => {
  const server = await compilerApi()
  try {
    return await request(server)
  } catch (error) {
    if (!(error instanceof CompilerLostError)) throw error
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
  await Promise.all([current?.then(({ api }) => api.close()), closeResolver()])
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
  physical: (path: string, as?: SourceInput["as"]) => string = (path, as) => compilerPath(root, path, as)
): Promise<Opened> => {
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
    const program = snapshot.operation.createdPrograms[0] as RemoteProgram
    const [errors, files] = await Promise.all([
      program.getSyntacticDiagnostics(),
      Promise.all(
        sources.map(async ({ path, as }) => {
          const file = await program.getSourceFile(physical(path, as))
          if (file === undefined) throw new Error(`tsrs did not return a tree for ${path}`)
          rename(file, path)
          return [path, file] as const
        })
      ),
    ])
    const byPath = new Map(files)
    const grouped = Map.groupBy(errors, (error) => String(error.fileName))
    for (const { path, as } of sources) errorsByFile.set(byPath.get(path)!, grouped.get(physical(path, as)) ?? [])
    const text = callerText(root)
    for (const error of errors) if (error.fileName !== undefined) rename(error, text(error.fileName))
    return { snapshot, program, files: byPath, errors }
  } catch (error) {
    // After a lost server this fails too, and the first error is the useful one.
    await snapshot.dispose().catch(() => undefined)
    throw error
  }
}

/** Parse many files with one request. The trees stay valid after the snapshot is released. */
export const parseSources = async (sources: readonly SourceInput[]): Promise<ReadonlyMap<string, ast.SourceFile>> => {
  if (sources.length === 0) return new Map()
  return await onServer(async (server) => {
    const opened = await open(server, newRoot(), sources, { noLib: true, noResolve: true, allowJs: true, noEmit: true, jsx: 1, target: 99, module: 99 })
    await opened.snapshot.dispose()
    return opened.files
  })
}

/** Parse one file. The extension of `path` selects the language, and `as` selects it for code from another file type. */
export const parseSource = async (path: string, code: string, as?: SourceInput["as"]): Promise<ast.SourceFile> => (await parseSources([{ path, code, as }])).get(path)!

// Callers share cached programs, so no caller can know when the last one is finished.
const abandoned = new FinalizationRegistry<Snapshot>((snapshot) => {
  if (loaded !== undefined && !snapshot.isDisposed()) snapshot.dispose().catch(() => undefined)
})

/** Create a type-checked program from in-memory files. `edges` replaces resolution when it is present. */
export const createProgram = (sources: readonly SourceInput[], options: CompilerOptions, edges?: readonly ImportEdge[]): Promise<CompilerProgram> =>
  onServer((server) => programOn(server, sources, options, edges))

const programOn = async (server: Loaded, sources: readonly SourceInput[], options: CompilerOptions, edges?: readonly ImportEdge[]): Promise<CompilerProgram> => {
  const root = newRoot()
  const text = callerText(root)
  const layout = edges === undefined ? undefined : importLayout(root, sources, edges)
  const resolver =
    layout === undefined
      ? undefined
      : await server.api.createModuleResolver(options, {
          moduleResolutions: {
            fallback: "unresolved",
            entries: layout.entries,
          },
        })
  try {
    const opened = await open(server, root, sources, options, resolver === undefined ? undefined : { moduleResolver: resolver }, layout?.physical)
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

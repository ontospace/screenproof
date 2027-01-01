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
}

/** One import edge that the caller already resolved. */
export interface ImportEdge {
  readonly directory: string
  readonly specifier: string
  readonly target: string
}

export interface CompilerProgram {
  readonly checker: TypeChecker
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

const isLost = ({ api }: Loaded): boolean => (api as unknown as { readonly client: ClientInternals }).client.failure !== undefined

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

export const closeCompiler = async (): Promise<void> => {
  const current = loaded
  loaded = undefined
  await Promise.all([current?.then(({ api }) => api.close()), closeResolver()])
}

/** JavaScript that the compiler emits for one file, without type checks. */
export const transpileModule = async (code: string, fileName: string, compilerOptions: CompilerOptions): Promise<string> => {
  const { api } = await compilerApi()
  return (await api.transpileModule(code, { fileName, compilerOptions })).outputText
}

// The server makes paths absolute and shares one tree between equal inputs. Relative
// inputs get a directory of their own, so a tree that reports a relative path is never
// the tree of a program.
const internalPath = (path: string): string => (path.startsWith("/") ? path : `/__sp_relative__/${path.replaceAll("../", "__up__/")}`)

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

const open = async (sources: readonly SourceInput[], compilerOptions: CompilerOptions, options?: CreateProgramOptions): Promise<Opened> => {
  const { api, createFileSystem } = await compilerApi()
  const snapshot = await api.createSnapshot({
    fileSystem: createFileSystem(sources.map(({ path, code }) => [path, code] as const)),
    createPrograms: [{ rootFiles: sources.map(({ path }) => path), compilerOptions, ...(options === undefined ? {} : { options }) }],
  })
  try {
    const program = snapshot.operation.createdPrograms[0] as RemoteProgram
    const [errors, files] = await Promise.all([
      program.getSyntacticDiagnostics(),
      Promise.all(
        sources.map(async ({ path }) => {
          const file = await program.getSourceFile(path)
          if (file === undefined) throw new Error(`tsrs did not return a tree for ${path}`)
          return [path, file] as const
        })
      ),
    ])
    const grouped = Map.groupBy(errors, (error) => String(error.fileName))
    for (const [path, file] of files) errorsByFile.set(file, grouped.get(path) ?? [])
    return { snapshot, program, files: new Map(files), errors }
  } catch (error) {
    await snapshot.dispose()
    throw error
  }
}

/** Parse many files with one request. The trees stay valid after the snapshot is released. */
export const parseSources = async (sources: readonly SourceInput[]): Promise<ReadonlyMap<string, ast.SourceFile>> => {
  if (sources.length === 0) return new Map()
  const inputs = sources.map(({ path, code }) => ({ path: internalPath(path), code }))
  const opened = await open(inputs, { noLib: true, noResolve: true, allowJs: true, noEmit: true, jsx: 1, target: 99, module: 99 })
  await opened.snapshot.dispose()
  return new Map(
    sources.map(({ path }) => {
      const file = opened.files.get(internalPath(path))!
      if (file.fileName !== path) Object.defineProperty(file, "fileName", { value: path, enumerable: true, configurable: true })
      return [path, file]
    })
  )
}

/** Parse one file. The extension of `path` selects the language. */
export const parseSource = async (path: string, code: string): Promise<ast.SourceFile> => (await parseSources([{ path, code }])).get(path)!

// Callers share cached programs, so no caller can know when the last one is finished.
const abandoned = new FinalizationRegistry<Snapshot>((snapshot) => {
  if (loaded !== undefined && !snapshot.isDisposed()) snapshot.dispose().catch(() => undefined)
})

/** Create a type-checked program from in-memory files. `edges` replaces resolution when it is present. */
export const createProgram = async (sources: readonly SourceInput[], options: CompilerOptions, edges?: readonly ImportEdge[]): Promise<CompilerProgram> => {
  const { api } = await compilerApi()
  const resolver =
    edges === undefined
      ? undefined
      : await api.createModuleResolver(options, {
          moduleResolutions: {
            fallback: "unresolved",
            entries: [...new Map(edges.map((edge) => [`${edge.directory}\0${edge.specifier}`, edge])).values()].map(({ directory, specifier, target }) => ({
              moduleName: specifier,
              containingDirectory: directory,
              result: { resolvedFileName: target },
            })),
          },
        })
  try {
    const opened = await open(sources, options, resolver === undefined ? undefined : { moduleResolver: resolver })
    const project = opened.program.getProject()
    const checker = new TypeChecker(project.checker, project, opened.files)
    abandoned.register(checker, opened.snapshot)
    return {
      checker,
      getSourceFile: (path) => opened.files.get(path),
      getSourceFiles: () => [...opened.files.values()],
      getSyntacticDiagnostics: (file) => (file === undefined ? opened.errors : syntaxErrorsOf(file)),
      getSemanticDiagnostics: () => opened.program.getSemanticDiagnostics(),
      dispose: () => opened.snapshot.dispose(),
    }
  } finally {
    await resolver?.dispose()
  }
}

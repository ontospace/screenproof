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

/** JavaScript that the compiler emits for one file, without type checks. */
/** Emit JavaScript. A file without imports or exports starts with a `"use strict"` directive. */
export const transpileModule = async (code: string, fileName: string, compilerOptions: CompilerOptions): Promise<string> => {
  const { api } = await compilerApi()
  return (await api.transpileModule(code, { fileName, compilerOptions: withOldDefaults(compilerOptions) })).outputText
}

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
const callerText =
  (root: string) =>
  (text: string): string =>
    text.includes(root)
      ? text
          .replaceAll(`${root}/-/`, "")
          .replaceAll(root, "")
          .replaceAll(/\.__sp(?:\.[jt]sx?)?/g, "")
          .replaceAll("__up__/", "../")
      : text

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

const open = async (root: string, sources: readonly SourceInput[], compilerOptions: CompilerOptions, options?: CreateProgramOptions): Promise<Opened> => {
  const { api, createFileSystem } = await compilerApi()
  const snapshot = await api.createSnapshot({
    fileSystem: createFileSystem(sources.map(({ path, code, as }) => [compilerPath(root, path, as), code] as const)),
    createPrograms: [
      {
        rootFiles: sources.map(({ path, as }) => compilerPath(root, path, as)),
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
          const file = await program.getSourceFile(compilerPath(root, path, as))
          if (file === undefined) throw new Error(`tsrs did not return a tree for ${path}`)
          rename(file, path)
          return [path, file] as const
        })
      ),
    ])
    const byPath = new Map(files)
    const grouped = Map.groupBy(errors, (error) => String(error.fileName))
    for (const { path, as } of sources) errorsByFile.set(byPath.get(path)!, grouped.get(compilerPath(root, path, as)) ?? [])
    const text = callerText(root)
    for (const error of errors) if (error.fileName !== undefined) rename(error, text(error.fileName))
    return { snapshot, program, files: byPath, errors }
  } catch (error) {
    await snapshot.dispose()
    throw error
  }
}

/** Parse many files with one request. The trees stay valid after the snapshot is released. */
export const parseSources = async (sources: readonly SourceInput[]): Promise<ReadonlyMap<string, ast.SourceFile>> => {
  if (sources.length === 0) return new Map()
  const opened = await open(newRoot(), sources, { noLib: true, noResolve: true, allowJs: true, noEmit: true, jsx: 1, target: 99, module: 99 })
  await opened.snapshot.dispose()
  return opened.files
}

/** Parse one file. The extension of `path` selects the language, and `as` selects it for code from another file type. */
export const parseSource = async (path: string, code: string, as?: SourceInput["as"]): Promise<ast.SourceFile> => (await parseSources([{ path, code, as }])).get(path)!

// Callers share cached programs, so no caller can know when the last one is finished.
const abandoned = new FinalizationRegistry<Snapshot>((snapshot) => {
  if (loaded !== undefined && !snapshot.isDisposed()) snapshot.dispose().catch(() => undefined)
})

/** Create a type-checked program from in-memory files. `edges` replaces resolution when it is present. */
export const createProgram = async (sources: readonly SourceInput[], options: CompilerOptions, edges?: readonly ImportEdge[]): Promise<CompilerProgram> => {
  const { api } = await compilerApi()
  const root = newRoot()
  const text = callerText(root)
  const resolver =
    edges === undefined
      ? undefined
      : await api.createModuleResolver(options, {
          moduleResolutions: {
            fallback: "unresolved",
            entries: [...new Map(edges.map((edge) => [`${edge.directory}\0${edge.specifier}`, edge])).values()].map(({ directory, specifier, target }) => ({
              moduleName: specifier,
              containingDirectory: directory === "/" ? root : root + directory,
              result: { resolvedFileName: compilerPath(root, target) },
            })),
          },
        })
  try {
    const opened = await open(root, sources, options, resolver === undefined ? undefined : { moduleResolver: resolver })
    const project = opened.program.getProject()
    const checker = new TypeChecker(project.checker, project, opened.files, text)
    abandoned.register(checker, opened.snapshot)
    return {
      checker,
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
    await resolver?.dispose()
  }
}

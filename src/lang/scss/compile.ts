// SCSS and Sass front end. sass-embedded from the user's project compiles each entry, and its source map gives the authored lines.
import { LEAST_UPPER_BOUND, originalPositionFor, TraceMap } from "@jridgewell/trace-mapping"
import type { AsyncCompiler, CompileResult, Exception } from "sass-embedded"
import type { CssSite } from "../css/model"
import { nodeBuiltin } from "../host"
import { projectFiles, type ProjectFiles, type StyleProject } from "./files"
import { unknownFunction } from "./functions"
import { projectImporter, type ProjectImporter } from "./importer"
import { failedSource, type CompiledSource } from "./origin"

type SassCompiler = Pick<typeof import("sass-embedded"), "initAsyncCompiler" | "info" | "Logger">

export interface SassEntry {
  /** Name of the compiled stylesheet. Two blocks of one component need different names. */
  readonly filePath: string
  /** Project path of the file that has the source. */
  readonly file: string
  readonly source: string
  readonly syntax: "scss" | "indented"
}

export interface SassOptions {
  /** Folders relative to the project root. The root and each node_modules folder up to it are always present. */
  readonly loadPaths?: readonly string[]
  readonly timeoutMs?: number
  readonly signal?: AbortSignal
}

export interface SassOutput {
  readonly sheets: readonly CompiledSource[]
  /** Project paths of every file that an entry loaded. */
  readonly loaded: ReadonlySet<string>
  /** Version of the compiler that ran. */
  readonly version?: string
}

const missingCompiler = "SCSS and Sass need the package 'sass-embedded', which is not installed in this project. Install it to check this stylesheet."

const loadCompiler = (root: string): SassCompiler | undefined => {
  try {
    const load = nodeBuiltin("node:module")?.createRequire(nodeBuiltin("node:path")!.join(root, "package.json"))
    const compiler = load?.("sass-embedded") as Partial<SassCompiler> | undefined
    return typeof compiler?.initAsyncCompiler === "function" ? (compiler as SassCompiler) : undefined
  } catch {
    return undefined
  }
}

/** Authored site of each generated line. A line without a mapping belongs to the line before it. */
const siteReader = (result: CompileResult, files: ProjectFiles, entry: SassEntry): ((line: number) => CssSite) => {
  const url = nodeBuiltin("node:url")!
  const map = new TraceMap(result.sourceMap as unknown as ConstructorParameters<typeof TraceMap>[0])
  return (line) => {
    for (let at = line; at > 0; at -= 1) {
      const found = originalPositionFor(map, { line: at, column: 0, bias: LEAST_UPPER_BOUND })
      if (found.source === null) continue
      const file = found.source.startsWith("file:") ? files.relative(url.fileURLToPath(found.source)) : entry.file
      return { file, line: found.line }
    }
    return { file: entry.file, line: 1 }
  }
}

const rejected = (error: unknown, files: ProjectFiles, entry: SassEntry, { missed }: ProjectImporter): CompiledSource => {
  const { sassMessage, span, message } = error as Partial<Exception> & { readonly message?: string }
  const text = (sassMessage ?? message ?? String(error)).split("\n")[0]!
  const references = missed.size === 0 ? "" : ` Not found: ${[...missed].map((reference) => `'${reference}'`).join(", ")}.`
  const file = span?.url?.protocol === "file:" ? files.relative(nodeBuiltin("node:url")!.fileURLToPath(span.url)) : entry.file
  return failedSource(entry.filePath, span === undefined ? 1 : span.start.line + 1, `Sass cannot compile this stylesheet: ${text.replace(/\.$/, "")}.${references}`, file)
}

class SassTimeout extends Error {}

/** Compile each entry with contained file access. Project configuration, functions and importers never run. */
export const compileSass = async (project: StyleProject, entries: readonly SassEntry[], options: SassOptions = {}): Promise<SassOutput> => {
  const loaded = new Set<string>()
  if (entries.length === 0) return { sheets: [], loaded }
  const fail = (message: string): SassOutput => ({ sheets: entries.map((entry) => failedSource(entry.filePath, 1, message, entry.file)), loaded })
  const files = projectFiles(project)
  const sass = files && loadCompiler(files.root)
  if (files === undefined || sass === undefined) return fail(missingCompiler)
  const version = sass.info.split("\n")[0]!.split("\t")[1] ?? "unknown"
  let compiler: AsyncCompiler
  try {
    compiler = await sass.initAsyncCompiler()
  } catch (error) {
    return fail(`The package 'sass-embedded' did not start: ${error instanceof Error ? error.message : String(error)}`)
  }
  // A stylesheet can loop without an end. Only the end of the compiler process stops it.
  const { process: child } = compiler as unknown as { readonly process?: { readonly kill: (signal: "SIGKILL") => boolean } }
  let stopped: string | undefined
  const limit = options.timeoutMs ?? 30_000
  let interrupt: (reason: string) => void = () => undefined
  const interrupted = new Promise<never>((_resolve, reject) => {
    interrupt = (reason) => {
      stopped ??= reason
      reject(new SassTimeout(reason))
    }
  })
  interrupted.catch(() => undefined)
  const timer = globalThis.setTimeout(() => interrupt(`it did not finish in ${limit} ms`), limit)
  const abort = (): void => interrupt("the analysis was cancelled")
  if (options.signal?.aborted === true) abort()
  options.signal?.addEventListener("abort", abort, { once: true })

  const compile = async (entry: SassEntry): Promise<CompiledSource> => {
    const access = projectImporter(files, options.loadPaths ?? [])
    const url = nodeBuiltin("node:url")!.pathToFileURL(nodeBuiltin("node:path")!.join(files.root, entry.file))
    try {
      if (stopped !== undefined) throw new SassTimeout(stopped)
      const running = compiler.compileStringAsync(entry.source, {
        url,
        syntax: entry.syntax,
        importer: access.importer,
        importers: [access.importer],
        sourceMap: true,
        style: "expanded",
        charset: false,
        logger: sass.Logger.silent,
      })
      running.catch(() => undefined)
      const result = await Promise.race([running, interrupted])
      const foreign = result.loadedUrls.find(
        (item) => item.href !== url.href && !(item.protocol === "file:" && access.loaded.has(files.relative(nodeBuiltin("node:url")!.fileURLToPath(item))))
      )
      if (foreign !== undefined) return failedSource(entry.filePath, 1, `Sass loaded '${foreign.href}' without the file access of Screenproof.`, entry.file)
      const site = siteReader(result, files, entry)
      const sheet: CompiledSource = { filePath: entry.filePath, source: result.css, origin: { site, entry: entry.file } }
      const call = unknownFunction(sheet)
      if (call === undefined) return sheet
      const at = site(call.line)
      return failedSource(
        entry.filePath,
        at.line,
        `'${call.name}()' is not a Sass or CSS function here. If the JavaScript build configuration defines it, the output depends on code that Screenproof does not run.`,
        at.file
      )
    } catch (error) {
      if (error instanceof SassTimeout) return failedSource(entry.filePath, 1, `Sass stopped before it compiled this stylesheet: ${error.message}.`, entry.file)
      return rejected(error, files, entry, access)
    } finally {
      for (const file of access.loaded) loaded.add(file)
    }
  }
  try {
    return { sheets: await Promise.all(entries.map(compile)), loaded, version }
  } finally {
    globalThis.clearTimeout(timer)
    options.signal?.removeEventListener("abort", abort)
    if (stopped === undefined) await compiler.dispose()
    else child?.kill("SIGKILL")
  }
}

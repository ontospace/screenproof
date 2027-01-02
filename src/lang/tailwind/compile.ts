// Tailwind CSS v4 front end. The project's own compiler gives the theme, the variants and the utilities.
import type { CssSite, CssSource } from "../css/model"
import { sourceStructure, type SourceRule } from "../css/positions"
import { componentValues } from "../css/tokens"
import { nodeBuiltin } from "../host"
import { projectFiles, type ProjectFiles, type StyleProject } from "../scss/files"
import { failedSource, type CompiledSource } from "../scss/origin"

type Tailwind = Pick<typeof import("tailwindcss"), "compile">
type Compiled = Awaited<ReturnType<Tailwind["compile"]>>

/** At-rules that only the Tailwind compiler reads. */
const directives = new Set(["tailwind", "theme", "apply", "utility", "variant", "custom-variant", "source", "plugin", "config", "reference"])

const importedName = (rule: SourceRule): string | undefined => {
  const [first, , third] = componentValues(rule.prelude) ?? []
  return first?.kind === "string" ? first.value : first?.kind === "ident" && first.value.toLowerCase() === "url" ? third?.value : undefined
}

const isPackage = (name: string | undefined): boolean => name === "tailwindcss" || name?.startsWith("tailwindcss/") === true

const firstRule = (rules: readonly SourceRule[], matches: (rule: SourceRule) => boolean): SourceRule | undefined => {
  for (const rule of rules) {
    const found = matches(rule) ? rule : firstRule(rule.rules, matches)
    if (found !== undefined) return found
  }
  return undefined
}

const isDirective = (rule: SourceRule): boolean =>
  rule.kind === "at-rule" && (directives.has(rule.name.toLowerCase()) || (rule.name.toLowerCase() === "import" && isPackage(importedName(rule))))

/** The first Tailwind directive, or undefined when the stylesheet is plain CSS. */
export const tailwindDirective = (source: string): { readonly name: string; readonly line: number } | undefined =>
  // Every directive starts with this character.
  source.includes("@") ? firstRule(sourceStructure(source).rules, isDirective) : undefined

interface Installed {
  readonly version: string
  readonly folder: string
  readonly module?: Tailwind
}

const installed = (root: string): Installed | undefined => {
  const path = nodeBuiltin("node:path")!
  const load = nodeBuiltin("node:module")!.createRequire(path.join(root, "package.json"))
  try {
    const manifest = load.resolve("tailwindcss/package.json")
    const { version } = load(manifest) as { readonly version: string }
    const base = { version, folder: path.dirname(manifest) }
    // Version 3 and older versions have no compile function without JavaScript configuration.
    if (Number.parseInt(version, 10) < 4) return base
    const module = load("tailwindcss") as Partial<Tailwind>
    return typeof module.compile === "function" ? { ...base, module: module as Tailwind } : base
  } catch {
    return undefined
  }
}

class TailwindGap extends Error {}

const stylesheetLoader = (files: ProjectFiles, folder: string) => {
  const path = nodeBuiltin("node:path")!
  const fs = nodeBuiltin("node:fs")!
  const fromPackage = (id: string): string | undefined => {
    const name = id === "tailwindcss" ? "index.css" : id.slice("tailwindcss/".length)
    return [name, `${name}.css`].map((file) => path.join(folder, file)).find((file) => path.dirname(file) === folder && file.endsWith(".css") && fs.existsSync(file))
  }
  const fromProject = (id: string, base: string): string | undefined => {
    const direct = path.resolve(base, id)
    if (id.startsWith(".") || id.startsWith("/") || files.exists(direct)) return files.exists(direct) ? direct : undefined
    for (const packages of files.packageFolders(base)) {
      const target = path.join(packages, id)
      if (files.exists(target)) return target
      const entry = files.manifest(target)?.["style"]
      if (typeof entry === "string") return path.join(target, entry)
    }
    return undefined
  }
  return async (id: string, base: string) => {
    const own = isPackage(id) ? fromPackage(id) : undefined
    const file = own ?? fromProject(id, base)
    const content = file === undefined ? undefined : own === undefined ? files.read(file) : fs.readFileSync(file, "utf8")
    if (file === undefined || content === undefined) throw new TailwindGap(`'${id}' is missing from the project`)
    return { path: file, base: path.dirname(file), content }
  }
}

/** Authored site of each generated line. A generated utility belongs to the directive that emits it. */
const siteReader = (compiled: Compiled, files: ProjectFiles, folder: string, entry: CssSite): ((line: number) => CssSite) => {
  const path = nodeBuiltin("node:path")!
  const lines = new Map<number, CssSite>()
  // Version 4.0 has no source maps.
  const mappings = typeof compiled.buildSourceMap === "function" ? compiled.buildSourceMap().mappings : []
  for (const { generatedPosition, originalPosition } of mappings) {
    if (lines.has(generatedPosition.line)) continue
    const source = originalPosition?.source?.url
    const own = typeof source !== "string" || !path.isAbsolute(source) || path.dirname(source) === folder
    lines.set(generatedPosition.line, own ? entry : { file: files.relative(source), line: originalPosition!.line })
  }
  return (line) => lines.get(line) ?? entry
}

export interface TailwindOutput {
  readonly sheets: readonly CompiledSource[]
  readonly version?: string
}

/** Compile stylesheets with Tailwind directives. JavaScript configuration and plugins never run. */
export const compileTailwind = async (project: StyleProject, entries: readonly CssSource[], candidates: ReadonlySet<string>): Promise<TailwindOutput> => {
  const files = projectFiles(project)
  const found = files && installed(files.root)
  const fail = (source: CssSource, message: string, line = tailwindDirective(source.source)?.line ?? 1): CompiledSource => failedSource(source.filePath, line, message)
  const uses = ({ source }: CssSource): string => `'@${tailwindDirective(source)?.name ?? "import"}' needs Tailwind CSS`
  if (files === undefined || found === undefined)
    return { sheets: entries.map((entry) => fail(entry, `${uses(entry)}, but the package 'tailwindcss' is not installed in this project.`)) }
  const { version, folder, module } = found
  if (module === undefined)
    return {
      sheets: entries.map((entry) =>
        fail(entry, `Tailwind CSS ${version} builds from a JavaScript configuration, which Screenproof does not run. Version 4 has a CSS configuration.`)
      ),
    }
  const path = nodeBuiltin("node:path")!
  const loadStylesheet = stylesheetLoader(files, folder)
  const compile = async (entry: CssSource): Promise<CompiledSource> => {
    const file = path.resolve(files.root, entry.filePath)
    let script: { readonly id: string; readonly kind: string } | undefined
    try {
      const compiled = await module.compile(entry.source, {
        base: path.dirname(file),
        from: file,
        loadStylesheet,
        loadModule: async (id, _base, kind) => {
          script ??= { id, kind }
          throw new TailwindGap(id)
        },
      })
      if (compiled.root === "none" || compiled.sources.some(({ negated }) => negated))
        return fail(entry, "Tailwind reads classes from a restricted source list here, so the set of generated utilities is unknown.")
      const source = compiled.build([...candidates])
      const site = siteReader(compiled, files, folder, { file: entry.filePath, line: tailwindDirective(entry.source)?.line ?? 1 })
      return { ...entry, source, origin: { site, entry: entry.filePath } }
    } catch (error) {
      if (script === undefined)
        return fail(entry, `Tailwind CSS ${version} cannot compile this stylesheet: ${(error instanceof Error ? error.message : String(error)).split("\n")[0]}.`)
      const { id, kind } = script
      const directive = firstRule(sourceStructure(entry.source).rules, (rule) => rule.kind === "at-rule" && rule.name === kind)
      return fail(entry, `The Tailwind ${kind === "config" ? "configuration" : "plugin"} '${id}' is JavaScript, which Screenproof does not run.`, directive?.line)
    }
  }
  return { sheets: await Promise.all(entries.map(compile)), version }
}

const isPackageJson = (path: string): boolean => path === "package.json" || path.endsWith("/package.json")

const declaresTailwind = (text: string | undefined): boolean => {
  if (text === undefined) return false
  try {
    const parsed = JSON.parse(text) as { readonly dependencies?: Record<string, unknown>; readonly devDependencies?: Record<string, unknown> }
    return typeof parsed.dependencies?.["tailwindcss"] === "string" || typeof parsed.devDependencies?.["tailwindcss"] === "string"
  } catch {
    return false
  }
}

/** Detect whether a project snapshot's package.json declares tailwindcss (browser-safe, uses readFile only). */
export const hasTailwindPackage = (readFile: (path: string) => string | undefined, paths: readonly string[]): boolean => {
  for (const path of paths) {
    if (isPackageJson(path) && declaresTailwind(readFile(path))) return true
  }
  return declaresTailwind(readFile("package.json"))
}

const installedFallback = (): Installed | undefined => {
  const path = nodeBuiltin("node:path")
  const mod = nodeBuiltin("node:module")
  if (path === undefined || mod === undefined) return undefined
  try {
    const load = mod.createRequire(import.meta.url)
    const manifest = load.resolve("tailwindcss/package.json")
    const { version } = load(manifest) as { readonly version: string }
    if (Number.parseInt(version, 10) < 4) return undefined
    const loaded = load("tailwindcss") as Partial<Tailwind>
    return typeof loaded.compile === "function" ? { version, folder: path.dirname(manifest), module: loaded as Tailwind } : undefined
  } catch {
    return undefined
  }
}

export interface TailwindCandidateExpansion {
  readonly css: string
  readonly version: string
  /** True only when the project's own Tailwind v4 compiler compiled cleanly without JS config, plugins, or missing imports. */
  readonly complete: boolean
}

export interface TailwindCandidateOptions {
  readonly root?: string
  readonly isIncomplete?: boolean
}

/**
 * Expand candidate class names through the real Tailwind CSS v4 compiler without running JS configs or plugins.
 * Prefers the project's installed Tailwind v4; falls back to Screenproof's resolvable Tailwind v4 when absent or v3.
 */
export const compileTailwindCandidates = async (candidates: ReadonlySet<string>, options: TailwindCandidateOptions = {}): Promise<TailwindCandidateExpansion | undefined> => {
  if (candidates.size === 0) return undefined
  const fs = nodeBuiltin("node:fs")
  const path = nodeBuiltin("node:path")
  if (fs === undefined || path === undefined) return undefined
  const projectFound = options.root === undefined ? undefined : installed(options.root)
  const usingProject = projectFound?.module !== undefined
  const chosen = usingProject ? projectFound : installedFallback()
  if (chosen?.module === undefined) return undefined
  const { version, folder, module } = chosen
  const fromPackage = (id: string): string | undefined => {
    const name = id === "tailwindcss" ? "index.css" : id.slice("tailwindcss/".length)
    return [name, `${name}.css`].map((file) => path.join(folder, file)).find((file) => path.dirname(file) === folder && file.endsWith(".css") && fs.existsSync(file))
  }
  try {
    const compiled = await module.compile('@import "tailwindcss";', {
      base: folder,
      loadStylesheet: async (id) => {
        const file = isPackage(id) ? fromPackage(id) : undefined
        if (file === undefined) throw new TailwindGap(`'${id}' is unavailable`)
        return { path: file, base: path.dirname(file), content: fs.readFileSync(file, "utf8") }
      },
      loadModule: async (id) => {
        throw new TailwindGap(id)
      },
    })
    return { css: compiled.build([...candidates]), version, complete: usingProject && options.isIncomplete !== true }
  } catch {
    return undefined
  }
}

// The Sass load algorithm over contained project files: partials, index files, import-only files and packages.
import type { Importer } from "sass-embedded"
import { nodeBuiltin } from "../host"
import type { ProjectFiles } from "./files"

export interface ProjectImporter {
  readonly importer: Importer<"sync">
  /** Project paths of the files that the compiler loaded. */
  readonly loaded: ReadonlySet<string>
  /** References that no load path has. */
  readonly missed: ReadonlySet<string>
}

const extensions = [".sass", ".scss", ".css"]

export const sassSyntax = (path: string): "indented" | "scss" | "css" => {
  const name = path.toLowerCase()
  return name.endsWith(".sass") ? "indented" : name.endsWith(".css") ? "css" : "scss"
}

export const projectImporter = (files: ProjectFiles, loadPaths: readonly string[]): ProjectImporter => {
  const path = nodeBuiltin("node:path")!
  const url = nodeBuiltin("node:url")!
  const loaded = new Set<string>()
  const missed = new Set<string>()

  const only = (candidates: readonly string[]): string | undefined => {
    const found = candidates.filter(files.exists)
    if (found.length > 1) throw new Error(`The load is ambiguous between ${found.map((file) => `'${files.relative(file)}'`).join(" and ")}`)
    return found[0]
  }
  const withPartial = (file: string): readonly string[] => [path.join(path.dirname(file), `_${path.basename(file)}`), file]
  const withExtension = (base: string): string | undefined => only([...withPartial(`${base}.sass`), ...withPartial(`${base}.scss`)]) ?? only(withPartial(`${base}.css`))
  const stylesheet = (base: string, fromImport: boolean): string | undefined => {
    const extension = path.extname(base)
    if (extensions.includes(extension)) {
      const stem = base.slice(0, -extension.length)
      return (fromImport ? only(withPartial(`${stem}.import${extension}`)) : undefined) ?? only(withPartial(base))
    }
    const folder = path.join(base, "index")
    return (
      (fromImport ? withExtension(`${base}.import`) : undefined) ?? withExtension(base) ?? (fromImport ? withExtension(`${folder}.import`) : undefined) ?? withExtension(folder)
    )
  }
  const fromPackage = (folder: string, reference: string, fromImport: boolean): string | undefined => {
    const target = path.join(folder, reference)
    const direct = stylesheet(target, fromImport)
    if (direct !== undefined) return direct
    const entry = files.manifest(target)?.["sass"]
    return typeof entry === "string" ? stylesheet(path.join(target, entry), fromImport) : undefined
  }

  const importer: Importer<"sync"> = {
    canonicalize: (reference, { fromImport, containingUrl }) => {
      let found: string | undefined
      if (reference.startsWith("file:")) found = stylesheet(url.fileURLToPath(reference), fromImport)
      else if (reference.startsWith("pkg:") || reference.startsWith("~"))
        throw new Error(`'${reference}' needs an importer from the JavaScript build configuration, which Screenproof does not run`)
      else if (!globalThis.URL.canParse(reference)) {
        const decoded = decodeURIComponent(reference)
        const from = containingUrl?.protocol === "file:" ? path.dirname(url.fileURLToPath(containingUrl)) : files.root
        for (const folder of loadPaths) found ??= stylesheet(path.resolve(files.root, folder, decoded), fromImport)
        for (const folder of files.packageFolders(from)) found ??= fromPackage(folder, decoded, fromImport)
        if (found === undefined) missed.add(reference)
      }
      return found === undefined ? null : url.pathToFileURL(found)
    },
    load: (canonical) => {
      const file = url.fileURLToPath(canonical)
      const contents = files.read(file)
      if (contents === undefined) return null
      loaded.add(files.relative(file))
      return { contents, syntax: sassSyntax(file), sourceMapUrl: canonical }
    },
  }
  return { importer, loaded, missed }
}

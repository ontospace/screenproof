// File access for stylesheet compilers. Each read stays inside the project root and its node_modules folder.
import { nodeBuiltin } from "../host"

export interface StyleProject {
  readonly rootDir: string
  /** Project paths of the snapshot. Their text comes from `readFile`, which can differ from the disk. */
  readonly files: ReadonlySet<string>
  readonly readFile: (path: string) => string | undefined
}

/** A stylesheet names a file that Screenproof does not read. */
export class OutsideProjectError extends Error {
  constructor(reference: string) {
    super(`'${reference}' is outside the project root and its node_modules folder, so it was not read`)
    this.name = "OutsideProjectError"
  }
}

export interface ProjectFiles {
  readonly root: string
  /** Project path of an absolute path, with forward slashes. */
  readonly relative: (absolute: string) => string
  readonly exists: (absolute: string) => boolean
  /** Throws OutsideProjectError when the path, or the target of a symbolic link on it, leaves the project. */
  readonly read: (absolute: string) => string | undefined
  /** node_modules folders from `directory` up to the project root. */
  readonly packageFolders: (directory: string) => readonly string[]
  /** String fields of the package manifest in `directory`. */
  readonly manifest: (directory: string) => Readonly<Record<string, unknown>> | undefined
}

export const projectFiles = (project: StyleProject): ProjectFiles | undefined => {
  const fs = nodeBuiltin("node:fs")
  const path = nodeBuiltin("node:path")
  if (fs === undefined || path === undefined) return undefined
  const root = path.resolve(project.rootDir)
  const snapshot = new Map([...project.files].map((file) => [path.resolve(root, file), file]))
  const real = (absolute: string): string | undefined => {
    try {
      return fs.realpathSync(absolute)
    } catch {
      return undefined
    }
  }
  const inside = (folder: string | undefined, target: string): boolean => {
    if (folder === undefined) return false
    const step = path.relative(folder, target)
    return step === "" || (step !== ".." && !step.startsWith(`..${path.sep}`) && !path.isAbsolute(step))
  }
  const allowed = [real(root) ?? root, real(path.join(root, "node_modules"))]
  const relative = (absolute: string): string => path.relative(root, absolute).split(path.sep).join("/")
  const check = (absolute: string): void => {
    const target = real(absolute)
    if (!inside(root, absolute) || (target !== undefined && !allowed.some((folder) => inside(folder, target)))) throw new OutsideProjectError(relative(absolute))
  }
  const exists = (absolute: string): boolean => {
    if (!inside(root, absolute)) throw new OutsideProjectError(relative(absolute))
    return snapshot.has(absolute) || fs.statSync(absolute, { throwIfNoEntry: false })?.isFile() === true
  }
  const read = (absolute: string): string | undefined => {
    check(absolute)
    const known = snapshot.get(absolute)
    if (known !== undefined) return project.readFile(known)
    return exists(absolute) ? fs.readFileSync(absolute, "utf8") : undefined
  }
  const packageFolders = (directory: string): readonly string[] => {
    const folders: string[] = []
    for (let at = directory; inside(root, at); at = path.dirname(at)) {
      if (path.basename(at) !== "node_modules") folders.push(path.join(at, "node_modules"))
      if (at === root) break
    }
    return folders
  }
  const manifest = (directory: string): Readonly<Record<string, unknown>> | undefined => {
    const file = path.join(directory, "package.json")
    const text = exists(file) ? read(file) : undefined
    try {
      return text === undefined ? undefined : (JSON.parse(text) as Readonly<Record<string, unknown>>)
    } catch {
      return undefined
    }
  }
  return { root, relative, exists, read, packageFolders, manifest }
}

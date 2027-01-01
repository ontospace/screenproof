import { lstatSync, readdirSync, realpathSync } from "node:fs"
import { dirname, isAbsolute, relative, resolve, sep } from "node:path"
import type { TsModule } from "../ast-utils"

type Read = (path: string) => string | undefined
const child = (parent: string, path: string) => {
  const rel = relative(parent, path)
  return rel !== ".." && !rel.startsWith(".." + sep) && !isAbsolute(rel) && !rel.split(sep).includes("node_modules")
}

const manifest = (dir: string, read: Read) => {
  const code = read(resolve(dir, "package.json"))
  if (!code) return
  try {
    const item: unknown = JSON.parse(code)
    return item && typeof item === "object" ? (item as Record<string, unknown>) : undefined
  } catch {
    return
  }
}

// A workspace import must refer to a declared package of the enclosing
// project. Never substitute a homonymous local module for an installed copy.
export const workspaceResolver = (ts: TsModule, read: Read, virtual?: ReadonlyMap<string, string>, disk = true) => {
  const projects = new Map<string, Map<string, string | null> | undefined>()
  const members = (root: string) => {
    if (projects.has(root)) return projects.get(root)
    const config = manifest(root, read)?.workspaces
    const paths = config && typeof config === "object" && "packages" in config ? config.packages : config
    if (!Array.isArray(paths)) {
      projects.set(root, undefined)
      return
    }
    const found = new Map<string, string | null>()
    const add = (dir: string) => {
      if (!child(root, dir) || dir === root) return
      const name = manifest(dir, read)?.name
      if (typeof name !== "string") return
      if (disk) {
        try {
          if (!child(realpathSync(root), realpathSync(dir))) return
        } catch {
          return
        }
      }
      found.set(name, found.has(name) && found.get(name) !== dir ? null : dir)
    }
    for (const path of paths) {
      if (typeof path !== "string" || path.startsWith("!")) continue
      const base = resolve(root, path.endsWith("/*") ? path.slice(0, -2) : path)
      if (!child(root, base)) continue
      if (!path.endsWith("/*")) {
        add(base)
        continue
      }
      if (virtual)
        for (const file of virtual.keys()) {
          const abs = resolve(file)
          if (dirname(dirname(abs)) === base && abs === resolve(dirname(abs), "package.json")) add(dirname(abs))
        }
      if (disk) {
        try {
          for (const name of readdirSync(base)) add(resolve(base, name))
        } catch {
          continue
        }
      }
    }
    projects.set(root, found)
    return found
  }
  return (from: string, spec: string) => {
    if (!/^(?:@[\w.-]+\/)?[\w-][\w.-]*(?:\/[^\\]+)?$/.test(spec) || spec.split("/").some((step) => step === ".." || step === ".")) return
    const name = spec
      .split("/")
      .slice(0, spec.startsWith("@") ? 2 : 1)
      .join("/")
    let root = dirname(from)
    while (!members(root)) {
      if (dirname(root) === root) return
      root = dirname(root)
    }
    const pkg = members(root)?.get(name)
    if (!pkg) return
    for (let dir = dirname(from); ; dir = dirname(dir)) {
      const local = resolve(dir, "node_modules", name)
      if (virtual?.has(resolve(local, "package.json")) || virtual?.has(relative(".", resolve(local, "package.json")))) return
      if (disk) {
        try {
          if (lstatSync(local, { throwIfNoEntry: false })) {
            if (realpathSync(local) !== realpathSync(pkg)) return
            break
          }
        } catch {
          return
        }
      }
      if (dir === root) break
    }
    // Let TypeScript implement package exports, subpath patterns, import
    // conditions and extension substitution, scoped to this single package.
    const location = resolve(root, "node_modules", name)
    const map = (path: string) => (child(location, resolve(path)) ? resolve(pkg, relative(location, resolve(path))) : undefined)
    const content = (path: string) => {
      const file = map(path)
      if (!file) return
      if (disk) {
        try {
          if (!child(realpathSync(pkg), realpathSync(file))) return
        } catch {
          return
        }
      }
      return read(file)
    }
    const resolved = ts.resolveModuleName(
      spec,
      from,
      { moduleResolution: ts.ModuleResolutionKind.Bundler, noDtsResolution: true, resolvePackageJsonExports: true },
      { readFile: content, fileExists: (path) => content(path) !== undefined }
    ).resolvedModule
    if (!resolved || !/\.[cm]?tsx?$/.test(resolved.resolvedFileName) || /\.d\.[cm]?ts$/.test(resolved.resolvedFileName)) return
    return map(resolved.resolvedFileName)
  }
}

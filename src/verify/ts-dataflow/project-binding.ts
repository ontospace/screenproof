// Pure snapshot-backed module resolver unifying relative imports, tsconfig paths/baseUrl,
// package.json #imports, and declared workspace packages. Never touches disk or node_modules.
import { dirname, join, relative as posixRelative } from "node:path/posix"
import { resolve } from "node:path"
import picomatch from "picomatch"
import type { TrustBoundaryItem } from "../../receipt"
import type { SharedAstCache, TsModule, TsSourceFile } from "../ast-utils"
import { isScriptFile } from "../script-files"
import { workspaceResolver } from "../ts-dafny/workspace-import"
import type { DataflowFile } from "./program"
import { projectPaths } from "./project-paths"
import { viteEntries } from "./vite-entries"
import {
  acceptsVersion,
  consumerRequest,
  metadataPaths,
  packageAt,
  runtimeEntry,
  runtimeImport,
  substituteJsToTsCandidates,
  workspacePatterns,
  type Manifest,
} from "./workspace-config"

const base = resolve("/__screenproof_virtual_snapshot__")
const rel = (name: string) => posixRelative(base.replaceAll("\\", "/"), name.replaceAll("\\", "/"))
const pathOf = (name: string) => name.replaceAll("\\", "/").replace(/^\.?(?:\/)/u, "")
const isSafePath = (p: string) => p.length > 0 && p.split("/").every((part) => part && part !== ".." && part !== ".") && !p.includes(":")
const isWithin = (dir: string, target: string) => (dir === "." ? isSafePath(target) : target.startsWith(dir + "/"))

const nearestDir = (start: string, accept: (dir: string) => boolean): string | undefined => {
  let dir = dirname(start)
  for (;;) {
    if (accept(dir)) return dir
    if (dir === dirname(dir)) return undefined
    dir = dirname(dir)
  }
}

export interface ProjectLinkOptions {
  readonly cache?: SharedAstCache
  readonly signal?: AbortSignal
  /** Surface prefix used for emitted TrustBoundaryItem premises (default: `"module-resolver"`). */
  readonly surfacePrefix?: string
  /** Optional caller-supplied manifests (e.g. declared sibling workspace `package.json` files). */
  readonly extraPackageManifests?: ReadonlyMap<string, string>
  /** Optional caller-supplied reader for a declared sibling workspace source file outside `files`. */
  readonly readExternalWorkspaceSource?: (path: string) => string | undefined
  /** Optional caller-supplied metadata paths read from ancestors outside `files` (recorded in premises). */
  readonly ancestorMetadataPaths?: readonly string[]
}

interface Link {
  readonly kind: "workspace" | "imports"
  readonly target: string
  readonly reason: string
}

export interface LinkedProject<T extends DataflowFile = DataflowFile> {
  readonly files: readonly T[]
  readonly externalSources: ReadonlyMap<string, string>
  readonly premises: (graph: readonly TsSourceFile[], path: string) => TrustBoundaryItem[]
  readonly linkedBoundaries: (activeFiles?: ReadonlySet<string>) => TrustBoundaryItem[]
}

const collectMetadata = (filePaths: readonly string[], read: (p: string) => string | undefined, extraManifests?: ReadonlyMap<string, string>) => {
  const metadata = new Map<string, string>()
  const packages = new Map<string, Manifest | undefined>()
  const addManifest = (key: string, value: string) => {
    if (!isSafePath(key) || key.split("/").some((s) => s.toLowerCase() === "node_modules")) return
    metadata.set(key, value)
    if (key.endsWith("package.json")) packages.set(dirname(key), packageAt(value))
  }
  for (const key of metadataPaths(filePaths)) {
    const value = read(key)
    if (value !== undefined) addManifest(key, value)
  }
  if (extraManifests) {
    for (const [rawKey, value] of extraManifests) {
      const key = pathOf(rawKey)
      if (!metadata.has(key) && key.endsWith("package.json")) addManifest(key, value)
    }
  }
  const roots = new Map<string, { readonly members: ReadonlySet<string>; readonly names: ReadonlyMap<string, string | null>; readonly pnpm: boolean }>()
  for (const dir of new Set([...metadata.keys()].map(dirname))) {
    const pkg = packages.get(dir)
    const yaml = metadata.get(join(dir, "pnpm-workspace.yaml"))
    const patterns = workspacePatterns(pkg, yaml)
    if (!patterns) continue
    const positive = patterns.filter((x) => !x.startsWith("!")).map((x) => picomatch(x))
    const negative = patterns.filter((x) => x.startsWith("!")).map((x) => picomatch(x.slice(1)))
    const members = new Set<string>()
    const names = new Map<string, string | null>()
    const paths: string[] = []
    for (const [candidate, entry] of packages) {
      const path = posixRelative(dir, candidate)
      if (
        !path ||
        path.startsWith("../") ||
        path === ".." ||
        candidate.split("/").some((s) => s.toLowerCase() === "node_modules") ||
        !positive.some((test) => test(path)) ||
        negative.some((test) => test(path))
      )
        continue
      if (!entry) continue
      // A private application can consume a workspace dependency without
      // publishing a package name of its own. It cannot supply an import.
      members.add(candidate)
      if (typeof entry.name !== "string") continue
      names.set(entry.name, names.has(entry.name) ? null : candidate)
      paths.push(path)
    }
    metadata.set(join(dir, "package.json"), JSON.stringify({ ...pkg, workspaces: paths }))
    roots.set(dir, { members, names, pnpm: yaml !== undefined })
  }
  return { metadata, packages, roots }
}

const makeBoundary = (prefix: string, kind: "workspace" | "paths" | "imports", surfaceKey: string | undefined, reason: string): TrustBoundaryItem => ({
  surface: `${prefix}:${kind}${surfaceKey ? `${surfaceKey.startsWith("@") ? "" : ":"}${surfaceKey}` : ""}`,
  reason,
  mitigation: "Verify the runtime links, subpath maps, and build entries against this snapshot.",
})

/** Resolve relative, tsconfig paths/baseUrl, package.json #imports, and declared workspace links purely over the supplied snapshot. */
export const resolveProjectModules = async <T extends DataflowFile & { readonly sourceFile?: TsSourceFile }>(
  ts: TsModule,
  files: readonly T[],
  read: (path: string) => string | undefined,
  opts: ProjectLinkOptions = {}
): Promise<LinkedProject<T & Pick<DataflowFile, "imports">>> => {
  const prefix = opts.surfacePrefix ?? "module-resolver"
  const sources = new Map(files.map((f) => [pathOf(f.path), f.code]))
  const externalSources = new Map<string, string>()
  const snapCache = new Map<string, string | undefined>()
  const snapshot = (key: string) => {
    if (!isSafePath(key)) return undefined
    if (snapCache.has(key)) return snapCache.get(key)
    const val = read(key)
    snapCache.set(key, val)
    return val
  }
  const { metadata, packages, roots } = collectMetadata(
    files.map((f) => f.path),
    snapshot,
    opts.extraPackageManifests
  )
  const hasAnyImports = [...packages.values()].some((pkg) => pkg !== undefined && "imports" in pkg)
  const links = new Map<string, Map<string, Link>>()
  const emitted = new Map<string, { readonly config: string; readonly source: string }>()
  const checked = new Set<string>()
  const memory = new Map([...metadata].map(([k, v]) => [resolve(base, k), v]))
  const readSourceOrExternal = (path: string): string | undefined => sources.get(path) ?? externalSources.get(path)
  const loadExternalIfAllowed = (path: string, memberDir: string): string | undefined => {
    if (sources.has(path)) return sources.get(path)
    if (externalSources.has(path)) return externalSources.get(path)
    if (!opts.readExternalWorkspaceSource || !isWithin(memberDir, path)) return undefined
    if (!isSafePath(path) || path.split("/").some((s) => s.toLowerCase() === "node_modules")) return undefined
    const body = opts.readExternalWorkspaceSource(path)
    if (body !== undefined) externalSources.set(path, body)
    return body
  }
  const contents = (name: string) => {
    const path = rel(name)
    if (!isSafePath(path)) return undefined
    const mapping = emitted.get(path)
    return memory.get(name) ?? readSourceOrExternal(path) ?? (mapping ? readSourceOrExternal(mapping.source) : undefined)
  }
  const hasDirContent = (dir: string): boolean => {
    const pfx = dir === "." ? "" : dir + "/"
    for (const k of sources.keys()) if (!pfx || k.startsWith(pfx)) return true
    for (const k of externalSources.keys()) if (!pfx || k.startsWith(pfx)) return true
    for (const k of emitted.keys()) if (!pfx || k.startsWith(pfx)) return true
    return false
  }
  const hasDirectCandidate = (dir: string, suffix: string): boolean => {
    if (!suffix) return hasDirContent(dir)
    const sub = suffix.replace(/^\/+/, "")
    if (snapshot(join(dir, sub, "package.json")) !== undefined) return hasDirContent(dir)
    const stem = join(dir, sub).replace(/\.(?:[cm]?js|[cm]?ts|jsx|tsx)$/i, "")
    const matches = (k: string) => k === stem || k.startsWith(stem + ".") || k.startsWith(stem + "/")
    for (const k of sources.keys()) if (matches(k)) return true
    for (const k of externalSources.keys()) if (matches(k)) return true
    for (const k of emitted.keys()) if (matches(k)) return true
    return false
  }
  const locate = workspaceResolver(contents, memory, false)
  const saved = new Map<string, Promise<string | undefined>>()
  const recordLink = (from: string, spec: string, result: Link): string => {
    const edges = links.get(from) ?? new Map<string, Link>()
    edges.set(spec, result)
    links.set(from, edges)
    return result.target
  }

  const lookupSubpath = (from: string, spec: string): Link | undefined => {
    if (!isSafePath(from) || /\\/u.test(spec)) return undefined
    const owner = nearestDir(from, (dir) => packages.has(dir))
    const pkg = owner !== undefined ? packages.get(owner) : undefined
    if (owner === undefined || !pkg) return undefined
    const entry = runtimeImport(pkg, spec)
    if (typeof entry !== "string") return undefined
    const exact = owner === "." ? entry : join(owner, entry)
    if (!isWithin(owner, exact)) return undefined
    if (sources.has(exact)) {
      return {
        kind: "imports",
        target: exact,
        reason: `Assumes the runtime resolves package import ${JSON.stringify(spec)} from ${from} to ${exact} using import/default conditions.`,
      }
    }
    // Only substitute a JS extension to TS when the exact declared JS file is absent.
    for (const candidate of substituteJsToTsCandidates(exact)) {
      if (isWithin(owner, candidate) && sources.has(candidate)) {
        return {
          kind: "imports",
          target: candidate,
          reason:
            `Assumes the runtime resolves package import ${JSON.stringify(spec)} from ${from} to ${exact}, ` +
            `and substitutes the TypeScript source ${candidate} because ${exact} is absent from this snapshot.`,
        }
      }
    }
    return undefined
  }

  const lookupWorkspace = async (from: string, spec: string): Promise<Link | undefined> => {
    const owner = nearestDir(from, (dir) => packages.has(dir))
    const consumer = owner !== undefined ? packages.get(owner) : undefined
    if (owner === undefined || !consumer) return undefined
    const root = nearestDir(from, (dir) => roots.has(dir))
    const project = root !== undefined ? roots.get(root) : undefined
    if (root === undefined || !project || (owner !== root && !project.members.has(owner))) return undefined
    const name = spec
      .split("/")
      .slice(0, spec.startsWith("@") ? 2 : 1)
      .join("/")
    const dependency = consumerRequest(consumer, name, project.pnpm)
    if (!dependency || !/^(?:@[\w.-]+\/)?[\w-][\w.-]*$/u.test(dependency.name)) return undefined
    const dir = project.names.get(dependency.name)
    const pkg = dir !== undefined && dir !== null ? packages.get(dir) : undefined
    if (!dir || !pkg || !acceptsVersion(pkg.version, dependency.range)) return undefined
    const suffix = spec.slice(name.length)
    const entry = runtimeEntry(pkg, suffix)
    if (entry === null || (entry !== undefined && !isScriptFile(entry))) return undefined
    const replacement = dependency.name + suffix
    if (!checked.has(dir)) {
      const build = await viteEntries(ts, dir, sources, opts.cache)
      if (build) for (const [output, source] of build.outputs) if (!sources.has(output) && sources.has(source)) emitted.set(output, { config: build.path, source })
      checked.add(dir)
    }
    for (let ancestor = dirname(from); ; ancestor = dirname(ancestor)) {
      const overrideA = join(ancestor, "node_modules", name, "package.json")
      const overrideB = join(ancestor, "node_modules", dependency.name, "package.json")
      if (memory.has(resolve(base, overrideA)) || memory.has(resolve(base, overrideB)) || snapshot(overrideA) !== undefined || snapshot(overrideB) !== undefined) return undefined
      if (ancestor === root) break
    }
    const key = JSON.stringify([root, replacement])
    let output: string
    if (entry !== undefined) output = join(dir, entry)
    else {
      // `locate` only reads from `sources`, `externalSources`, and `emitted` via `contents`.
      // Skip spawning a TypeScript module host when no candidate file can exist in the target package.
      const reachable = pkg.exports !== undefined ? hasDirContent(dir) : hasDirectCandidate(dir, suffix)
      if (!reachable) return undefined
      let pending = saved.get(key)
      if (!pending) saved.set(key, (pending = locate(resolve(base, from), replacement)))
      const path = await pending
      if (!path) return undefined
      output = rel(path)
    }
    const mapping = emitted.get(output)
    const target = mapping?.source ?? output
    if (!isWithin(dir, target)) return undefined
    const fromExternal = !sources.has(target) && loadExternalIfAllowed(target, dir) !== undefined
    if (!sources.has(target) && !fromExternal) return undefined
    return {
      kind: "workspace",
      target,
      reason:
        `Assumes the ESM bundler links ${JSON.stringify(spec)} from ${from} to the workspace export ${output} with import/default conditions and no installed override.` +
        (mapping ? ` The build declared by ${mapping.config} must preserve the behavior of ${target}.` : "") +
        (fromExternal ? ` Source ${target} was loaded from a sibling workspace package outside the scanned subdirectory.` : ""),
    }
  }

  const workspace = async (from: string, spec: string): Promise<string | undefined> => {
    if (!isSafePath(from) || /\\/u.test(spec)) return undefined
    const result = await lookupWorkspace(from, spec)
    return result ? recordLink(from, spec, result) : undefined
  }
  const subpath = async (from: string, spec: string): Promise<string | undefined> => {
    const result = lookupSubpath(from, spec)
    return result ? recordLink(from, spec, result) : undefined
  }

  const linked = await projectPaths(ts, files, snapshot, opts.cache, roots.size ? workspace : undefined, opts.signal, hasAnyImports ? subpath : undefined)

  // TypeScript paths guide the checker; the runtime loader must implement the same mapping.
  const aliases = new Set<string>()
  for (const [index, file] of linked.entries()) {
    if (files[index]?.imports) continue
    const from = pathOf(file.path)
    for (const [spec] of file.imports ?? []) {
      if (!spec.startsWith(".") && !spec.startsWith("#") && !links.get(from)?.has(spec)) aliases.add(from)
    }
  }

  const buildBoundaries = (active: ReadonlySet<string>, path?: string): TrustBoundaryItem[] => {
    const items: TrustBoundaryItem[] = []
    const seen = new Set<string>()
    const add = (kind: "workspace" | "paths" | "imports", reason: string, target?: string) => {
      if (seen.has(kind + "\0" + reason)) return
      seen.add(kind + "\0" + reason)
      const surfaceKey = path !== undefined ? `@${path}` : target
      items.push(makeBoundary(prefix, kind, surfaceKey, reason))
    }
    for (const edge of active) {
      for (const item of links.get(edge)?.values() ?? []) {
        if (active.has(item.target) || (path === undefined && externalSources.has(item.target))) add(item.kind, item.reason, item.target)
      }
    }
    if ([...active].some((file) => aliases.has(file))) add("paths", "Assumes the runtime loader implements the TypeScript path aliases used by this entry.")
    if (path === undefined && opts.ancestorMetadataPaths?.length && (links.size > 0 || aliases.size > 0)) {
      add("workspace", `Module resolution used ancestor repository metadata (${opts.ancestorMetadataPaths.join(", ")}).`, "ancestor-metadata")
    }
    return items
  }

  return {
    files: linked,
    externalSources,
    premises: (graph, path) => buildBoundaries(new Set(graph.map((sf) => pathOf(sf.fileName))), path),
    linkedBoundaries: (activeFiles) => buildBoundaries(activeFiles ?? new Set(linked.map((f) => pathOf(f.path)))),
  }
}

/** Drop-in shared `projectInputs` preserving the exact signature and premise format of `auto-proof/project-binding.ts`. */
export const projectInputs = async <T extends DataflowFile & { readonly sourceFile?: TsSourceFile }>(
  ts: TsModule,
  files: readonly T[],
  read: (path: string) => string | undefined,
  cache?: SharedAstCache,
  signal?: AbortSignal
): Promise<Pick<LinkedProject<T & Pick<DataflowFile, "imports">>, "files" | "premises">> => {
  const result = await resolveProjectModules(ts, files, read, {
    ...(cache !== undefined ? { cache } : {}),
    ...(signal !== undefined ? { signal } : {}),
    surfacePrefix: "auto-proof",
  })
  return { files: result.files, premises: result.premises }
}

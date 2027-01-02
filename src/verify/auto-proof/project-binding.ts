// Link only declared workspace members and executable files in the supplied
// snapshot. The package resolver receives virtual metadata and never reads
// the caller's node_modules, symlinks or ambient process working directory.
import { relative, resolve } from "node:path"
import { dirname, join } from "node:path/posix"
import picomatch from "picomatch"
import type { TrustBoundaryItem } from "../../receipt"
import type { TsModule, SharedAstCache, TsSourceFile } from "../ast-utils"
import { isScriptFile } from "../script-files"
import { workspaceResolver } from "../ts-dafny/workspace-import"
import { projectPaths } from "../ts-dataflow/project-paths"
import { acceptsVersion, consumerRequest, runtimeEntry, metadataPaths, packageAt, workspacePatterns, type Manifest } from "../ts-dataflow/workspace-config"
import { viteEntries } from "../ts-dataflow/vite-entries"
import type { AutoProofFile } from "./types"

const base = resolve("/__screenproof_virtual_snapshot__")
const rel = (name: string) => relative(base, name).replaceAll("\\", "/")
const pathOf = (name: string) => name.replaceAll("\\", "/").replace(/^\.?(?:\/)/u, "")
const parent = (start: string, accept: (dir: string) => boolean) => {
  let dir = dirname(start)
  for (;;) {
    if (accept(dir)) return dir
    if (dir === dirname(dir)) return
    dir = dirname(dir)
  }
}
const dependencies = (files: readonly AutoProofFile[], read: (p: string) => string | undefined) => {
  const metadata = new Map<string, string>()
  const packages = new Map<string, Manifest | undefined>()
  for (const key of metadataPaths(files.map((f) => f.path))) {
    const value = read(key)
    if (value === undefined) continue
    metadata.set(key, value)
    if (key.endsWith("package.json")) packages.set(dirname(key), packageAt(value))
  }
  const roots = new Map<string, { members: ReadonlySet<string>; names: ReadonlyMap<string, string | null>; pnpm: boolean }>()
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
      const path = relative(dir, candidate).replaceAll("\\", "/")
      if (
        !path ||
        path.startsWith("../") ||
        path === ".." ||
        candidate.split("/").includes("node_modules") ||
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

interface Link {
  readonly target: string
  readonly reason: string
}
export const projectInputs = async (ts: TsModule, files: readonly AutoProofFile[], read: (path: string) => string | undefined, cache?: SharedAstCache, signal?: AbortSignal) => {
  const sources = new Map(files.map((f) => [pathOf(f.path), f.code]))
  const safe = (p: string) => p.split("/").every((part) => part && part !== ".." && part !== ".") && !p.includes(":")
  const snapshot = (key: string) => (safe(key) ? read(key) : undefined)
  const { metadata, packages, roots } = dependencies(files, snapshot)
  const links = new Map<string, Map<string, Link>>()
  const emitted = new Map<string, { config: string; source: string }>()
  const checked = new Set<string>()
  const memory = new Map([...metadata].map(([k, v]) => [resolve(base, k), v]))
  const contents = (name: string) => {
    const path = rel(name)
    if (!safe(path)) return
    const mapping = emitted.get(path)
    return memory.get(name) ?? sources.get(path) ?? (mapping && sources.get(mapping.source))
  }
  const locate = workspaceResolver(contents, memory, false)
  // The virtual package resolver only sees members of one workspace
  // and no local overrides. Resolve each export once for that package.
  const saved = new Map<string, Promise<string | undefined>>()
  const lookup = async (from: string, spec: string): Promise<Link | undefined> => {
    const owner = parent(from, (dir) => packages.has(dir))
    const consumer = owner && packages.get(owner)
    if (!consumer) return
    const root = parent(from, (dir) => roots.has(dir))
    const project = root && roots.get(root)
    if (!project || (owner !== root && !project.members.has(owner))) return
    const name = spec
      .split("/")
      .slice(0, spec.startsWith("@") ? 2 : 1)
      .join("/")
    const dependency = consumerRequest(consumer, name, project.pnpm)
    if (!dependency || !/^(?:@[\w.-]+\/)?[\w-][\w.-]*$/u.test(dependency.name)) return
    const dir = project.names.get(dependency.name)
    const pkg = dir && packages.get(dir)
    if (!dir || !pkg || !acceptsVersion(pkg.version, dependency.range)) return
    const suffix = spec.slice(name.length)
    const entry = runtimeEntry(pkg, suffix)
    if (entry === null || (entry !== undefined && !isScriptFile(entry))) return
    const replacement = dependency.name + suffix
    if (!checked.has(dir)) {
      const build = await viteEntries(ts, dir, sources, cache)
      if (build) for (const [output, source] of build.outputs) if (!sources.has(output) && sources.has(source)) emitted.set(output, { config: build.path, source })
      checked.add(dir)
    }
    for (let ancestor = dirname(from); ; ancestor = dirname(ancestor)) {
      if (memory.has(resolve(base, ancestor, "node_modules", name, "package.json")) || memory.has(resolve(base, ancestor, "node_modules", dependency.name, "package.json"))) return
      if (ancestor === root) break
    }
    const key = JSON.stringify([root, replacement])
    let output: string
    if (entry !== undefined) output = join(dir, entry)
    else {
      let pending = saved.get(key)
      if (!pending) saved.set(key, (pending = locate(resolve(base, from), replacement)))
      const path = await pending
      if (!path) return
      output = rel(path)
    }
    const mapping = emitted.get(output)
    const target = mapping?.source ?? output
    if (!sources.has(target) || !target.startsWith(dir + "/")) return
    return {
      target,
      reason:
        "Assumes the ESM bundler links " +
        JSON.stringify(spec) +
        " from " +
        from +
        " to the workspace export " +
        output +
        " with import/default conditions and no installed override." +
        (mapping ? " The build declared by " + mapping.config + " must preserve the behavior of " + target + "." : ""),
    }
  }
  const workspace = async (from: string, spec: string) => {
    if (!safe(from) || /\\/u.test(spec)) return
    const result = await lookup(from, spec)
    if (!result) return
    const edges = links.get(from) ?? new Map<string, Link>()
    edges.set(spec, result)
    links.set(from, edges)
    return result.target
  }
  const linked = await projectPaths(ts, files, snapshot, cache, roots.size ? workspace : undefined, signal)
  // TypeScript paths guide the checker. The runtime loader must use
  // the same mapping. Explicit per-file resolutions belong to the caller.
  const aliases = new Set<string>()
  for (const [index, file] of linked.entries()) {
    if (files[index]?.imports) continue
    const from = pathOf(file.path)
    for (const [spec] of file.imports ?? []) {
      if (!spec.startsWith(".") && !links.get(from)?.has(spec)) aliases.add(from)
    }
  }
  return {
    files: linked,
    premises: (graph: readonly TsSourceFile[], path: string): TrustBoundaryItem[] => {
      const active = new Set(graph.map((sf) => pathOf(sf.fileName)))
      const reasons = new Set<string>()
      for (const edge of active) for (const item of links.get(edge)?.values() ?? []) if (active.has(item.target)) reasons.add(item.reason)
      const item = (kind: "workspace" | "paths", reason: string) => ({
        surface: "auto-proof:" + kind + "@" + path,
        reason,
        mitigation: "Verify the runtime links and build entries against this snapshot.",
      })
      const items = [...reasons].map((reason) => item("workspace", reason))
      if ([...active].some((file) => aliases.has(file))) items.push(item("paths", "Assumes the runtime loader implements the TypeScript path aliases used by this entry."))
      return items
    },
  }
}

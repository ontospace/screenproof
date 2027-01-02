// Snapshot-relative metadata shared by project resolution and the CLI
// receipt cache. Walking every ancestor also fingerprints *absent* nearer
// packages, workspace roots and import maps.
import { dirname, join } from "node:path/posix"
import { configCandidates } from "./project-paths"

export const metadataPaths = function* (files: readonly string[]) {
  const seen = new Set<string>()
  for (const file of files)
    for (const config of configCandidates(file)) {
      const dir = dirname(config)
      if (seen.has(dir)) break
      seen.add(dir)
      yield join(dir, "package.json")
      yield join(dir, "pnpm-workspace.yaml")
    }
}

export interface Manifest {
  readonly name?: string
  readonly exports?: unknown
  readonly imports?: unknown
  readonly main?: unknown
  readonly module?: unknown
  readonly version?: string
  readonly workspaces?: unknown
  readonly dependencies?: Readonly<Record<string, unknown>>
  readonly devDependencies?: Readonly<Record<string, unknown>>
  readonly optionalDependencies?: Readonly<Record<string, unknown>>
}

export const packageAt = (text: string): Manifest | undefined => {
  try {
    const parsed: unknown = JSON.parse(text)
    if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) return parsed
  } catch {
    return
  }
}

// Support simple block lists of workspace globs. Ambiguous YAML, duplicate
// packages keys, flow collections, aliases and interpolation stay unresolved.
const pnpmGlobs = (text: string) => {
  let found = false,
    active = false,
    indent = 0
  const names: string[] = []
  for (const raw of text.split(/\r?\n/u)) {
    const line = raw.replace(/\s+#.*$/u, "").trimEnd()
    if (!line || line.startsWith("#")) continue
    if (!/^\s/u.test(line)) {
      if (!/^[\w-]+:/u.test(line)) return
      active = line === "packages:"
      if (!active) continue
      if (found) return
      found = true
      continue
    }
    if (!active) continue
    const match = /^( +)- +(.+)$/u.exec(line)
    if (!match) return
    if (!indent) indent = match[1]!.length
    if (match[1]!.length !== indent) return
    const value = match[2]!
    const quoted = value.startsWith('"') || value.startsWith("'")
    if (quoted && value.at(-1) !== value[0]) return
    if (!quoted && /^[!*&]/u.test(value)) return
    names.push(quoted ? value.slice(1, -1) : value)
  }
  if (found) return names
}

export const workspacePatterns = (pkg: Manifest | undefined, yaml: string | undefined) => {
  let ws = pkg?.workspaces
  if (yaml !== undefined) ws = pnpmGlobs(yaml)
  else if (ws && typeof ws === "object" && "packages" in ws) ws = ws.packages
  if (!Array.isArray(ws) || ws.some((key) => typeof key !== "string" || !/^!?[\w.@*-]+(?:\/[\w.@*-]+)*$/u.test(key) || key.includes(".."))) return
  return ws as string[]
}

const stable = (version: string | undefined) => {
  if (typeof version !== "string" || !/^(?:0|[1-9]\d*)(?:\.(?:0|[1-9]\d*)){2}$/u.test(version)) return
  const parts = version.split(".").map(Number)
  if (parts.every(Number.isSafeInteger)) return parts
}
export const acceptsVersion = (version: string | undefined, constraint: string) => {
  if (constraint === "*") return version === undefined || !!stable(version)
  const range = constraint.startsWith("^") || constraint.startsWith("~")
  const required = stable(range ? constraint.slice(1) : constraint),
    current = stable(version)
  if (!required || !current) return false
  const at = required.findIndex((item, i) => item !== current[i])
  if (at < 0) return true
  if (!range || required[at]! > current[at]!) return false
  if (constraint.startsWith("~")) return at === 2
  // A caret permits changes only to the right of the first nonzero part.
  return required.slice(0, at).some((x) => x > 0)
}

export const consumerRequest = (consumer: Manifest, name: string, pnpm: boolean) => {
  const range = consumer.optionalDependencies?.[name] ?? consumer.dependencies?.[name] ?? consumer.devDependencies?.[name]
  if (typeof range !== "string") return
  if (!range.startsWith("workspace:")) return pnpm ? undefined : { name, range }
  const target = range.slice(10)
  const split = target.lastIndexOf("@")
  const requested = split > 0 ? target.slice(split + 1) : target
  return { name: split > 0 ? target.slice(0, split) : name, range: requested === "^" || requested === "~" ? "*" : requested }
}

// The runtime picks the first matching condition before looking for the
// file. A type-first resolver can instead take a later .ts default when
// the selected import is .js. Resolve the subpath before doing any
// extension probing. A sibling .ts and a .js export can have different bodies.
const runtimeTarget = (value: unknown): string | null | undefined => {
  if (typeof value === "string" || value === null) return value
  if (!value || typeof value !== "object" || Array.isArray(value)) return null
  const entries = Object.entries(value)
  if (entries.some(([key]) => key.startsWith(".") || /^\d+$/u.test(key))) return null
  for (const [condition, body] of entries) {
    if (condition !== "default" && condition !== "import") continue
    const chosen = runtimeTarget(body)
    if (chosen !== undefined) return chosen
  }
  return undefined
}
// Match exact keys before patterns. Of matching patterns the one with
// the longest prefix wins, then the one with the longest trailer.
// Unsupported entries and explicit nulls block resolution completely.
const matchSubpathEntry = (table: unknown, key: string, prefix: "." | "#") => {
  const entries = table && typeof table === "object" && !Array.isArray(table) ? Object.entries(table) : []
  if (prefix === "." && !entries.some(([k]) => k.startsWith("."))) return key === "." ? runtimeTarget(table) : undefined
  const invalid =
    prefix === "."
      ? entries.some(([k]) => (k !== "." && !k.startsWith("./")) || k.indexOf("*") !== k.lastIndexOf("*"))
      : entries.some(([k]) => !k.startsWith("#") || k === "#" || k.startsWith("#/") || k.indexOf("*") !== k.lastIndexOf("*"))
  if (invalid) return
  const exact = entries.find(([k]) => k === key)
  if (exact) return runtimeTarget(exact[1])
  const matches = entries.filter(([k]) => {
    const star = k.indexOf("*")
    return star >= 0 && key.length >= k.length && key.startsWith(k.slice(0, star)) && key.endsWith(k.slice(star + 1))
  })
  const best = matches.sort(([a], [b]) => b.indexOf("*") - a.indexOf("*") || b.length - a.length)[0]
  if (!best) return
  const [pattern, entry] = best
  const star = pattern.indexOf("*")
  const capture = key.slice(star, key.length - pattern.length + star + 1)
  const target = runtimeTarget(entry)
  return typeof target === "string" ? target.replaceAll("*", () => capture) : target
}

const safeSteps = (path: string) => path.split("/").every((part) => !!part && part !== "." && part !== ".." && part.toLowerCase() !== "node_modules" && !/[\\:#?%*]/u.test(part))

// undefined delegates only a legacy extension-less entry to the compiler.
// null never permits searching another target, even when this body is absent.
export const runtimeEntry = (pkg: Manifest, suffix: string) => {
  if (suffix && (!suffix.startsWith("/") || !safeSteps(suffix.slice(1)))) return null
  if ("exports" in pkg) {
    const value = matchSubpathEntry(pkg.exports, "." + suffix, ".")
    if (typeof value !== "string" || !value.startsWith("./") || !safeSteps(value.slice(2))) return null
    return value.slice(2)
  }
  if (suffix) return /\.[cm]?[jt]sx?$/iu.test(suffix) ? suffix.slice(1) : undefined
  // ESM bundlers can disagree on main vs module. Do not choose between
  // two implementations without an explicit export map.
  if ("module" in pkg && pkg.module !== pkg.main) return null
  if (!("main" in pkg)) return undefined
  if (typeof pkg.main !== "string") return null
  const path = pkg.main.replace(/^\.\//u, "")
  if (!safeSteps(path)) return null
  return /\.[cm]?[jt]sx?$/iu.test(path) ? path : undefined
}

/** Resolve a Node `package.json` `#...` subpath import using `import`/`default` conditions and exact/pattern precedence. */
export const runtimeImport = (pkg: Manifest, spec: string): string | null | undefined => {
  if (!spec.startsWith("#") || spec === "#" || spec.startsWith("#/") || !safeSteps(spec.slice(1))) return null
  if (!("imports" in pkg)) return undefined
  if (!pkg.imports || typeof pkg.imports !== "object" || Array.isArray(pkg.imports)) return null
  const value = matchSubpathEntry(pkg.imports, spec, "#")
  if (value === undefined) return undefined
  if (typeof value !== "string" || !value.startsWith("./") || !safeSteps(value.slice(2))) return null
  return value.slice(2)
}

/** Candidate TypeScript source paths for a JS subpath target when the exact JS file is absent in the snapshot. */
export const substituteJsToTsCandidates = (path: string): readonly string[] => {
  if (path.endsWith(".js")) return [path.slice(0, -3) + ".ts", path.slice(0, -3) + ".tsx"]
  if (path.endsWith(".jsx")) return [path.slice(0, -4) + ".tsx"]
  if (path.endsWith(".mjs")) return [path.slice(0, -4) + ".mts"]
  if (path.endsWith(".cjs")) return [path.slice(0, -4) + ".cts"]
  return []
}

// File-system route ownership follows the application's route tree. A folder
// called "app" or "pages" alone need not be a file-system router.
import type { RouteOwner, RouteSegment } from "../check/routing/types"
import { sourceImports } from "../frameworks/expo/source-bindings"
import type { TsModule, TsSourceFile } from "../verify/ast-utils"
import { expandExpoGroups, expoPlatformSuffix } from "./routes-expo"
import { routeFile, routeProject } from "./routes-root"
import type { RouteDraft } from "./routes"

interface Module {
  readonly page: boolean
  readonly imports: ReadonlySet<string>
}

const describe = (ts: TsModule, sf: TsSourceFile): Module => {
  const page = sf.statements.some((node) => {
    if (ts.isExportAssignment(node)) return !node.isExportEquals
    if (ts.isExportDeclaration(node))
      return (
        !node.isTypeOnly &&
        node.exportClause !== undefined &&
        ts.isNamedExports(node.exportClause) &&
        node.exportClause.elements.some((e) => !e.isTypeOnly && e.name.text === "default")
      )
    return (ts.isFunctionDeclaration(node) || ts.isClassDeclaration(node)) && node.modifiers?.some((mod) => mod.kind === ts.SyntaxKind.DefaultKeyword)
  })
  return { page, imports: sourceImports(ts, sf) }
}

const hasModule = (source: Module | undefined, name: string): boolean =>
  source !== undefined && [...source.imports].some((module) => module === name || module.startsWith(`${name}/`))

interface Candidate {
  readonly file: string
  readonly directory: string
  readonly project: string
  readonly kind: "app" | "pages"
  readonly disk: readonly string[]
  readonly name: string
  readonly source?: Module
}

const candidate = (file: string, source?: Module): Candidate | undefined => {
  const match = routeFile(file)
  if (!match) return undefined
  const directory = match.root
  if (/(?:^|\/)(?:\.worktrees|\.git|node_modules|android\/app|ios|__fixtures__|__tests__|fixtures?|examples?|templates?)\//i.test(directory + "/")) return undefined
  const disk = match.stem.split("/")
  return { file, directory, project: routeProject(directory), kind: match.kind, disk, name: disk.at(-1)!, source }
}

interface Root {
  readonly directory: string
  readonly project: string
  readonly kind: "app" | "pages"
  readonly files: Candidate[]
  readonly expo: boolean
  readonly next: boolean
}

const rootsOf = (paths: readonly string[], modules: ReadonlyMap<string, Module>): Root[] => {
  const candidates = paths.flatMap((file) => {
    const found = candidate(file, modules.get(file))
    return found ? [found] : []
  })
  const configured = new Set(
    paths.flatMap((path) => {
      const config = /^(?:(.*)\/)?next\.config\.[cm]?[jt]s$/.exec(path)
      return config ? [config[1] ?? "."] : []
    })
  )
  const expoConfigured = new Set(
    paths.flatMap((path) => {
      const config = /^(?:(.*)\/)?(?:app\.json|app\.config\.[cm]?[jt]s)$/.exec(path)
      return config ? [config[1] ?? "."] : []
    })
  )
  const expoImportedProjects = new Set<string>()
  for (const [file, mod] of modules) {
    if (!hasModule(mod, "expo-router")) continue
    const parts = file.split("/")
    for (let i = 0; i < parts.length; i++) expoImportedProjects.add(i === 0 ? "." : parts.slice(0, i).join("/"))
  }
  const roots = [...Map.groupBy(candidates, (f) => f.directory).values()].map((files): Root => {
    const { directory, project, kind } = files[0]!
    const hasLayout = files.some((f) => (f.name === "_layout" && f.disk.length === 1) || f.name.endsWith("+api") || hasModule(f.source, "expo-router"))
    const appEntry = kind === "app" && files.some((f) => f.name === "page" || f.name === "route")
    const next =
      configured.has(project) ||
      appEntry ||
      files.some(
        (f) =>
          hasModule(f.source, "next") ||
          (kind === "pages" &&
            (f.source === undefined || (f.disk.length === 1 && ["_app", "_document", "_error", "index"].includes(f.name) && f.source.page) || f.disk[0] === "api"))
      )
    const expo =
      kind === "app" &&
      (hasLayout ||
        (!next &&
          (expoConfigured.has(project) || expoImportedProjects.has(project)) &&
          files.some((f) => f.name === "index" && f.source?.page !== false && f.disk.slice(0, -1).every((segment) => segment.startsWith("(")))))
    return { directory, project, kind, files, expo, next: next && !expo }
  })
  const nextProjects = new Set(roots.filter((r) => r.next).map((r) => r.project))
  const active = roots.filter((r) => r.expo || r.next || (r.kind === "pages" && nextProjects.has(r.project)))
  // Next uses root-level app/ or pages/ in preference to the same src/ tree.
  // Expo Router prefers src/app over app. Resolve these choices per project.
  return [...Map.groupBy(active, (r) => JSON.stringify([r.project, r.kind, r.expo])).values()].map(
    (group) => group.sort((a, b) => (a.directory.length - b.directory.length) * (a.expo ? -1 : 1))[0]!
  )
}

const segment = (part: string): RouteSegment => {
  if (/^\[\[\.\.\..+\]\]$/.test(part)) return { kind: "wildcard", required: false }
  if (/^\[\.\.\..+\]$/.test(part)) return { kind: "wildcard", required: true }
  if (part.startsWith("[") && part.endsWith("]")) return { kind: "param", name: part.slice(1, -1), optional: false }
  return { kind: "static", value: part, optional: false, sensitive: true }
}

const render = (s: RouteSegment): string => {
  if (s.kind === "static") return s.value
  if (s.kind === "param") return `:${s.name}`
  return s.required ? "*+" : "*"
}

const isGroup = (part: string): boolean => part.startsWith("(") && part.endsWith(")")
const describePath = (parts: readonly string[]) => {
  const segments = parts.map(segment)
  return { segments, pattern: `/${segments.map(render).join("/")}` }
}

const nextFiles = ({ files, project, kind }: Root): RouteDraft[] => {
  const drafts: RouteDraft[] = []
  for (const { file, name, disk, source } of files) {
    let parts = disk.slice()
    let slot: string | undefined
    if (kind === "app") {
      if (name !== "page" && name !== "route") continue
      if (name === "page" && source?.page === false) continue
      parts.pop()
      if (parts.some((part) => part.startsWith("_"))) continue
      const outlets = parts.flatMap((part, index) => (part.startsWith("@") && part !== "@children" ? [parts.slice(0, index + 1)] : []))
      if (outlets.length) slot = JSON.stringify(outlets)
      parts = parts.filter((part) => !part.startsWith("@") && !isGroup(part))
    } else {
      if (disk.length === 1 && ["_app", "_document", "_error", "404", "500"].includes(name)) continue
      if (source?.page === false) continue
      if (name === "index") parts.pop()
    }
    const owner: RouteOwner = { kind: "nextjs", root: project, ...(slot ? { slot } : {}) }
    drafts.push({ ...describePath(parts), file, owner, source: kind === "app" ? "nextjs-app" : "nextjs-pages" })
  }
  return drafts
}

const expoFiles = ({ files, directory }: Root): RouteDraft[] => {
  const drafts: RouteDraft[] = []
  const owner: RouteOwner = { kind: "expo-router", root: directory }
  for (const { file, name, disk } of files) {
    if (file.endsWith(".mdx") || expoPlatformSuffix(name) !== undefined || name.startsWith("_") || ["+not-found", "+html", "+middleware", "+native-intent"].includes(name)) continue
    const api = name.endsWith("+api")
    const screen = disk.slice()
    if (api) {
      const base = name.slice(0, -4)
      if (base.length > 0) screen[screen.length - 1] = base
      else screen.pop()
    }
    for (const variant of expandExpoGroups(screen)) {
      const parts = !api && name === "index" ? variant.slice(0, -1) : variant
      const qualified = parts.map((part) => render(segment(part)))
      drafts.push({
        ...describePath(parts.filter((part) => !isGroup(part))),
        file,
        owner,
        source: "expo-router",
        expo: { root: directory, segments: variant, disk, qualified, api },
      })
    }
  }
  return drafts
}

const counts = (route: RouteDraft): number[] => {
  const parts = route.segments ?? []
  return [parts.filter((s) => s.kind === "wildcard").length, -parts.filter((s) => s.kind === "static").length, parts.filter((s) => s.kind === "param").length]
}

export const fileRoutes = (paths: readonly string[], ts?: TsModule, sources?: ReadonlyMap<string, TsSourceFile>): RouteDraft[] => {
  const normalized = [...new Set(paths.map((path) => path.replaceAll("\\", "/").replace(/^\.\//, "")))]
  const modules = new Map<string, Module>()
  if (ts && sources) for (const [file, sf] of sources) modules.set(file.replaceAll("\\", "/").replace(/^\.\//, ""), describe(ts, sf))
  const roots = rootsOf(normalized, modules)
  // Keep the public catalogue stable. Dispatch precedence is decided by the
  // matcher, including the positions of literal and parameter segments.
  return roots
    .flatMap((root) => (root.expo ? expoFiles(root) : nextFiles(root)))
    .sort((a, b) => {
      const l = counts(a),
        r = counts(b)
      return l[0]! - r[0]! || l[1]! - r[1]! || l[2]! - r[2]! || a.pattern.localeCompare(b.pattern)
    })
}

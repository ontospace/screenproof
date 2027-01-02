// Extract typed route trees from registered routers and file-system entry points.
import type { RouteEntry, RouteIssue, RouteTable } from "../check/routing/types"
import { loadTypeScript, parseSourceFile, type TsModule, type TsSourceFile } from "../verify/ast-utils"
import { enrichExpoRoutes, type ExpoRouteMetadata } from "./routes-expo"
import { fileRoutes } from "./routes-files"
import { registeredRoutes } from "./routes-registered"

/** Source metadata accompanying an extracted route entry. */
export interface ExtractedRouteMeta extends RouteEntry {
  readonly file: string
  readonly line?: number
  readonly source: "react-router" | "angular" | "nextjs-app" | "nextjs-pages" | "expo-router"
  readonly expo?: ExpoRouteMetadata
}

export type RouteDraft = Omit<ExtractedRouteMeta, "id">

export type { RouteIssue }

/** Extracted route table and the source locations that delimit each proof. */
export interface ExtractRoutesResult {
  readonly routeTable: RouteTable
  readonly entries: readonly ExtractedRouteMeta[]
  readonly issues: readonly RouteIssue[]
}

export interface ExtractAstRoutesOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: TsSourceFile
  readonly ts?: TsModule
}

export interface ExtractRoutesOptions {
  readonly filePaths?: readonly string[]
  readonly files?: readonly Omit<ExtractAstRoutesOptions, "ts">[]
  readonly ts?: TsModule
}

const identify = (entry: RouteDraft, index: number): ExtractedRouteMeta => {
  const prefix = entry.source === "react-router" ? "rr" : entry.source
  const slug =
    entry.pattern === "/"
      ? "index"
      : entry.pattern
          .slice(1)
          .replaceAll(/[^A-Za-z0-9]+/g, "_")
          .replace(/^_+|_+$/g, "")
  return { ...entry, id: `${prefix}:${slug || "root"}_${index}` }
}

const buildResult = (entries: readonly ExtractedRouteMeta[], issues: readonly RouteIssue[] = []): ExtractRoutesResult => {
  const routes: RouteEntry[] = entries.map(({ file: _file, line: _line, source: _source, expo, ...route }) => ({
    ...route,
    ...(expo ? { routeGroup: expo.segments.filter((s) => s.startsWith("(")).join("/"), qualifiedPattern: `/${expo.qualified.join("/")}` } : {}),
  }))
  return { routeTable: { routes, ...(issues.length ? { issues } : {}) }, entries, issues }
}

/** A caller-supplied catalogue of Next.js and Expo file-system routes. */
export const extractFileSystemRoutes = (filePaths: readonly string[]): ExtractRoutesResult => buildResult(fileRoutes(filePaths).map(identify))

const sourceFiles = async (ts: TsModule, files: ExtractRoutesOptions["files"]): Promise<Map<string, TsSourceFile>> => {
  const result = new Map<string, TsSourceFile>()
  for (const { filePath, sourceFile, source } of files ?? []) {
    if (sourceFile) result.set(filePath, sourceFile)
    else if (source !== undefined) result.set(filePath, await parseSourceFile(ts, filePath, source))
  }
  return result
}

/** Standalone snippets can also describe ordered, unbound JSX route tables. */
export const extractAstRoutes = async (options: ExtractAstRoutesOptions): Promise<ExtractRoutesResult> => {
  const ts = await loadTypeScript(options.ts)
  if (!ts) return buildResult([], [{ file: options.filePath, reason: "TypeScript is unavailable for route extraction." }])
  const { routes, issues } = await registeredRoutes(ts, await sourceFiles(ts, [options]), true)
  return buildResult(routes.map(identify), issues)
}

/** Router instances share a catalogue but never compete across entry points. */
export const extractRoutes = async (options: ExtractRoutesOptions): Promise<ExtractRoutesResult> => {
  const ts = options.files?.length ? await loadTypeScript(options.ts) : undefined
  const sources = ts ? await sourceFiles(ts, options.files) : undefined
  const drafts = fileRoutes(options.filePaths ?? [], ts, sources)
  const issues: RouteIssue[] = []
  if (ts && sources) {
    const registered = await registeredRoutes(ts, sources)
    drafts.push(...registered.routes)
    issues.push(...registered.issues)
  } else if (options.files?.length) {
    issues.push({ file: options.files[0]!.filePath, reason: "TypeScript is unavailable for route extraction." })
  }
  return buildResult(await enrichExpoRoutes(drafts.map(identify), options), issues)
}

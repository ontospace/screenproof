// Auto-extracts RouteTable entries from React Router ASTs and Next.js/Expo file-system routes.
import type { RouteCondition } from "../check/routing/condition"
import { publicSegments } from "../check/routing/segments"
import type { RouteEntry, RouteSegment, RouteTable } from "../check/routing/types"
import { lineOf, loadTypeScript, parseSourceFile, unwrapExpr, type TsModule } from "../verify/ast-utils"
import { getCalleeName, getObjProp } from "./ast-helpers"
import { expoAppPath, expandExpoGroups, enrichExpoRoutes, expoPlatformSuffix, type ExpoRouteMetadata } from "./routes-expo"

type TsNode = import("../lang/ts").Node
type TsSourceFile = import("../lang/ts").SourceFile

/** Source metadata accompanying an extracted route entry. */
export interface ExtractedRouteMeta {
  readonly id: string
  readonly pattern: string
  readonly segments: readonly RouteSegment[]
  readonly file: string
  readonly line?: number
  readonly source: "react-router" | "nextjs-app" | "nextjs-pages" | "expo-router"
  readonly expo?: ExpoRouteMetadata
  readonly activeWhen?: RouteCondition
  readonly redirectTo?: string
  readonly requiresAuth?: boolean
}

/** Extracted `RouteTable` plus per-route source metadata. */
export interface ExtractRoutesResult {
  readonly routeTable: RouteTable
  readonly entries: readonly ExtractedRouteMeta[]
}

/** Input options for AST-based route extraction. */
export interface ExtractAstRoutesOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: TsSourceFile
  readonly ts?: TsModule
}

/** Input options for combined AST + file-system route extraction. */
export interface ExtractRoutesOptions {
  readonly filePaths?: readonly string[]
  readonly files?: readonly { readonly filePath: string; readonly source?: string; readonly sourceFile?: TsSourceFile }[]
  readonly ts?: TsModule
}

const normalizePath = (raw: string): string => {
  const cleaned = raw.replaceAll("\\", "/").replace(/\/+/g, "/")
  if (cleaned === "" || cleaned === "/") return "/"
  const withSlash = cleaned.startsWith("/") ? cleaned : `/${cleaned}`
  return withSlash.length > 1 && withSlash.endsWith("/") ? withSlash.slice(0, -1) : withSlash
}

const joinRoutePaths = (parent: string, child: string): string => {
  if (child === "" || child === "/") return normalizePath(parent)
  if (child.startsWith("/")) return normalizePath(child)
  const base = parent === "/" ? "" : parent.replace(/\/+$/, "")
  return normalizePath(`${base}/${child}`)
}

/** One folder or file name of a file-system router. A parallel slot (`@name`) has no segment. */
const fileSegment = (name: string): RouteSegment | undefined => {
  if (name.startsWith("(") && name.endsWith(")")) return { kind: "group", value: name }
  if (name.startsWith("@")) return undefined
  if (/^\[\[\.\.\.[^\]]+\]\]$/.test(name)) return { kind: "wildcard" }
  if (/^\[\.\.\.[^\]]+\]$/.test(name)) return { kind: "wildcard", required: true }
  const param = /^\[([^\]]+)\]$/.exec(name)?.[1]
  return param === undefined ? { kind: "static", value: name } : { kind: "param", name: param, optional: false }
}

const segmentText = (segment: RouteSegment): string =>
  segment.kind === "wildcard" ? "*" : segment.kind === "param" ? `:${segment.name}${segment.optional ? "?" : ""}` : segment.value

const fileRoute = (names: readonly string[]): { readonly pattern: string; readonly segments: readonly RouteSegment[] } => {
  const segments = names.flatMap((name) => fileSegment(name) ?? []).filter((segment) => segment.kind !== "group")
  return { pattern: `/${segments.map(segmentText).join("/")}`, segments }
}

const qualifiedName = (name: string): string => {
  const segment = fileSegment(name)
  return segment === undefined ? name : segmentText(segment)
}

const segmentCounts = (segments: readonly RouteSegment[]): readonly [number, number, number] => {
  const count = (kind: RouteSegment["kind"]): number => segments.filter((segment) => segment.kind === kind).length
  return [count("static") + count("group"), count("param"), count("wildcard")]
}

const compareRoutes = (a: ExtractedRouteMeta, b: ExtractedRouteMeta): number => {
  const [as, ad, aw] = segmentCounts(a.segments)
  const [bs, bd, bw] = segmentCounts(b.segments)
  if (aw !== bw) return aw - bw
  if (as !== bs) return bs - as
  if (ad !== bd) return ad - bd
  return a.pattern.localeCompare(b.pattern)
}

const makeRouteId = (prefix: string, pattern: string, index: number): string => {
  const slug =
    pattern === "/"
      ? "index"
      : pattern
          .slice(1)
          .replaceAll(/[^A-Za-z0-9]+/g, "_")
          .replace(/^_+|_+$/g, "")
  return `${prefix}:${slug || "root"}_${index}`
}

// An index file has no segment of its own, so `qualified` can be shorter than `segments`.
export const qualifiedRoute = (expo: ExpoRouteMetadata): readonly RouteSegment[] =>
  expo.segments.slice(0, expo.qualified.length).map((name) => fileSegment(name) ?? { kind: "static", value: name })

const buildResult = (entries: readonly ExtractedRouteMeta[]): ExtractRoutesResult => {
  const routes: RouteEntry[] = entries.map((e) => ({
    id: e.id,
    pattern: e.pattern,
    segments: e.segments,
    ...(e.activeWhen !== undefined ? { activeWhen: e.activeWhen } : {}),
    ...(e.expo !== undefined
      ? { routeGroup: e.expo.segments.filter((s) => s.startsWith("(")).join("/"), qualifiedPattern: `/${e.expo.qualified.join("/")}`, qualifiedSegments: qualifiedRoute(e.expo) }
      : {}),
    ...(e.redirectTo !== undefined ? { redirectTo: e.redirectTo } : {}),
    ...(e.requiresAuth !== undefined ? { requiresAuth: e.requiresAuth } : {}),
  }))
  return { routeTable: { routes }, entries }
}

const NEXT_PAGES_SKIP = new Set(["_app", "_document", "_error", "404", "500"])
const EXPO_SKIP_FILES = new Set(["_layout", "+not-found", "+html", "+middleware", "_sitemap"])

const SKIP_ROUTE_PATH_RE = /(?:^|\/)(?:\.worktrees|\.git|node_modules|android\/app|ios\/|__tests__|fixtures?|e2e)\//

/** Extract Next.js App Router, Next.js Pages Router, and Expo Router file-system routes. */
export const extractFileSystemRoutes = (filePaths: readonly string[]): ExtractRoutesResult => {
  const normalized = filePaths.map((p) => p.replaceAll("\\", "/")).filter((p) => !SKIP_ROUTE_PATH_RE.test(p))
  const expoRoots = new Set(
    normalized.flatMap((path) => {
      const app = expoAppPath(path)
      return app?.stem.split("/").at(-1) === "_layout" ? [app.root] : []
    })
  )
  const nextRoots = new Set(
    normalized.flatMap((path) => {
      const app = expoAppPath(path)
      return app?.stem.split("/").at(-1) === "page" && !expoRoots.has(app.root) ? [app.root] : []
    })
  )
  const entries: ExtractedRouteMeta[] = []

  for (const file of normalized) {
    const expoPath = expoAppPath(file)
    const appPageMatch = /^(?:.*\/)?app\/(.*)\/(page|route|\+api)\.(?:ts|tsx|js|jsx|mdx)$/.exec(file)
    const appRootPageMatch = /^(?:.*\/)?app\/(page|route|\+api)\.(?:ts|tsx|js|jsx|mdx)$/.exec(file)
    if ((appPageMatch !== null || appRootPageMatch !== null) && !expoRoots.has(expoPath?.root ?? "")) {
      const sub = appPageMatch !== null ? (appPageMatch[1] ?? "") : ""
      const kind = appPageMatch !== null ? appPageMatch[2] : appRootPageMatch?.[1]
      const segs = sub.length > 0 ? sub.split("/") : []
      const { pattern, segments } = fileRoute(segs)
      const source: ExtractedRouteMeta["source"] = kind === "+api" ? "expo-router" : "nextjs-app"
      const expo =
        source === "expo-router" && expoPath !== undefined
          ? { root: expoPath.root, segments: segs, disk: expoPath.stem.split("/"), qualified: segs.map(qualifiedName), api: true }
          : undefined
      entries.push({ id: makeRouteId(source, pattern, entries.length), pattern, segments, file, source, ...(expo === undefined ? {} : { expo }) })
      continue
    }

    const pagesMatch = /^(?:.*\/)?pages\/(.+)\.(?:ts|tsx|js|jsx|mdx)$/.exec(file)
    if (pagesMatch !== null && pagesMatch[1] !== undefined) {
      const segs = pagesMatch[1].split("/")
      const last = segs[segs.length - 1]
      if (last === undefined || NEXT_PAGES_SKIP.has(last)) continue
      if (last === "index") segs.pop()
      const { pattern, segments } = fileRoute(segs)
      entries.push({ id: makeRouteId("nextjs-pages", pattern, entries.length), pattern, segments, file, source: "nextjs-pages" })
      continue
    }

    if (expoPath !== undefined && !nextRoots.has(expoPath.root) && !file.endsWith(".mdx") && expoPlatformSuffix(expoPath.stem) === undefined) {
      const disk = expoPath.stem.split("/")
      const last = disk.at(-1)
      if (last === undefined || EXPO_SKIP_FILES.has(last) || last.startsWith("_")) continue
      const api = last.endsWith("+api")
      const screen = disk.slice()
      if (api) {
        const base = last.slice(0, -4)
        if (base.length > 0) screen[screen.length - 1] = base
        else screen.pop()
      }
      for (const variant of expandExpoGroups(screen)) {
        const segs = !api && last === "index" ? variant.slice(0, -1) : variant
        const { pattern, segments } = fileRoute(segs)
        const qualified = segs.map(qualifiedName)
        entries.push({
          id: makeRouteId("expo-router", pattern, entries.length),
          pattern,
          segments,
          file,
          source: "expo-router",
          expo: { root: expoPath.root, segments: variant, disk, qualified, api },
        })
      }
    }
  }

  // File-system routers match static before dynamic before catch-all; preserve duplicates!
  const sorted = [...entries].sort(compareRoutes)
  return buildResult(sorted)
}

const getJsxAttrString = (ts: TsModule, attrs: import("../lang/ts").JsxAttributes, name: string): string | undefined => {
  for (const prop of attrs.properties) {
    if (!ts.isJsxAttribute(prop) || !ts.isIdentifier(prop.name) || prop.name.text !== name) continue
    const init = prop.initializer
    if (init === undefined) return ""
    if (ts.isStringLiteral(init)) return init.text
    if (ts.isJsxExpression(init) && init.expression !== undefined) {
      const u = unwrapExpr(ts, init.expression)
      if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return u.text
    }
  }
  return undefined
}

const hasJsxAttr = (ts: TsModule, attrs: import("../lang/ts").JsxAttributes, name: string): boolean =>
  attrs.properties.some((p) => ts.isJsxAttribute(p) && ts.isIdentifier(p.name) && p.name.text === name)

const findNavigateTarget = (ts: TsModule, attrs: import("../lang/ts").JsxAttributes): string | undefined => {
  for (const prop of attrs.properties) {
    if (!ts.isJsxAttribute(prop) || !ts.isIdentifier(prop.name) || prop.name.text !== "element") continue
    if (prop.initializer === undefined || !ts.isJsxExpression(prop.initializer) || prop.initializer.expression === undefined) continue
    const expr = unwrapExpr(ts, prop.initializer.expression)
    if (ts.isJsxSelfClosingElement(expr) && expr.tagName.getText() === "Navigate") return getJsxAttrString(ts, expr.attributes, "to")
    if (ts.isJsxElement(expr) && expr.openingElement.tagName.getText() === "Navigate") return getJsxAttrString(ts, expr.openingElement.attributes, "to")
  }
  return undefined
}

/** Extract React Router routes (`createBrowserRouter` and `<Route path=...>`) from TS/TSX AST. */
export const extractAstRoutes = async (options: ExtractAstRoutesOptions): Promise<ExtractRoutesResult> => {
  const ts = await loadTypeScript(options.ts)
  if (ts === undefined) return buildResult([])
  const sf = options.sourceFile ?? (options.source !== undefined ? await parseSourceFile(ts, options.filePath, options.source) : undefined)
  if (sf === undefined) return buildResult([])

  const entries: ExtractedRouteMeta[] = []

  const visitRouterArray = (arr: import("../lang/ts").ArrayLiteralExpression, parentPath: string): void => {
    for (const el of arr.elements) {
      const obj = unwrapExpr(ts, el)
      if (!ts.isObjectLiteralExpression(obj)) continue
      const pathExpr = getObjProp(ts, obj, "path")
      const indexExpr = getObjProp(ts, obj, "index")
      const childrenExpr = getObjProp(ts, obj, "children")
      const isIndex = indexExpr !== undefined && indexExpr.kind === ts.SyntaxKind.TrueKeyword
      let fullPath: string | undefined
      if (pathExpr !== undefined) {
        const u = unwrapExpr(ts, pathExpr)
        if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) fullPath = joinRoutePaths(parentPath, u.text)
      } else if (isIndex) {
        fullPath = normalizePath(parentPath)
      }
      if (fullPath !== undefined && (childrenExpr === undefined || isIndex)) {
        entries.push({
          id: makeRouteId("rr", fullPath, entries.length),
          pattern: fullPath,
          segments: publicSegments(fullPath),
          file: options.filePath,
          line: lineOf(sf, obj.getStart(sf)),
          source: "react-router",
        })
      }
      if (childrenExpr !== undefined) {
        const ch = unwrapExpr(ts, childrenExpr)
        if (ts.isArrayLiteralExpression(ch)) visitRouterArray(ch, fullPath ?? parentPath)
      }
    }
  }

  const visitJsxRoute = (node: TsNode, parentPath: string): void => {
    if (ts.isJsxSelfClosingElement(node) && node.tagName.getText() === "Route") {
      const pathAttr = getJsxAttrString(ts, node.attributes, "path")
      const isIndex = hasJsxAttr(ts, node.attributes, "index")
      const fullPath = pathAttr !== undefined ? joinRoutePaths(parentPath, pathAttr) : isIndex ? normalizePath(parentPath) : undefined
      if (fullPath !== undefined) {
        const redirectTo = findNavigateTarget(ts, node.attributes)
        entries.push({
          id: makeRouteId("rr", fullPath, entries.length),
          pattern: fullPath,
          segments: publicSegments(fullPath),
          file: options.filePath,
          line: lineOf(sf, node.getStart(sf)),
          source: "react-router",
          ...(redirectTo !== undefined ? { redirectTo } : {}),
        })
      }
      return
    }
    if (ts.isJsxElement(node) && node.openingElement.tagName.getText() === "Route") {
      const pathAttr = getJsxAttrString(ts, node.openingElement.attributes, "path")
      const isIndex = hasJsxAttr(ts, node.openingElement.attributes, "index")
      const fullPath = pathAttr !== undefined ? joinRoutePaths(parentPath, pathAttr) : isIndex ? normalizePath(parentPath) : parentPath
      const hasChildRoute = node.children.some(
        (c) => (ts.isJsxElement(c) && c.openingElement.tagName.getText() === "Route") || (ts.isJsxSelfClosingElement(c) && c.tagName.getText() === "Route")
      )
      if (!hasChildRoute && (pathAttr !== undefined || isIndex)) {
        const redirectTo = findNavigateTarget(ts, node.openingElement.attributes)
        entries.push({
          id: makeRouteId("rr", fullPath, entries.length),
          pattern: fullPath,
          segments: publicSegments(fullPath),
          file: options.filePath,
          line: lineOf(sf, node.getStart(sf)),
          source: "react-router",
          ...(redirectTo !== undefined ? { redirectTo } : {}),
        })
      }
      for (const child of node.children) visitJsxRoute(child, fullPath)
      return
    }
    ts.forEachChild(node, (c) => visitJsxRoute(c, parentPath))
  }

  const visit = (node: TsNode): void => {
    if (ts.isCallExpression(node)) {
      const name = getCalleeName(ts, node.expression)
      if ((name === "createBrowserRouter" || name === "createHashRouter" || name === "createMemoryRouter") && node.arguments[0] !== undefined) {
        const arr = unwrapExpr(ts, node.arguments[0])
        if (ts.isArrayLiteralExpression(arr)) {
          visitRouterArray(arr, "/")
          return
        }
      }
    }
    if ((ts.isJsxElement(node) && node.openingElement.tagName.getText() === "Route") || (ts.isJsxSelfClosingElement(node) && node.tagName.getText() === "Route")) {
      visitJsxRoute(node, "/")
      return
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  return buildResult(entries)
}

/** Combine file-system route extraction and AST-based React Router extraction into one `RouteTable`. */
export const extractRoutes = async (options: ExtractRoutesOptions): Promise<ExtractRoutesResult> => {
  const entries: ExtractedRouteMeta[] = []
  if (options.filePaths !== undefined && options.filePaths.length > 0) {
    entries.push(...extractFileSystemRoutes(options.filePaths).entries)
  }
  for (const file of options.files ?? []) {
    const content = file.source ?? file.sourceFile?.text
    if (content !== undefined && !/create(?:Browser|Hash|Memory)Router|<Route\b/.test(content)) continue
    const res = await extractAstRoutes({ ...file, ...(options.ts !== undefined ? { ts: options.ts } : {}) })
    entries.push(...res.entries)
  }
  return buildResult(await enrichExpoRoutes(entries, options))
}

// lemmascript-exempt(io-adapter): Auto-extracts RouteTable entries from React Router ASTs and Next.js/Expo file-system routes.
import type { RouteEntry, RouteTable } from "../check/routing/types"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression

/** Source metadata accompanying an extracted route entry. */
export interface ExtractedRouteMeta {
  readonly id: string
  readonly pattern: string
  readonly file: string
  readonly line?: number
  readonly source: "react-router" | "nextjs-app" | "nextjs-pages" | "expo-router"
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

let cachedTs: TsModule | null | undefined

const loadTs = async (override?: TsModule): Promise<TsModule | undefined> => {
  if (override !== undefined) return override
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const mod = await import("typescript")
    cachedTs = mod
    return mod
  } catch {
    cachedTs = null
    return undefined
  }
}

const lineOf = (sf: TsSourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1

const unwrapExpr = (ts: TsModule, expr: TsExpression): TsExpression => {
  let cur: TsExpression = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isSatisfiesExpression(cur) || ts.isNonNullExpression(cur)) {
    cur = cur.expression
  }
  return cur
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

const fsSegmentToPattern = (seg: string): string | undefined => {
  if (seg.startsWith("(") && seg.endsWith(")")) return undefined
  if (seg.startsWith("@")) return undefined
  const catchAllOpt = /^\[\[\.\.\.([^\]]+)\]\]$/.exec(seg)
  if (catchAllOpt !== null) return "*"
  const catchAll = /^\[\.\.\.([^\]]+)\]$/.exec(seg)
  if (catchAll !== null) return "*"
  const dyn = /^\[([^\]]+)\]$/.exec(seg)
  if (dyn !== null && dyn[1] !== undefined) return `:${dyn[1]}`
  return seg
}

const segmentsToPattern = (segs: readonly string[]): string => {
  const mapped: string[] = []
  for (const s of segs) {
    const conv = fsSegmentToPattern(s)
    if (conv !== undefined) mapped.push(conv)
  }
  if (mapped.length === 0) return "/"
  return normalizePath(`/${mapped.join("/")}`)
}

const patternCounts = (pattern: string): readonly [number, number, number] => {
  if (pattern === "/") return [0, 0, 0]
  const segs = pattern.split("/").filter((s) => s.length > 0)
  let stat = 0
  let dyn = 0
  let wild = 0
  for (const seg of segs) {
    if (seg === "*") wild += 1
    else if (seg.startsWith(":")) dyn += 1
    else stat += 1
  }
  return [stat, dyn, wild]
}

const comparePatterns = (a: string, b: string): number => {
  const [as, ad, aw] = patternCounts(a)
  const [bs, bd, bw] = patternCounts(b)
  if (aw !== bw) return aw - bw
  if (as !== bs) return bs - as
  if (ad !== bd) return ad - bd
  return a.localeCompare(b)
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

const buildResult = (entries: readonly ExtractedRouteMeta[]): ExtractRoutesResult => {
  const routes: RouteEntry[] = entries.map((e) => ({
    id: e.id,
    pattern: e.pattern,
    ...(e.redirectTo !== undefined ? { redirectTo: e.redirectTo } : {}),
    ...(e.requiresAuth !== undefined ? { requiresAuth: e.requiresAuth } : {}),
  }))
  return { routeTable: { routes }, entries }
}

const NEXT_PAGES_SKIP = new Set(["_app", "_document", "_error", "404", "500"])
const EXPO_SKIP_FILES = new Set(["_layout", "+not-found", "+html", "+middleware", "_sitemap"])

/** Extract Next.js App Router, Next.js Pages Router, and Expo Router file-system routes. */
export const extractFileSystemRoutes = (filePaths: readonly string[]): ExtractRoutesResult => {
  const normalized = filePaths.map((p) => p.replaceAll("\\", "/"))
  const hasNextAppPages = normalized.some((p) => /(?:^|\/)app\/(?:.*\/)?page\.(?:ts|tsx|js|jsx|mdx)$/.test(p))
  const entries: ExtractedRouteMeta[] = []

  for (const file of normalized) {
    const appPageMatch = /^(?:.*\/)?app\/(.*)\/(page|route|\+api)\.(?:ts|tsx|js|jsx|mdx)$/.exec(file)
    const appRootPageMatch = /^(?:.*\/)?app\/(page|route|\+api)\.(?:ts|tsx|js|jsx|mdx)$/.exec(file)
    if (appPageMatch !== null || appRootPageMatch !== null) {
      const sub = appPageMatch !== null ? (appPageMatch[1] ?? "") : ""
      const kind = appPageMatch !== null ? appPageMatch[2] : appRootPageMatch?.[1]
      const segs = sub.length > 0 ? sub.split("/") : []
      const pattern = segmentsToPattern(segs)
      const source: ExtractedRouteMeta["source"] = kind === "+api" ? "expo-router" : "nextjs-app"
      entries.push({ id: makeRouteId(source, pattern, entries.length), pattern, file, source })
      continue
    }

    const pagesMatch = /^(?:.*\/)?pages\/(.+)\.(?:ts|tsx|js|jsx|mdx)$/.exec(file)
    if (pagesMatch !== null && pagesMatch[1] !== undefined) {
      const segs = pagesMatch[1].split("/")
      const last = segs[segs.length - 1]
      if (last === undefined || NEXT_PAGES_SKIP.has(last)) continue
      if (last === "index") segs.pop()
      const pattern = segmentsToPattern(segs)
      entries.push({ id: makeRouteId("nextjs-pages", pattern, entries.length), pattern, file, source: "nextjs-pages" })
      continue
    }

    if (!hasNextAppPages) {
      const expoMatch = /^(?:.*\/)?app\/(.+)\.(?:ts|tsx|js|jsx)$/.exec(file)
      if (expoMatch !== null && expoMatch[1] !== undefined) {
        const segs = expoMatch[1].split("/")
        const last = segs[segs.length - 1]
        if (last === undefined || EXPO_SKIP_FILES.has(last) || last.startsWith("_")) continue
        if (last.endsWith("+api")) {
          const base = last.slice(0, -4)
          if (base.length > 0) segs[segs.length - 1] = base
          else segs.pop()
        } else if (last === "index") {
          segs.pop()
        }
        const pattern = segmentsToPattern(segs)
        entries.push({ id: makeRouteId("expo-router", pattern, entries.length), pattern, file, source: "expo-router" })
      }
    }
  }

  // File-system routers match static before dynamic before catch-all; preserve duplicates!
  const sorted = [...entries].sort((a, b) => comparePatterns(a.pattern, b.pattern))
  return buildResult(sorted)
}

const getJsxAttrString = (ts: TsModule, attrs: import("typescript").JsxAttributes, name: string): string | undefined => {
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

const hasJsxAttr = (ts: TsModule, attrs: import("typescript").JsxAttributes, name: string): boolean =>
  attrs.properties.some((p) => ts.isJsxAttribute(p) && ts.isIdentifier(p.name) && p.name.text === name)

const findNavigateTarget = (ts: TsModule, attrs: import("typescript").JsxAttributes): string | undefined => {
  for (const prop of attrs.properties) {
    if (!ts.isJsxAttribute(prop) || !ts.isIdentifier(prop.name) || prop.name.text !== "element") continue
    if (prop.initializer === undefined || !ts.isJsxExpression(prop.initializer) || prop.initializer.expression === undefined) continue
    const expr = unwrapExpr(ts, prop.initializer.expression)
    if (ts.isJsxSelfClosingElement(expr) && expr.tagName.getText() === "Navigate") return getJsxAttrString(ts, expr.attributes, "to")
    if (ts.isJsxElement(expr) && expr.openingElement.tagName.getText() === "Navigate") return getJsxAttrString(ts, expr.openingElement.attributes, "to")
  }
  return undefined
}

const getObjProp = (ts: TsModule, obj: import("typescript").ObjectLiteralExpression, key: string): TsExpression | undefined => {
  for (const prop of obj.properties) {
    if (ts.isPropertyAssignment(prop) && (ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name)) && prop.name.text === key) {
      return prop.initializer
    }
  }
  return undefined
}

/** Extract React Router routes (`createBrowserRouter` and `<Route path=...>`) from TS/TSX AST. */
export const extractAstRoutes = async (options: ExtractAstRoutesOptions): Promise<ExtractRoutesResult> => {
  const ts = await loadTs(options.ts)
  if (ts === undefined) return buildResult([])
  const sf =
    options.sourceFile ??
    (options.source !== undefined
      ? ts.createSourceFile(options.filePath, options.source, ts.ScriptTarget.Latest, true, options.filePath.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
      : undefined)
  if (sf === undefined) return buildResult([])

  const entries: ExtractedRouteMeta[] = []

  const visitRouterArray = (arr: import("typescript").ArrayLiteralExpression, parentPath: string): void => {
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
      if (fullPath !== undefined && childrenExpr === undefined) {
        entries.push({
          id: makeRouteId("rr", fullPath, entries.length),
          pattern: fullPath,
          file: options.filePath,
          line: lineOf(sf, obj.getStart(sf)),
          source: "react-router",
        })
      } else if (fullPath !== undefined && isIndex) {
        entries.push({
          id: makeRouteId("rr", fullPath, entries.length),
          pattern: fullPath,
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
      const callee = unwrapExpr(ts, node.expression)
      const name = ts.isIdentifier(callee) ? callee.text : ts.isPropertyAccessExpression(callee) ? callee.name.text : undefined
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
    const res = await extractAstRoutes({ ...file, ...(options.ts !== undefined ? { ts: options.ts } : {}) })
    entries.push(...res.entries)
  }
  return buildResult(entries)
}

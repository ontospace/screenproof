// Lower router registrations, not unmounted route-shaped tags or config objects.
import { forEachAsync, forEachChildAsync } from "../lang/ts/async"
import type * as TS from "../lang/ts"
import { always, both, either, never, negate, type RouteCondition } from "../check/routing/condition"
import { branches, concreteMatches, parsePattern } from "../check/routing/machine"
import type { RouteOwner, RouteSegment } from "../check/routing/types"
import { lineOf, type TsModule, type TsSourceFile } from "../verify/ast-utils"
import { propNameText } from "./ast-helpers"
import { routeBindings, type Bindings } from "./routes-bindings"
import { constantCanMatch, lazyRouteArray } from "./routes-angular"
import type { RouteDraft, RouteIssue } from "./routes"

interface Catalogue {
  readonly routes: RouteDraft[]
  readonly issues: RouteIssue[]
}

interface Context extends Catalogue, Bindings {
  readonly owner: RouteOwner
  readonly ts: TsModule
}

interface Parent {
  readonly pattern: string
  readonly segments: readonly RouteSegment[]
  readonly guard: RouteCondition
  readonly ancestors: readonly string[]
}

type Field = TS.Expression | true
type Fields = Map<string, Field>

const here = (ctx: Bindings, node: TS.Node) => ({ file: ctx.path(node), line: lineOf(node.getSourceFile(), node.getStart()) })
const unsupported = (ctx: Context, node: TS.Node, reason: string): undefined => {
  ctx.issues.push({ ...here(ctx, node), owner: ctx.owner, reason })
}

const string = async (ctx: Context, expr?: Field): Promise<string | undefined> => {
  if (!expr || expr === true) return undefined
  const value = await ctx.value(expr)
  return ctx.ts.isStringLiteralLike(value) ? value.text : undefined
}

const bool = async (ctx: Context, expr?: Field): Promise<boolean | undefined> => {
  if (!expr || expr === true) return expr === true
  const value = await ctx.value(expr)
  if (value.kind === ctx.ts.SyntaxKind.TrueKeyword) return true
  if (value.kind === ctx.ts.SyntaxKind.FalseKeyword) return false
  return undefined
}

const fieldsOf = async (ctx: Context, obj: TS.ObjectLiteralExpression | TS.JsxAttributes, seen = new Set<TS.Node>()): Promise<Fields | undefined> => {
  const { ts } = ctx
  if (seen.has(obj)) return undefined
  const fields: Fields = new Map()
  for (const prop of obj.properties) {
    if (ts.isJsxSpreadAttribute(prop) || ts.isSpreadAssignment(prop)) {
      const value = await ctx.value(prop.expression)
      if (!ts.isObjectLiteralExpression(value)) return undefined
      const nested = await fieldsOf(ctx, value, new Set(seen).add(obj))
      if (!nested) return undefined
      for (const [name, field] of nested) fields.set(name, field)
    } else if (ts.isPropertyAssignment(prop)) {
      const name = propNameText(ts, prop.name)
      if (name === undefined) return undefined
      fields.set(name, prop.initializer)
    } else if (ts.isShorthandPropertyAssignment(prop)) {
      const declaration = (await ctx.program.checker.getShorthandAssignmentValueSymbol(prop))?.valueDeclaration
      if (!declaration || !ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name)) return undefined
      fields.set(prop.name.text, declaration.name)
    } else if (ts.isJsxAttribute(prop) && ts.isIdentifier(prop.name)) {
      const init = prop.initializer
      const expr = init && ts.isJsxExpression(init) ? init.expression : init
      if (expr === undefined && init) return undefined
      fields.set(prop.name.text, expr ?? true)
    } else return undefined
  }
  return fields
}

const guard = async (ctx: Context, condition: TS.Expression): Promise<RouteCondition | undefined> => {
  const { ts } = ctx
  const value = await ctx.value(condition)
  const constant = await bool(ctx, value)
  if (constant !== undefined) return constant ? always : never
  if (ts.isPrefixUnaryExpression(value) && value.operator === ts.SyntaxKind.ExclamationToken) {
    const operand = await guard(ctx, value.operand)
    return operand && negate(operand)
  }
  if (ts.isBinaryExpression(value)) {
    const op = value.operatorToken.kind
    if (op !== ts.SyntaxKind.AmpersandAmpersandToken && op !== ts.SyntaxKind.BarBarToken) return undefined
    const left = await guard(ctx, value.left)
    const right = await guard(ctx, value.right)
    if (left && right) return op === ts.SyntaxKind.AmpersandAmpersandToken ? both(left, right) : either(left, right)
  }
  if (ts.isIdentifier(condition)) {
    const symbol = await ctx.program.symbolOf(condition)
    const decl = symbol?.valueDeclaration
    if (decl && (ts.isParameter(decl) || ts.isBindingElement(decl) || (ts.isVariableDeclaration(decl) && (decl.parent.flags & ts.NodeFlags.Const) !== 0))) {
      const key = await ctx.program.symbolId(condition)
      if (key) return { kind: "input", key, label: condition.text }
    }
  }
  return undefined
}

const join = (base: string, part: string): string => {
  const path = part.startsWith("/") ? part : `${base}/${part}`
  return "/" + path.split("/").filter(Boolean).join("/")
}

const tag = async (ctx: Context, expr: TS.Expression | TS.JsxNamespacedName, name: string): Promise<boolean> => {
  const expected = ctx.owner.kind === "declarative" ? "declarative" : "react"
  return (await ctx.api(expr)) === `${expected}.${name}`
}

const redirect = async (ctx: Context, node: TS.Node, fields: Fields, parent: Parent, pattern: string): Promise<string | undefined> => {
  const { ts } = ctx
  const angular = ctx.owner.kind === "angular"
  let target: string | undefined
  if (angular) {
    if (!fields.has("redirectTo")) return undefined
    target = await string(ctx, fields.get("redirectTo"))
    if ((await string(ctx, fields.get("pathMatch"))) !== "full" && (await string(ctx, fields.get("path"))) !== "**" && !target?.startsWith("/"))
      return unsupported(ctx, node, "A relative Angular prefix redirect can preserve a variable suffix.")
  } else {
    const field = fields.get("element")
    if (!field || field === true) return undefined
    const element = await ctx.value(field)
    const opening = ts.isJsxElement(element) ? element.openingElement : ts.isJsxSelfClosingElement(element) ? element : undefined
    if (!opening || !(await tag(ctx, opening.tagName, "Navigate"))) return undefined
    const props = await fieldsOf(ctx, opening.attributes)
    const to = props?.get("to")
    const destination = to && to !== true ? await ctx.value(to) : undefined
    target = destination && ts.isObjectLiteralExpression(destination) ? await string(ctx, (await fieldsOf(ctx, destination))?.get("pathname")) : await string(ctx, to)
    if (props?.has("relative") && (await string(ctx, props.get("relative"))) !== "route") target = undefined
  }
  if (target === undefined || (angular && /(?:^|\/):/.test(target))) {
    unsupported(ctx, node, "The redirect target is not a fixed URL.")
    return undefined
  }
  if (target.startsWith("/") || /^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(target)) return target
  const bases = angular ? [parent.pattern] : (await string(ctx, fields.get("path"))) ? [pattern, ...parent.ancestors] : [...parent.ancestors]
  const parts = target.split("/")
  while (parts[0] === "..") {
    bases.shift()
    parts.shift()
  }
  const base = bases[0] ?? "/"
  if (parsePattern(base).some((s) => s.kind !== "static")) {
    unsupported(ctx, node, "The relative redirect depends on route parameters.")
    return undefined
  }
  return join(base, parts.filter((part) => part !== ".").join("/"))
}

const record = async (ctx: Context, node: TS.Node, fields: Fields | undefined, parent: Parent, children?: (branch: Parent) => Promise<unknown>): Promise<void> => {
  if (!fields) return unsupported(ctx, node, "Could not resolve the route registration properties.")
  const angular = ctx.owner.kind === "angular"
  const path = await string(ctx, fields.get("path"))
  const index = await bool(ctx, fields.get("index"))
  const sensitive = angular || ctx.owner.kind === "declarative" || (await bool(ctx, fields.get("caseSensitive")))
  if ((fields.has("path") && path === undefined) || index === undefined || sensitive === undefined)
    return unsupported(ctx, node, "The route path, index or matching mode is dynamic.")
  if (angular && ["matcher", "outlet"].some((key) => fields.has(key))) {
    return unsupported(ctx, node, "This Angular route has a custom matcher or outlet.")
  }
  const canMatch = fields.get("canMatch")
  if (angular && canMatch) {
    const allowed = canMatch === true ? undefined : await constantCanMatch(ctx, canMatch)
    if (allowed === undefined) return unsupported(ctx, node, "The Angular canMatch result depends on runtime state.")
    if (!allowed) return
  }
  if (angular && path === undefined) return unsupported(ctx, node, "An Angular route has no static path.")
  const full = angular && (await string(ctx, fields.get("pathMatch"))) === "full"
  if (angular && fields.has("pathMatch") && !full && (await string(ctx, fields.get("pathMatch"))) !== "prefix")
    return unsupported(ctx, node, "The Angular matching mode is dynamic.")
  const local = angular && path === "**" ? "*" : (path ?? "")
  if (!angular && local.split("/").some((part) => part.startsWith(":") && !/^:[\w-]+\??$/.test(part)))
    return unsupported(ctx, node, "The dynamic segment has an unsupported suffix.")
  const pattern = join(parent.pattern, local)
  const absolute = local.startsWith("/")
  if (absolute && parent.pattern !== "/" && pattern !== parent.pattern && !pattern.startsWith(parent.pattern + "/")) {
    return unsupported(ctx, node, "An absolute child path does not extend its parent.")
  }
  const suffix = absolute ? local.split("/").filter(Boolean).slice(parent.segments.length).join("/") : local
  const segments = [...parent.segments, ...parsePattern(suffix, sensitive)]
  const before = ctx.routes.length
  await children?.({ pattern, segments, guard: parent.guard, ancestors: path ? [pattern, ...parent.ancestors] : parent.ancestors })
  if (full && children && ctx.routes.slice(before).some((child) => child.segments?.length !== segments.length))
    unsupported(ctx, node, "The Angular parent requires a full match before its nonempty children.")
  if (path === undefined && !index) return
  // A parent endpoint is the fallback for an empty remaining path. A child
  // index or splat that can consume no segments is selected first.
  const fallbacks = ctx.routes.slice(before).map((child, i) => ({ ...child, id: String(i), segments: child.segments?.slice(segments.length) }))
  const emptyChildren = concreteMatches(branches(fallbacks), [])
  const when = both(parent.guard, ...emptyChildren.filter((child) => angular || child.branch.segments.length === 0).map((child) => negate(child.branch.route.activeWhen ?? always)))
  if (when.kind === "constant" && !when.value) return
  const redirectTo = await redirect(ctx, node, fields, parent, pattern)
  const prefix = angular && fields.has("redirectTo") && path !== "**" && (await string(ctx, fields.get("pathMatch"))) !== "full"
  ctx.routes.push({
    ...here(ctx, node),
    source: angular ? "angular" : "react-router",
    owner: ctx.owner,
    pattern: prefix ? join(pattern, "*") : pattern,
    segments: prefix ? [...segments, { kind: "wildcard", required: false }] : segments,
    ...(index ? { index } : {}),
    ...(redirectTo === undefined ? {} : { redirectTo }),
    ...(when.kind === "constant" && when.value ? {} : { activeWhen: when }),
  })
}

const jsxRoutes = async (ctx: Context, node: TS.Node, parent: Parent): Promise<void> => {
  const { ts } = ctx
  if (ts.isJsxText(node) || node.kind === ts.SyntaxKind.NullKeyword || node.kind === ts.SyntaxKind.FalseKeyword) return
  if (ts.isJsxExpression(node)) {
    if (node.expression) await jsxRoutes(ctx, await ctx.value(node.expression), parent)
    return
  }
  if (ts.isJsxFragment(node)) return await forEachAsync(node.children, async (child) => await jsxRoutes(ctx, child, parent))
  if (ts.isConditionalExpression(node) || (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)) {
    const input = await guard(ctx, ts.isConditionalExpression(node) ? node.condition : node.left)
    if (!input) return unsupported(ctx, node, "The route registration guard could not be resolved.")
    await jsxRoutes(ctx, await ctx.value(ts.isConditionalExpression(node) ? node.whenTrue : node.right), { ...parent, guard: both(parent.guard, input) })
    if (ts.isConditionalExpression(node)) await jsxRoutes(ctx, await ctx.value(node.whenFalse), { ...parent, guard: both(parent.guard, negate(input)) })
    return
  }
  const opening = ts.isJsxElement(node) ? node.openingElement : ts.isJsxSelfClosingElement(node) ? node : undefined
  if (!opening || !(await tag(ctx, opening.tagName, "Route"))) return unsupported(ctx, node, "Expected a bound Route declaration or fragment.")
  const props = await fieldsOf(ctx, opening.attributes)
  const child = props?.get("children")
  await record(ctx, node, props, parent, async (branch) => {
    if (ts.isJsxElement(node)) await forEachAsync(node.children, async (entry) => await jsxRoutes(ctx, entry, branch))
    if (child && child !== true) await jsxRoutes(ctx, await ctx.value(child), branch)
  })
}

const arrayRoutes = async (ctx: Context, expr: TS.Expression, parent: Parent, seen = new Set<TS.Node>()): Promise<void> => {
  const { ts } = ctx
  const value = await ctx.value(expr)
  if (seen.has(value)) return unsupported(ctx, expr, "Cyclic route registration.")
  if (ts.isCallExpression(value) && (await tag(ctx, value.expression, "createRoutesFromElements")) && value.arguments[0]) {
    return await jsxRoutes(ctx, await ctx.value(value.arguments[0]), parent)
  }
  if (!ts.isArrayLiteralExpression(value)) return unsupported(ctx, expr, "The registered route list is dynamic, mutated or unavailable.")
  const nested = new Set(seen).add(value)
  for (const item of value.elements) {
    if (ts.isSpreadElement(item)) {
      await arrayRoutes(ctx, item.expression, parent, nested)
      continue
    }
    const obj = await ctx.value(item)
    const fields = ts.isObjectLiteralExpression(obj) ? await fieldsOf(ctx, obj) : undefined
    const loader = fields?.get("loadChildren")
    let children = fields?.get("children")
    if (ctx.owner.kind === "angular" && loader) {
      const table = loader !== true ? await lazyRouteArray(ctx, loader) : undefined
      if (table === undefined || children) {
        unsupported(ctx, obj, "Could not resolve the Angular lazy child routes.")
        continue
      }
      children = table
    }
    await record(ctx, obj, fields, parent, children && children !== true ? async (branch) => await arrayRoutes(ctx, children, branch, nested) : undefined)
  }
}

const angularRoots = new Set(["angular.provideRouter", "angular.RouterModule.forRoot"])
const reactRoots = new Set(["createBrowserRouter", "createHashRouter", "createMemoryRouter", "useRoutes"])

export const registeredRoutes = async (ts: TsModule, sources: ReadonlyMap<string, TsSourceFile>, standalone = false): Promise<Catalogue> => {
  const catalogue: Catalogue = { routes: [], issues: [] }
  const bindings = await routeBindings(ts, sources, standalone)
  if (!bindings) return catalogue
  const parent: Parent = { pattern: "/", segments: [], guard: always, ancestors: ["/"] }
  const visit = async (node: TS.Node): Promise<void> => {
    if (ts.isJsxElement(node) || ts.isCallExpression(node)) {
      const key = await bindings.api(ts.isJsxElement(node) ? node.openingElement.tagName : node.expression)
      const [module, name] = key?.split(".") ?? []
      const angular = key !== undefined && angularRoots.has(key)
      const react = (module === "react" || module === "declarative") && (ts.isJsxElement(node) ? name === "Routes" : reactRoots.has(name ?? ""))
      if (angular || react) {
        const pos = node.getSourceFile().getLineAndCharacterOfPosition(node.getStart())
        const root = `${bindings.path(node)}:${pos.line + 1}:${pos.character + 1}`
        const kind = angular ? "angular" : module === "react" ? "react-router" : "declarative"
        const ctx: Context = { ts, ...bindings, ...catalogue, owner: { kind, root } }
        if (ts.isJsxElement(node)) await forEachAsync(node.children, async (child) => await jsxRoutes(ctx, child, parent))
        else if (node.arguments[0]) await arrayRoutes(ctx, node.arguments[0], parent)
        else unsupported(ctx, node, "Missing router configuration.")
      }
    }
    await forEachChildAsync(node, visit)
  }
  for (const sf of bindings.entries) await visit(sf)
  return catalogue
}

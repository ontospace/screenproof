import { flatMapAsync, forEachChildAsync } from "../../lang/ts/async"
import { URL } from "node:url"
import type * as TS from "../../lang/ts"
import { type RouteCondition } from "../../check/routing/condition"
import type { ExtractedRouteMeta } from "../../extract/routes"
import { expoAppPath, expoPlatformSuffix } from "../../extract/routes-expo"
import type { DataflowProgram } from "../../verify/ts-dataflow"
import { declarationValue, exported, importBinding, resolveFunction, sourceImports } from "./source-bindings"
import type { ExpoNavActionSpec } from "./navigation-compose"
import { createFlowRuntime, executeStatements, rootArgs, topLevelFunctions } from "./source-flow"
import { at, empty, external, field, fields, freshState, literal, numberOf, one, stringOf, type Datum, type FlowIssue, type FlowRuntime, type FlowState } from "./source-values"

export type ExpoNavigationKind = "push" | "pop" | "replace" | "reset" | "dismissTo" | "switch"

export interface ExpoActionPath {
  readonly kind: ExpoNavigationKind
  readonly route?: string
  readonly tabIdx?: number
  readonly guard: RouteCondition
  readonly location: string
  readonly tabOperation?: ExpoNavActionSpec["tabOperation"]
}
export interface ExpoSourceNavigation {
  readonly actions: readonly ExpoActionPath[]
  readonly issues: readonly FlowIssue[]
}

const navMethods = new Map<string, ExpoNavigationKind>([
  ["push", "push"],
  ["navigate", "push"],
  ["replace", "replace"],
  ["back", "pop"],
  ["dismiss", "pop"],
  ["dismissAll", "reset"],
  ["dismissTo", "dismissTo"],
])

const absoluteHref = (path: string, origin: string | undefined, dir: boolean): string | undefined => {
  if (path.startsWith("/") || /^[a-z][a-z0-9+.-]*:/i.test(path)) return path
  if ((!path.startsWith("./") && !path.startsWith("../")) || origin === undefined) return undefined
  try {
    const url = new URL(path, `https://screenproof.invalid${origin}${dir && !origin.endsWith("/") ? "/" : ""}`)
    return url.pathname + url.search + url.hash
  } catch {
    return undefined
  }
}

const parameter = (state: FlowState, v: Datum | undefined, repeated: boolean): string | undefined => {
  if (v?.kind === "literal" && (typeof v.value === "string" || typeof v.value === "number")) {
    const segment = String(v.value)
    return segment.length === 0 ? undefined : encodeURIComponent(segment)
  }
  const object = v?.kind === "object" ? state.heap.get(v.id) : undefined
  if (object?.array !== true || !repeated) return undefined
  const segments = [...object.fields].filter(([key]) => key !== "length").map(([, item]) => parameter(state, item, false))
  return segments.length > 0 && segments.every((item) => item !== undefined) ? segments.join("/") : undefined
}

const concreteHref = (state: FlowState, href: Datum | undefined, origin: string | undefined, options: Datum | undefined): string | undefined => {
  if (href === undefined) return undefined
  const dir = options !== undefined && field(state, options, "relativeToDirectory")
  const relativeToDirectory = dir !== false && dir?.kind === "literal" && dir.value === true
  const pathname = stringOf(href) ?? stringOf(field(state, href, "pathname"))
  if (pathname === undefined) return undefined
  const params = field(state, href, "params")
  let invalid = false
  const substituted = pathname.replace(/\[(\.\.\.)?([^\]]+)\]/g, (_match, repeated: string | undefined, key: string) => {
    const value = params === undefined ? undefined : parameter(state, field(state, params, key), repeated !== undefined)
    if (value === undefined) invalid = true
    return value ?? ""
  })
  return invalid ? undefined : absoluteHref(substituted, origin, relativeToDirectory)
}

const observeJsx = async (runtime: FlowRuntime, state: FlowState, node: Datum, origin: string | undefined, depth = 0): Promise<readonly FlowState[]> => {
  if (node.kind !== "jsx" || depth > 12) return [state]
  const isLink = node.tag.kind === "api" && node.tag.module === "expo-router" && ["Link", "Redirect"].includes(node.tag.names[0] ?? "")
  if (isLink) {
    const route = concreteHref(state, node.props.get("href"), origin, undefined)
    state.events.push({ kind: node.tag.kind === "api" && node.tag.names[0] === "Redirect" ? "replace" : "push", node: node.node, values: [literal(route)] })
  }
  const callbackResults: FlowState[] = []
  for (const [prop, handler] of node.props) {
    if (!prop.startsWith("on") || handler.kind !== "function") continue
    const fresh = { ...state, events: [], issues: [...state.issues], locals: new Map(state.locals), globalObjects: new Set(state.globalObjects), heap: new Map(state.heap) }
    for (const outcome of await runtime.invoke(fresh, handler, rootArgs(runtime, handler.node))) callbackResults.push(outcome.state)
  }
  return [state, ...callbackResults, ...(await flatMapAsync(node.children, async (child) => await observeJsx(runtime, state, child, origin, depth + 1)))]
}

const allowedHook = (callee: Datum, args: readonly Datum[]): boolean =>
  callee.kind === "api" &&
  callee.names[0] !== undefined &&
  (callee.names[0].startsWith("use") || callee.module === "react-native") &&
  args.every((arg) => arg.kind !== "function" && arg.kind !== "object")

const createRuntime = (program: DataflowProgram, origin: string | undefined): FlowRuntime => {
  const runtime = createFlowRuntime(program, {
    async call(api, args, state, node) {
      const action = api.module === "expo-router" && api.names[0] === "router" ? navMethods.get(api.names[1] ?? "") : undefined
      if (action !== undefined) {
        const route = action === "pop" || action === "reset" ? undefined : concreteHref(state, args[0], origin, args[1])
        state.events.push({ kind: action, node, values: [literal(route)] })
        if (action === "pop" && api.names[1] === "dismiss" && args.length > 0) state.issues.push({ node, reason: "Multi-screen dismiss requires navigator history" })
        return one(state, empty)
      }
      if (api.module === "expo-router" && api.names[0] === "useRouter") return one(state, external("expo-router", "router"))
      if ((api.module === "expo-router" || api.module === "@react-navigation/native") && api.names[0] === "useNavigation") {
        return one(state, external("react-navigation", "navigation"))
      }
      if (api.module === "@react-navigation/native" && api.names[0] === "TabActions" && api.names[1] === "jumpTo") {
        return one(state, { ...external("react-navigation", "jump"), recv: args[0] ?? empty })
      }
      if (api.module === "@react-navigation/native" && api.names[0] === "CommonActions" && api.names[1] === "reset") {
        return one(state, { ...external("react-navigation", "reset"), recv: args[0] ?? empty })
      }
      if (api.module === "react-navigation" && api.names[0] === "navigation") {
        const method = api.names[1]
        if (method === "jumpTo") {
          state.events.push({ kind: "tab-jump", node, values: [args[0] ?? empty] })
          return one(state, empty)
        }
        if (method === "reset") {
          state.events.push({ kind: "tab-reset", node, values: [args[0] ?? empty] })
          return one(state, empty)
        }
        if (method === "dispatch") {
          const action = args[0]
          if (action?.kind !== "api" || action.module !== "react-navigation" || (action.names[0] !== "jump" && action.names[0] !== "reset")) return undefined
          state.events.push({ kind: `tab-${action.names[0]}`, node, values: [action.recv ?? empty] })
          return one(state, empty)
        }
      }
      if (api.module === "expo-router" && api.names[0] === "router" && api.names[1] === "setParams") return one(state, empty)
      if (api.module === "react" && ["useEffect", "useLayoutEffect", "useMemo", "useCallback"].includes(api.names[0] ?? "")) {
        const callback = args[0]
        if (callback?.kind !== "function") return undefined
        if (api.names[0] === "useCallback") return one(state, callback)
        return (await runtime.invoke(state, callback, [])).map((outcome) => (api.names[0] === "useMemo" ? outcome : { state: outcome.state, value: empty }))
      }
      if (api.module === "react" && (api.names[0] === "useState" || (api.names[0] === "default" && api.names[1] === "useState"))) {
        const init = args[0]
        const initOutcomes = init?.kind === "function" ? await runtime.invoke(state, init, []) : one(state, init ?? empty)
        return initOutcomes.map((outcome) => {
          const current = runtime.input(node, "useState")
          const cell = runtime.alloc(outcome.state, false, [["value", current]])
          const setter: Datum = { ...external("react-state", "setState"), recv: cell }
          const tuple = runtime.alloc(outcome.state, true, [
            ["0", current],
            ["1", setter],
          ])
          return { state: outcome.state, value: tuple }
        })
      }
      if (api.module === "react-state" && api.names[0] === "setState") {
        const cell = api.recv?.kind === "object" ? state.heap.get(api.recv.id) : undefined
        const current = cell?.fields.get("value") ?? empty
        const next = args[0]
        if (next?.kind === "function") {
          return (await runtime.invoke(state, next, [current])).map((outcome) => {
            const target = api.recv?.kind === "object" ? outcome.state.heap.get(api.recv.id) : undefined
            if (target !== undefined) target.fields.set("value", runtime.input(node, "useState:updated"))
            return { state: outcome.state, value: empty }
          })
        }
        if (cell !== undefined) cell.fields.set("value", runtime.input(node, "useState:updated"))
        return one(state, empty)
      }
      if ((api.module === "@lingui/react" || api.module === "@lingui/react/macro") && api.names[0] === "useLingui") {
        return one(
          state,
          runtime.alloc(state, false, [
            ["t", external("@lingui/core", "t")],
            ["_", external("@lingui/core", "_")],
          ])
        )
      }
      if ((api.module === "@lingui/core" || api.module === "@lingui/core/macro") && (api.names[0] === "t" || api.names[0] === "_")) {
        return one(state, runtime.input(node, "i18n"))
      }
      return undefined
    },
    allowOpaqueCall: (_node, args, callee) => allowedHook(callee, args),
  })
  return runtime
}

const expoModules = new Set(["expo-router", "@react-navigation/native", "@react-navigation/native-stack", "@react-navigation/bottom-tabs"])

const includesExpoApi = async (program: DataflowProgram, file: TS.SourceFile): Promise<boolean> => {
  const collected = sourceImports(program.ts, file)
  if ([...collected].some((name) => expoModules.has(name))) return true
  // Check actual import bindings, including barrel re-exports.
  let relevant = false
  const visit = async (node: TS.Node): Promise<void> => {
    if (relevant) return
    if (program.ts.isIdentifier(node) && (program.ts.isImportSpecifier(node.parent) || program.ts.isImportClause(node.parent))) {
      const api = await importBinding(program, node)
      if (api !== undefined && expoModules.has(api.module)) {
        relevant = true
        return
      }
      const { checker, ts } = program
      const sym = await checker.getSymbolAtLocation(node)
      const def = sym !== undefined && (sym.flags & ts.SymbolFlags.Alias) !== 0 ? (await checker.getAliasedSymbol(sym)).declarations?.[0] : undefined
      if (def !== undefined) {
        const src = def.getSourceFile()
        relevant = [...sourceImports(ts, src)].some((name) => expoModules.has(name))
      }
    }
    await forEachChildAsync(node, visit)
  }
  await visit(file)
  return relevant
}

export const extractSourceNavigation = async (program: DataflowProgram, path: string, routes: readonly ExtractedRouteMeta[]): Promise<ExpoSourceNavigation> => {
  const sf = program.getSourceFile(path)
  if (sf === undefined || !(await includesExpoApi(program, sf))) return { actions: [], issues: [] }
  const { ts } = program
  const sourcePath = expoAppPath(path)
  const platform = sourcePath === undefined ? undefined : expoPlatformSuffix(sourcePath.stem)
  const sameScreen = (route: ExtractedRouteMeta) =>
    route.file === path ||
    (platform !== undefined && sourcePath !== undefined && route.expo?.root === sourcePath.root && route.expo.disk.join("/") === sourcePath.stem.slice(0, -(platform.length + 1)))
  const defaultRoute = routes.filter((route) => sameScreen(route) && route.expo?.api !== true)
  const origin = defaultRoute.length === 1 && !defaultRoute[0]!.pattern.includes(":") && !defaultRoute[0]!.pattern.includes("*") ? defaultRoute[0]!.pattern : undefined
  const tabLayouts = new Map<string, readonly string[]>()
  for (const route of defaultRoute) {
    const nearest = route.expo?.tabs?.at(-1)
    if (nearest !== undefined) tabLayouts.set(nearest.layout, nearest.names)
  }
  const registered = tabLayouts.size === 1 ? tabLayouts.values().next().value : undefined
  const runtime = createRuntime(program, origin)
  const direct = new Set(topLevelFunctions(program, sf))
  const defaultExport = await resolveFunction(program, declarationValue(program, await exported(program, sf, "default")))
  if (defaultExport !== undefined) direct.add(defaultExport)
  const runs: FlowState[] = []
  // Array shape or registration alone is not a proof. Execute module statements and
  // exported entries, with event callbacks evaluated under their render path.
  for (const module of await executeStatements(
    runtime,
    freshState(),
    sf.statements.filter((s) => !ts.isExportAssignment(s))
  )) {
    runs.push(module.state)
    for (const fn of direct) {
      const container = fn.parent
      const statement = ts.isVariableDeclaration(container) ? container.parent.parent : fn
      const exportedFn = fn === defaultExport || (ts.canHaveModifiers(statement) && ts.getModifiers(statement)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) === true)
      if (!exportedFn) continue
      const state = {
        ...module.state,
        events: [],
        issues: [],
        locals: new Map(module.state.locals),
        globalObjects: new Set(module.state.globalObjects),
        heap: new Map([...module.state.heap].map(([id, obj]) => [id, { ...obj, fields: new Map(obj.fields) }])),
      }
      for (const out of await runtime.invoke(state, fn, rootArgs(runtime, fn))) runs.push(...(await observeJsx(runtime, out.state, out.value, origin)))
    }
  }
  const actions = new Map<string, ExpoActionPath>()
  const issues = new Map<string, FlowIssue>()
  for (const state of runs) {
    for (const issue of state.issues) issues.set(`${at(issue.node)}:${issue.reason}`, issue)
    for (const event of state.events) {
      if (event.kind !== "tab-jump" && event.kind !== "tab-reset" && ![...navMethods.values()].includes(event.kind as ExpoNavigationKind)) continue
      if (event.kind === "tab-jump" || event.kind === "tab-reset") {
        const location = at(event.node)
        const value = event.values[0]
        if (registered === undefined || value === undefined) {
          issues.set(location, { node: event.node, reason: "Could not resolve the React Navigation action's registered Expo tabs." })
          continue
        }
        let tabOperation: ExpoNavActionSpec["tabOperation"]
        if (event.kind === "tab-jump") {
          const target = stringOf(value)
          if (target !== undefined) tabOperation = { kind: "jump", target, declared: registered }
        } else {
          const routesArg = field(state, value, "routes")
          const index = numberOf(field(state, value, "index"))
          const paths = routesArg === undefined ? undefined : fields(state, routesArg)
          const targets = paths === undefined ? undefined : [...paths].filter(([key]) => key !== "length").map(([, record]) => stringOf(field(state, record, "name")))
          if (index !== undefined && targets !== undefined && targets.every((target): target is string => target !== undefined)) {
            tabOperation = { kind: "reset", index, targets, declared: registered }
          }
        }
        if (tabOperation === undefined) {
          issues.set(location, { node: event.node, reason: "Could not resolve the React Navigation tab name or reset index." })
          continue
        }
        actions.set(JSON.stringify([tabOperation, location, state.guard]), {
          kind: tabOperation.kind === "jump" ? "switch" : "reset",
          tabOperation,
          guard: state.guard,
          location,
        })
        continue
      }
      const kind = event.kind as ExpoNavigationKind
      const route = stringOf(event.values[0])
      if (route === undefined && kind !== "pop" && kind !== "reset") {
        issues.set(at(event.node), { node: event.node, reason: "Could not resolve this navigation target to a concrete Expo href" })
        continue
      }
      if (route !== undefined && (!route.startsWith("/") || route.startsWith("//"))) continue
      const location = at(event.node)
      const key = JSON.stringify([kind, route, location, state.guard])
      actions.set(key, { kind, ...(route === undefined ? {} : { route }), guard: state.guard, location })
    }
  }
  // A failure before a potential router use is relevant, but a layout that
  // merely imports Stack or Tabs does not imply a navigation action.
  const hasNavigationCue = /\b(?:useRouter|router|Link|Redirect|useNavigation|TabActions|StackActions)\b/.test(sf.text) || actions.size > 0
  return { actions: [...actions.values()], issues: hasNavigationCue ? [...issues.values()] : [] }
}

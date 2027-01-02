import { filterAsync, flatMapAsync, mapAsync } from "../lang/ts/async"
import { always, both, either, negate, type RouteCondition } from "../check/routing/condition"
import { createFlowRuntime, runRoot } from "../frameworks/expo/source-flow"
import { loadTypeScript } from "../verify/ast-utils"
import { declarationValue, exported, resolveFunction } from "../frameworks/expo/source-bindings"
import { field, one, stringOf, truth, type Datum, type FlowRuntime, type FlowState } from "../frameworks/expo/source-values"
import { getOrCreateDataflowProgram } from "../verify/ts-dataflow"
import type { ExtractedRouteMeta, ExtractRoutesOptions } from "./routes"
import { routeFile } from "./routes-root"

export interface ExpoRouteMetadata {
  readonly root: string
  readonly segments: readonly string[]
  readonly disk: readonly string[]
  readonly qualified: readonly string[]
  readonly api: boolean
  readonly tabs?: readonly { readonly layout: string; readonly names: readonly string[] }[]
}

export const expoAppPath = (path: string): { readonly root: string; readonly stem: string } | undefined => {
  const file = routeFile(path)
  return file?.kind === "app" ? file : undefined
}

type ExpoPlatform = "ios" | "android" | "web" | "native"

export const expoPlatformSuffix = (stem: string): ExpoPlatform | undefined => /\.(android|ios|web|native)$/.exec(stem)?.[1] as ExpoPlatform | undefined

const platformTest = (value: Exclude<ExpoPlatform, "native">): RouteCondition => ({ kind: "equals", key: "expo:Platform.OS", label: "Platform.OS", value })

/** Expo's array syntax expands one physical route into each named group. */
export const expandExpoGroups = (segments: readonly string[]): readonly (readonly string[])[] =>
  segments.reduce<readonly (readonly string[])[]>(
    (paths, segment) => {
      const members =
        segment.startsWith("(") && segment.endsWith(")")
          ? segment
              .slice(1, -1)
              .split(",")
              .map((part) => `(${part.trim()})`)
          : [segment]
      return paths.flatMap((path) => members.map((member) => [...path, member]))
    },
    [[]]
  )

const isExpo = (tag: Datum, ...names: readonly string[]): boolean =>
  tag.kind === "api" && tag.module === "expo-router" && tag.names.length === names.length && tag.names.every((name, i) => name === names[i])

const navigator = (tag: Datum): string | undefined =>
  tag.kind === "api" && tag.module === "expo-router" && tag.names.length === 1 && ["Stack", "Tabs"].includes(tag.names[0]!) ? tag.names[0] : undefined

const layoutRuntime = (program: Parameters<typeof createFlowRuntime>[0]): FlowRuntime => {
  const runtime = createFlowRuntime(program, {
    read(base, key, _state, node) {
      if (base.kind === "api" && base.module === "react-native" && base.names.join(".") === "Platform" && key === "OS") {
        return runtime.input(node, "Platform.OS", "expo:Platform.OS")
      }
      return undefined
    },
    call: async (api, args, state, site) => {
      if (api.names.length === 1 && api.names[0] === "useState" && api.module === "react") {
        return one(state, { kind: "symbolic", key: `useState:${site.getSourceFile().fileName}:${site.pos}`, label: site.getText() })
      }
      if (api.module === "react" && api.names[0] === "useMemo") {
        if (args[0]?.kind !== "function") return undefined
        return await runtime.invoke(state, args[0], [])
      }
      return undefined
    },
    // Treat a call which supplies a layout input as opaque. An opaque result receives
    // a distinct input, and reuse of the returned value preserves that identity.
    allowOpaqueCall: (_site, args, callee) => callee.kind === "api" && args.every((arg) => arg.kind !== "function" && arg.kind !== "object"),
  })
  return runtime
}

type ScreenConditions = Map<string, RouteCondition[]>

const collectScreens = (runtime: FlowRuntime, state: FlowState, v: Datum, name: string, guard: RouteCondition, screens: ScreenConditions): boolean => {
  if (v.kind === "literal") return v.value == null || v.value === false
  if (v.kind !== "jsx") return false
  if (isExpo(v.tag, name, "Screen")) {
    const screen = stringOf(v.props.get("name"))
    if (screen === undefined) return false
    const entries = screens.get(screen) ?? []
    entries.push(guard)
    screens.set(screen, entries)
    return true
  }
  if (isExpo(v.tag, name, "Protected")) {
    const value = v.props.get("guard")
    if (value === undefined) return false
    const condition = both(guard, truth(runtime, value))
    return v.children.every((child) => collectScreens(runtime, state, child, name, condition, screens))
  }
  return v.tag.kind === "literal" && v.tag.value === undefined && v.children.every((child) => collectScreens(runtime, state, child, name, guard, screens))
}

interface Layout {
  readonly path: string
  readonly tabs: boolean
  readonly root: string
  readonly diskDirectory: readonly string[]
  readonly membership: (screen: string) => RouteCondition
}

const describeLayouts = async (runtime: FlowRuntime, paths: readonly string[]): Promise<Layout[]> =>
  await flatMapAsync(paths, async (path) => {
    const app = expoAppPath(path)
    if (app === undefined || app.stem.split("/").at(-1) !== "_layout") return []
    const variants = new Map<ExpoPlatform | undefined, string>([[undefined, path]])
    const root = app.root
    const base = app.stem
    for (const candidate of paths) {
      const variant = expoAppPath(candidate)
      const suffix = variant === undefined ? undefined : expoPlatformSuffix(variant.stem)
      if (variant?.root === root && suffix !== undefined && variant.stem.slice(0, -(suffix.length + 1)) === base) variants.set(suffix, candidate)
    }
    const native = both(
      negate(platformTest("web")),
      ...(variants.has("ios") ? [negate(platformTest("ios"))] : []),
      ...(variants.has("android") ? [negate(platformTest("android"))] : [])
    )
    const selected = (platform: ExpoPlatform | undefined): RouteCondition => {
      if (platform === "native") return native
      if (platform !== undefined) return platformTest(platform)
      return both(...[...variants.keys()].flatMap((name) => (name === undefined ? [] : [negate(name === "native" ? native : platformTest(name))])))
    }
    const renders = await flatMapAsync([...variants], async ([platform, candidate]) => {
      const sf = runtime.program.getSourceFile(candidate)
      const fn = sf === undefined ? undefined : await resolveFunction(runtime.program, declarationValue(runtime.program, await exported(runtime.program, sf, "default")))
      const when = selected(platform)
      if (fn === undefined) return [{ when, known: undefined, screens: new Map<string, RouteCondition[]>() }]
      return (await runRoot(runtime, fn)).map(({ state, value }) => {
        const screens: ScreenConditions = new Map()
        const name = value.kind === "jsx" ? navigator(value.tag) : undefined
        const understood =
          name !== undefined && value.kind === "jsx" && state.issues.length === 0 && value.children.every((child) => collectScreens(runtime, state, child, name, always, screens))
        return { when: both(when, state.guard), known: understood ? name : undefined, screens: understood ? screens : new Map<string, RouteCondition[]>() }
      })
    })
    return [
      {
        path,
        tabs: renders.length > 0 && renders.every((render) => render.known === "Tabs"),
        root: app.root,
        diskDirectory: app.stem.split("/").slice(0, -1),
        membership: (screen: string) =>
          renders.length === 0 ? always : either(...renders.map((render) => both(render.when, render.screens.has(screen) ? either(...render.screens.get(screen)!) : always))),
      },
    ]
  })

const belongs = (route: ExpoRouteMetadata, layout: Layout): boolean =>
  route.root === layout.root && layout.diskDirectory.length < route.disk.length && layout.diskDirectory.every((part, i) => route.disk[i] === part)

const routeRedirect = async (runtime: FlowRuntime, route: ExtractedRouteMeta, paths: readonly string[]): Promise<string | undefined> => {
  const app = expoAppPath(route.file)
  const variants =
    app === undefined
      ? [route.file]
      : [
          route.file,
          ...paths.filter((path) => {
            const candidate = expoAppPath(path)
            const suffix = candidate === undefined ? undefined : expoPlatformSuffix(candidate.stem)
            return suffix !== undefined && candidate?.root === app.root && candidate.stem.slice(0, -(suffix.length + 1)) === app.stem
          }),
        ]
  const targets = await flatMapAsync(variants, async (path) => {
    const sf = runtime.program.getSourceFile(path)
    const fn = sf === undefined ? undefined : await resolveFunction(runtime.program, declarationValue(runtime.program, await exported(runtime.program, sf, "default")))
    if (fn === undefined) return [undefined]
    return (await runRoot(runtime, fn)).map(({ state, value }) => {
      if (state.issues.length > 0 || value.kind !== "jsx" || !isExpo(value.tag, "Redirect")) return undefined
      const href = value.props.get("href")
      if (href === undefined) return undefined
      const target = stringOf(href) ?? stringOf(field(state, href, "pathname"))
      return target === undefined || target.startsWith(".") || target.includes("[") ? undefined : target
    })
  })
  const first = targets[0]
  return first !== undefined && targets.every((item) => item === first) ? first : undefined
}

export const enrichExpoRoutes = async (entries: readonly ExtractedRouteMeta[], options: ExtractRoutesOptions): Promise<readonly ExtractedRouteMeta[]> => {
  if (!entries.some((entry) => entry.expo !== undefined) || options.files === undefined) return entries
  const ts = options.ts ?? (await loadTypeScript())
  if (ts === undefined) return entries
  const files = options.files.flatMap((file) => {
    const code = file.source ?? file.sourceFile?.text
    return code === undefined ? [] : [{ path: file.filePath, code }]
  })
  const program = await getOrCreateDataflowProgram(ts, files)
  const rt = layoutRuntime(program)
  const paths = [...new Set([...(options.filePaths ?? []), ...files.map((file) => file.path)])]
  const layouts = await describeLayouts(rt, paths)
  const nextName = (route: ExpoRouteMetadata, layout: Layout, next: Layout | undefined): string =>
    route.segments.slice(layout.diskDirectory.length, next?.diskDirectory.length).join("/")
  const ancestorsOf = (route: ExpoRouteMetadata): Layout[] => layouts.filter((layout) => belongs(route, layout)).sort((a, b) => a.diskDirectory.length - b.diskDirectory.length)
  const visible = await filterAsync(entries, async (entry) => {
    if (entry.expo === undefined || entry.expo.api) return true
    const file = program.getSourceFile(entry.file)
    if (file === undefined) return true
    const module = await program.checker.getSymbolAtLocation(file)
    const binding = module === undefined ? undefined : (await program.checker.getExportsOfModule(module)).find((item) => item.name === "default")
    return (
      binding?.declarations?.some((decl) =>
        ts.isExportSpecifier(decl)
          ? !decl.isTypeOnly && !(ts.isExportDeclaration(decl.parent.parent) && decl.parent.parent.isTypeOnly)
          : !ts.isTypeAliasDeclaration(decl) && !ts.isInterfaceDeclaration(decl)
      ) === true
    )
  })
  const tabs = new Map<Layout, Set<string>>()
  for (const entry of visible) {
    const route = entry.expo
    if (route === undefined || route.api) continue
    const lineage = ancestorsOf(route)
    for (const [index, layout] of lineage.entries()) {
      if (!layout.tabs) continue
      const names = tabs.get(layout) ?? new Set()
      names.add(nextName(route, layout, lineage[index + 1]))
      tabs.set(layout, names)
    }
  }
  return await mapAsync(visible, async (entry) => {
    if (entry.expo === undefined || entry.expo.api) return entry
    const route = entry.expo
    const ancestor = ancestorsOf(route)
    const activeWhen = both(...ancestor.map((layout, i) => layout.membership(nextName(route, layout, ancestor[i + 1]))))
    const tabLayouts = ancestor.flatMap((layout) => {
      const names = tabs.get(layout)
      return names === undefined ? [] : [{ layout: layout.path, names: [...names] }]
    })
    const redirectTo = await routeRedirect(rt, entry, paths)
    return {
      ...entry,
      ...(tabLayouts.length === 0 ? {} : { expo: { ...route, tabs: tabLayouts } }),
      ...(activeWhen.kind === "constant" && activeWhen.value ? {} : { activeWhen }),
      ...(redirectTo !== undefined ? { redirectTo } : {}),
    }
  })
}

import { flatMapAsync, mapAsync } from "../../../lang/ts/async"
import { loadTypeScript, type TsNode, type TsSourceFile } from "../../ast-utils"
import { findComponents, JSX_RUNTIMES, functionValue, typedInput, isNonReact, readName } from "../../react/bindings"
import { sliceModule } from "../../react/module-slice"
import { initializeModule, moduleDefaultKey } from "../../react/imports"
import { createState, fork, loc, ReactExplorationLimit, type Component, type FnValue, type RunState, type Runtime, type Value } from "../../react/model"
import { concrete } from "../../react/values"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../../ts-dataflow"
import type { ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { deepReactHost } from "./host"
import { entryScope } from "./entry-scope"
import {
  apiName,
  asComponent,
  buildPath,
  calls,
  childrenProps,
  elementComponent,
  rememberSourcePath,
  type RootEnvironment,
  type SourceTree,
  type TreePath,
  TREE_PATH_LIMIT,
} from "./runtime"

const seedCandidate = async (program: DataflowProgram, sf: TsSourceFile): Promise<Component | undefined> => (await findComponents(program, sf))[0]
const exportsOf = async (program: DataflowProgram, sf: TsSourceFile) => {
  const mod = await program.checker.getSymbolAtLocation(sf)
  return mod === undefined
    ? []
    : await mapAsync(await program.checker.getExportsOfModule(mod), async (sym) =>
        (sym.flags & program.ts.SymbolFlags.Alias) !== 0 ? await program.checker.getAliasedSymbol(sym) : sym
      )
}

const exportedComponents = async (program: DataflowProgram, sf: TsSourceFile): Promise<readonly Component[]> => {
  const exported = await exportsOf(program, sf)
  return (await findComponents(program, sf)).filter((c) => {
    if (program.ts.isExportAssignment(c.node)) return true
    return exported.some((item) => item.valueDeclaration === c.node || item.declarations?.some((decl) => decl === c.node) === true)
  })
}

const exportedRenderBindings = async (rt: Runtime, state: RunState, sf: TsSourceFile): Promise<readonly RootEnvironment[]> => {
  const { ts } = rt.program
  return await flatMapAsync(await exportsOf(rt.program, sf), async (sym): Promise<RootEnvironment[]> => {
    const decl = sym.valueDeclaration ?? sym.declarations?.[0]
    if (decl === undefined || decl.getSourceFile() !== sf || !ts.isVariableDeclaration(decl) || !ts.isIdentifier(decl.name)) return []
    const value = await readName(rt, state, rt.global, decl.name)
    if (value.kind !== "component") return []
    const component = asComponent(value.fn, decl.name.text)
    return [{ rt: { ...rt, component }, closure: value.fn, state: fork(state), wrapper: value, server: false }]
  })
}

const entryCandidate = async (sf: TsSourceFile, program: DataflowProgram): Promise<Component | undefined> => {
  const { ts } = program
  const visit = (node: TsNode): Component | undefined => {
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node) || (ts.isFunctionDeclaration(node) && node.body !== undefined)) return { name: "module entry", node, fn: node }
    return ts.forEachChild(node, visit)
  }
  return (await seedCandidate(program, sf)) ?? visit(sf)
}

const entrySurface = (sf: TsSourceFile, program: DataflowProgram): boolean => {
  const { ts } = program
  const visit = (n: TsNode): true | undefined =>
    ts.isJsxElement(n) ||
    ts.isJsxFragment(n) ||
    ts.isJsxSelfClosingElement(n) ||
    (ts.isImportDeclaration(n) &&
      ts.isStringLiteralLike(n.moduleSpecifier) &&
      (JSX_RUNTIMES.has(n.moduleSpecifier.text) || ["react", "react-dom", "react-dom/client", "react-dom/server"].includes(n.moduleSpecifier.text)))
      ? true
      : ts.forEachChild(n, visit)
  return visit(sf) === true
}

const exportedRoot = async (rt: Runtime, state: RunState, comp: Component, server: boolean): Promise<RootEnvironment | undefined> => {
  const { ts } = rt.program
  const name =
    (ts.isFunctionDeclaration(comp.node) || ts.isVariableDeclaration(comp.node)) && comp.node.name !== undefined && ts.isIdentifier(comp.node.name) ? comp.node.name : undefined
  const raw = name === undefined ? state.env.get(moduleDefaultKey(comp.node.getSourceFile().fileName)) : await readName(rt, state, rt.global, name)
  const fn =
    raw?.kind === "function"
      ? raw
      : raw?.kind === "component"
        ? raw.fn
        : raw === undefined && ts.isFunctionDeclaration(comp.node)
          ? functionValue(state, comp.fn, rt.global, comp.name)
          : undefined
  return fn === undefined
    ? undefined
    : {
        rt: { ...rt, component: comp },
        state,
        closure: fn,
        server,
        ...(raw?.kind === "component" ? { wrapper: raw } : {}),
      }
}

export const runtimeFor = (program: DataflowProgram, component: Component, opts: ReactTreeDeepOptions): Runtime => ({
  program,
  component,
  global: { id: 0 },
  scopeIds: new WeakMap(),
  adapter: deepReactHost,
  options: {
    ...(opts.signal === undefined ? {} : { signal: opts.signal }),
    ...(opts.z3Path === undefined ? {} : { z3Path: opts.z3Path }),
    ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
  },
})

export const symbolicArgs = async (rt: Runtime, fn: FnValue, origin: string): Promise<readonly Value[]> =>
  await mapAsync(fn.node.parameters, async (p, i) => await typedInput(rt, p.name, `${origin}:${loc(fn.node)}:${i}`, `${origin}.${p.name.getText()}`, "input"))

export const exportedFunctions = async (rt: Runtime, state: RunState): Promise<readonly FnValue[]> => {
  const values = new Map<TsNode, FnValue>()
  const { ts, program } = rt.program
  for (const sf of program.getSourceFiles()) {
    if (!state.initializedModules.has(sf.fileName)) continue
    for (const item of await exportsOf(rt.program, sf)) {
      const declaration = item.valueDeclaration ?? item.declarations?.[0]
      if (declaration === undefined) continue
      const raw =
        (ts.isVariableDeclaration(declaration) || ts.isFunctionDeclaration(declaration)) && declaration.name !== undefined && ts.isIdentifier(declaration.name)
          ? await readName(rt, state, rt.global, declaration.name)
          : ts.isExportAssignment(declaration)
            ? state.env.get(moduleDefaultKey(sf.fileName))
            : undefined
      if (raw?.kind === "function") values.set(raw.node, raw)
    }
  }
  return [...values.values()]
}

/** Lower only composed source roots to render paths. An exported component is an open entry when no concrete root host call is supplied. */
// A renderer closes the entries it can import, including those reached
// through re-exports. It says nothing about an independent library in the
// same workspace. Keep explicit props when the boundary is unresolved.
const renderEntries = async (program: DataflowProgram, explicit: RootEnvironment[], candidates: RootEnvironment[]) => {
  if (!explicit.length) return candidates
  const closed = new Set<TsSourceFile>()
  for (const root of explicit) {
    const scope = root.entry && (await entryScope(program, root.entry))
    if (!scope) return explicit
    for (const file of scope) closed.add(file)
    closed.add(root.closure.node.getSourceFile())
  }
  return [...explicit, ...candidates.filter((root) => !closed.has(root.closure.node.getSourceFile()) && (!root.entry || !closed.has(root.entry)))]
}

export const sourceTree = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions): Promise<SourceTree | undefined> => {
  const ts = await loadTypeScript()
  if (ts === undefined) return undefined
  const program = await getOrCreateDataflowProgram(ts, files)
  const roots: RootEnvironment[] = []
  const targets = opts.onlyFiles && new Set([...opts.onlyFiles].map((file) => program.getSourceFile(file)))
  const explicit: RootEnvironment[] = []
  const incomplete: SourceTree["incomplete"][number][] = []
  const fallback = (
    await flatMapAsync(files, async (file) => {
      const sf = program.getSourceFile(file.path)
      const found = sf === undefined ? undefined : await seedCandidate(program, sf)
      return found === undefined ? [] : [found]
    })
  )[0]
  for (const file of files) {
    if (opts.signal?.aborted === true) break
    const sf = program.getSourceFile(file.path)
    if (sf === undefined || isNonReact(program, sf)) continue
    rememberSourcePath(sf, file.path)
    if (!entrySurface(sf, program)) continue
    if (targets && !targets.has(sf)) {
      const scope = await entryScope(program, sf)
      if (scope && ![...scope].some((dependency) => targets.has(dependency))) continue
    }
    const component = (await entryCandidate(sf, program)) ?? fallback
    if (component === undefined) continue
    const rt = runtimeFor(program, component, opts)
    const state = createState()
    state.events = []
    state.work = { remaining: opts.maxStateCells ?? 1_000_000, signal: opts.signal }
    try {
      const projection = await sliceModule(rt, sf, await findComponents(program, sf), true)
      for (const loaded of await initializeModule(rt, state, sf, projection)) {
        if (loaded.kind !== "done") {
          incomplete.push({ entry: sf, rt, state: loaded.state, reason: "Module setup did not complete." })
          continue
        }
        for (const call of calls(loaded.state.events)) {
          const target = apiName(call.target)
          const isClientMount = target === "host:mount" || target === "host:hydrateRoot"
          const isServerMount = target?.startsWith("host:renderTo") === true
          if (!isClientMount && !isServerMount) continue
          const raw = call.args[target === "host:hydrateRoot" ? 1 : 0]
          const element = raw === undefined ? undefined : concrete(raw)
          const closure = element?.kind === "jsx" ? elementComponent(element) : undefined
          if (element?.kind !== "jsx" || closure === undefined) {
            incomplete.push({ entry: sf, rt, state: loaded.state, reason: "The host render entry has no resolved root component." })
            continue
          }
          const s = fork(loaded.state)
          const server = isServerMount || target === "host:hydrateRoot"
          const mounted = { ...rt, component: asComponent(closure, element.tag) }
          explicit.push({
            entry: sf,
            renderer: isServerMount ? "server" : target === "host:hydrateRoot" ? "hydrate" : "client",
            rt: mounted,
            state: s,
            closure,
            element,
            input: [childrenProps(s, element)],
            server,
          })
        }
        for (const comp of await exportedComponents(program, sf)) {
          const root = await exportedRoot(rt, fork(loaded.state), comp, opts.renderEnvironment === "server" || opts.renderEnvironment === "both")
          if (root !== undefined) {
            roots.push({ ...root, entry: sf })
          }
        }
        for (const wrapper of await exportedRenderBindings(rt, loaded.state, sf))
          if (!roots.some((prior) => prior.wrapper?.wrapper === wrapper.wrapper?.wrapper)) {
            roots.push({ ...wrapper, entry: sf, server: opts.renderEnvironment === "server" || opts.renderEnvironment === "both" })
          }
      }
    } catch (err) {
      if (!(err instanceof ReactExplorationLimit)) throw err
      incomplete.push({ entry: sf, rt, state, reason: err.message })
    }
  }
  const selected = await renderEntries(program, explicit, roots)
  const paths: TreePath[] = []
  for (const root of selected) {
    const entry = root.entry ?? root.rt.component.fn.getSourceFile()
    if (opts.signal?.aborted === true) {
      incomplete.push({ entry, phase: "tree", rt: root.rt, state: root.state, reason: "React tree verification was cancelled." })
      break
    }
    let candidates
    root.state.work = { remaining: opts.maxStateCells ?? 1_000_000, signal: opts.signal }
    try {
      candidates = await buildPath(root)
    } catch (err) {
      if (!(err instanceof ReactExplorationLimit)) throw err
      incomplete.push({ entry, phase: "tree", rt: root.rt, state: root.state, reason: err.message })
      continue
    }
    if (candidates.length >= TREE_PATH_LIMIT)
      incomplete.push({ entry, phase: "tree", renderLimit: true, rt: root.rt, state: root.state, reason: `React tree reached ${TREE_PATH_LIMIT} render paths.` })
    for (const outcome of candidates.slice(0, TREE_PATH_LIMIT)) {
      if (outcome.kind === "done") paths.push({ ...outcome.value, state: outcome.state, root: root.rt, server: root.server })
      else incomplete.push({ entry, phase: "tree", rt: root.rt, state: outcome.state, reason: "The root render did not return a complete tree." })
    }
  }
  const nested = new Set(paths.flatMap((path) => path.fibers.slice(1).map((fiber) => fiber.closure.node)))
  const entries = selected.filter((root) => root.renderer !== undefined || !nested.has(root.closure.node))
  if (entries.length === 0) return { roots: selected, paths, incomplete, program }
  const active = new Set(entries.map((root) => root.rt))
  return {
    roots: entries,
    paths: paths.filter((path) => active.has(path.root)),
    incomplete: incomplete.filter((row) => active.has(row.rt) || !selected.some((root) => row.rt === root.rt)),
    program,
  }
}

const treeCache = new WeakMap<ReactTreeDeepOptions, WeakMap<readonly ReactTreeSourceFile[], Promise<SourceTree | undefined>>>()

export const sharedSourceTree = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions): Promise<SourceTree | undefined> => {
  let byFiles = treeCache.get(opts)
  if (byFiles === undefined) {
    byFiles = new WeakMap()
    treeCache.set(opts, byFiles)
  }
  const known = byFiles.get(files)
  if (known !== undefined) return known
  const result = sourceTree(files, opts)
  byFiles.set(files, result)
  return result
}

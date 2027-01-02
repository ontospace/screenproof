import { flatMapAsync, mapAsync } from "../lang/ts/async"
import type * as ts from "../lang/ts"
import { readSymbol, resolveIdentifier } from "./i18n-binding"
import { invokeExternalClosure } from "./i18n-flow"
import { fork, hasKind, markOpen, scalar, type Closure, type Context, type Env, type State, type Value } from "./i18n-model"

interface Entry {
  readonly callee: Closure
  readonly receiver?: Value
}

const exportValues = async (ctx: Context, state: State, legacy: boolean, external: boolean): Promise<Value[]> => {
  const { program } = ctx.execution
  const file = ctx.env.module
  const source = await program.checker.getSymbolAtLocation(file)
  const symbols = source ? [...(await program.checker.getExportsOfModule(source))] : []
  if (!external || legacy) {
    for (const statement of file.statements) {
      if (!program.ts.isFunctionDeclaration(statement) || !statement.name) continue
      const symbol = await resolveIdentifier(ctx, statement.name)
      if (symbol && !symbols.includes(symbol)) symbols.push(symbol)
    }
  }
  return await mapAsync(symbols, async (symbol) => await readSymbol(ctx, state, symbol))
}

const publicEntries = (state: State, values: readonly Value[], inheritedSeen = new Set<Value | number>()): Entry[] => {
  const entries: Entry[] = []
  const seen = new Set(inheritedSeen)
  const visit = (value: Value, receiver?: Value): void => {
    if (hasKind(value, "closure")) {
      if (seen.has(value)) return
      seen.add(value)
      entries.push({ callee: value, ...(receiver ? { receiver } : {}) })
    } else if (hasKind(value, "ref")) {
      if (seen.has(value.id)) return
      seen.add(value.id)
      for (const item of state.heap.get(value.id)?.fields.values() ?? []) visit(item, value)
    }
  }
  for (const value of values) visit(value)
  return entries
}

const persistentKey = (state: State, envs: Iterable<Env>, returned: readonly Entry[]): string => {
  const cellNumbers = new Map<number, number>()
  const objectNumbers = new Map<number, number>()
  const instanceNumbers = new Map<number, number>()
  const environmentNumbers = new Map<Env, number>()
  const cells: unknown[] = []
  const objects: unknown[] = []
  const instances: unknown[] = []
  const environments: unknown[] = []
  const constraints = new Map<string, unknown>()

  const numberInstance = (id: number): number => {
    const existing = instanceNumbers.get(id)
    if (existing !== undefined) return existing
    const index = instances.length
    instanceNumbers.set(id, index)
    instances.push(null)
    instances[index] = state.configurations.has(id) ? valueOf(state.configurations.get(id)) : null
    return index
  }
  const valueOf = (value: Value): unknown => {
    if (scalar(value)) return [typeof value, typeof value === "number" && Object.is(value, -0) ? "-0" : String(value)]
    if (hasKind(value, "ref")) {
      const existing = objectNumbers.get(value.id)
      if (existing !== undefined) return ["ref", existing]
      const index = objects.length
      objectNumbers.set(value.id, index)
      objects.push(null)
      const data = state.heap.get(value.id)
      if (data) objects[index] = [data.length, data.open, data.frozen, data.collection?.values.map(valueOf), [...data.fields].map(([key, field]) => [key, valueOf(field)])]
      return ["ref", index]
    }
    if (hasKind(value, "closure")) {
      return ["closure", value.declaration.getSourceFile().fileName, value.declaration.pos, includeEnv(value.env), valueOf(value.thisValue)]
    }
    if (hasKind(value, "module")) return ["module", value.symbol.getName()]
    if (hasKind(value, "promise")) return ["promise", value.rejected, valueOf(value.value)]
    if (hasKind(value, "native")) return ["native", value.name, valueOf(value.receiver)]
    if ((hasKind(value, "translator") || hasKind(value, "adapter")) && value.instance !== undefined) return { ...value, instance: numberInstance(value.instance) }
    if (hasKind(value, "string")) {
      for (const part of value.parts) {
        if (typeof part !== "string") {
          const constraint = state.constraints.get(part.input)
          constraints.set(part.input, constraint ? [constraint.fixed, [...constraint.excludes].sort()] : null)
        }
      }
    }
    return value
  }
  const includeEnv = (env: Env): number => {
    const existing = environmentNumbers.get(env)
    if (existing !== undefined) return existing
    const index = environments.length
    environmentNumbers.set(env, index)
    environments.push(null)
    const parent = env.parent ? includeEnv(env.parent) : undefined
    const bindings: [string, number][] = []
    for (const [symbol, cell] of env.cells) {
      if (!state.cells.has(cell)) continue
      let label = cellNumbers.get(cell)
      if (label === undefined) {
        label = cells.length
        cellNumbers.set(cell, label)
        cells.push(null)
        cells[label] = valueOf(state.cells.get(cell))
      }
      const declaration = symbol.valueDeclaration ?? symbol.declarations?.[0]
      bindings.push([`${symbol.getName()}:${declaration?.pos ?? ""}`, label])
    }
    environments[index] = [env.module.fileName, parent, bindings]
    return index
  }
  numberInstance(0)
  const roots = [...envs].map(includeEnv)
  const retained = returned.map((entry) => [valueOf(entry.callee), valueOf(entry.receiver)])
  return JSON.stringify([roots, cells, environments, objects, [...constraints], retained, instances, state.provisional])
}

/**
 * A public entry can run after another public entry changes module or escaped
 * closure state. Explore that reachable projection to a fixed point.
 */
export const exploreI18nEntries = async (
  ctx: Context,
  initial: State,
  root: ts.SourceFile,
  initialized: readonly ts.SourceFile[],
  isExternal: (file: ts.SourceFile) => boolean
): Promise<void> => {
  const scope = initialized.map((file) => ctx.execution.modules.get(file)!)
  const states: { state: State; returned: readonly Entry[] }[] = [{ state: initial, returned: [] }]
  const marked = new Set([JSON.stringify([persistentKey(initial, scope, []), initial.guards])])
  const maxStates = ctx.execution.maxPaths
  for (let next = 0; next < states.length && !ctx.execution.exhausted; next++) {
    const { state, returned } = states[next]!
    const exports = await flatMapAsync(scope, async (env) => await exportValues({ ...ctx, env }, state, ctx.execution.legacy, isExternal(env.module)))
    const actions = [...publicEntries(state, exports), ...returned]
    const startKey = persistentKey(state, scope, returned)
    for (const action of actions) {
      const paths = await invokeExternalClosure(ctx, fork(state), action.callee, action.receiver)
      for (const path of paths) {
        const additions = path.thrown ? [] : publicEntries(path.state, [path.value], new Set(actions.map((entry) => entry.callee)))
        const entries = additions.length ? [...returned, ...additions] : returned
        const storeKey = persistentKey(path.state, scope, entries)
        if (storeKey === startKey) continue
        const key = JSON.stringify([storeKey, path.state.guards])
        if (marked.has(key)) continue
        if (marked.size >= maxStates) {
          markOpen(ctx, root, `Public translation entry state search exceeded ${maxStates} states.`)
          continue
        }
        marked.add(key)
        states.push({ state: path.state, returned: entries })
      }
    }
  }
}

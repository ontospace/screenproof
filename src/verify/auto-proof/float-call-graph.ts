// Cache immutable syntax and checker binding results per program. Recompute
// graph reachability, store aliases and all obligations for every entry.
import { forEachChildAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression, type TsNode, type TsSourceFile } from "../ast-utils"
import { callbackFlow, type Dispatches } from "./float-callback-origin"
import { assignedCells } from "./float-loop-bindings"
import { isSymbolGlobal } from "./float-symbols"
import type { FloatModel, Fn } from "./float-model"
import type { DataflowProgram } from "../ts-dataflow"
export interface RecGroup {
  readonly functions: readonly Fn[]
  readonly calls: readonly { readonly from: Fn; readonly to: Fn; readonly call: import("../../lang/ts").CallExpression }[]
}

const definitionOf = async (p: DataflowProgram, expr: TsExpression, visited = new Set<TsNode>()): Promise<Fn | undefined> => {
  const { ts } = p
  const e = unwrapExpr(ts, expr)
  if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return e
  if (!ts.isIdentifier(e) && !ts.isPropertyAccessExpression(e)) return undefined
  const sym = await p.symbolOf(ts.isPropertyAccessExpression(e) ? e.name : e)
  const d = sym?.valueDeclaration
  if (d === undefined || visited.has(d)) return undefined
  visited.add(d)
  if (ts.isFunctionDeclaration(d) || ts.isMethodDeclaration(d)) return d.body !== undefined ? d : undefined
  if (ts.isVariableDeclaration(d) && ts.isVariableDeclarationList(d.parent) && (d.parent.flags & ts.NodeFlags.Const) !== 0 && d.initializer !== undefined) {
    return await definitionOf(p, d.initializer, visited)
  }
  if (ts.isExportAssignment(d)) return await definitionOf(p, d.expression, visited)
  if (ts.isPropertyAssignment(d)) return await definitionOf(p, d.initializer, visited)
  return undefined
}

const scanFile = async (m: FloatModel, sf: TsSourceFile) => {
  const { ts } = m
  const roots: Fn[] = []
  const all: Fn[] = []
  let symbolGlobal: import("../../lang/ts").Identifier | undefined
  const visit = async (n: TsNode, depth: number, inClass = false): Promise<void> => {
    if (symbolGlobal === undefined && ts.isIdentifier(n) && (await isSymbolGlobal(m, n))) symbolGlobal = n
    if (
      (ts.isFunctionDeclaration(n) ||
        ts.isFunctionExpression(n) ||
        ts.isArrowFunction(n) ||
        ts.isMethodDeclaration(n) ||
        ts.isConstructorDeclaration(n) ||
        ts.isGetAccessorDeclaration(n) ||
        ts.isSetAccessorDeclaration(n)) &&
      n.body !== undefined
    ) {
      all.push(n)
      if (depth === 0 && !inClass) roots.push(n)
      await forEachChildAsync(n, async (c) => await visit(c, depth + 1, inClass))
    } else await forEachChildAsync(n, async (c) => await visit(c, depth, inClass || ts.isClassLike(n)))
  }
  await visit(sf, 0)
  return { roots, all, symbolGlobal }
}

type CallSite = RecGroup["calls"][number]
interface LinkCache {
  files: WeakMap<TsSourceFile, Awaited<ReturnType<typeof scanFile>>>
  functions: WeakMap<Fn, { indirect: CallSite["call"][]; calls: CallSite[]; callbacks: Fn[]; writes: ReadonlySet<string> }>
}
const programs = new WeakMap<DataflowProgram, LinkCache>()
const links = (prog: DataflowProgram): LinkCache => {
  const cache = programs.get(prog)
  if (cache) return cache
  const built: LinkCache = { files: new WeakMap(), functions: new WeakMap() }
  programs.set(prog, built)
  return built
}

export const functionsIn = async (m: FloatModel, files: readonly TsSourceFile[]) => {
  const cache = links(m.prog).files
  const roots: Fn[] = []
  const all: Fn[] = []
  let symbolGlobal: import("../../lang/ts").Identifier | undefined
  for (const sf of files) {
    const info = cache.get(sf) ?? (await scanFile(m, sf))
    cache.set(sf, info)
    for (const root of info.roots) roots.push(root)
    for (const fn of info.all) all.push(fn)
    symbolGlobal ??= info.symbolGlobal
  }
  return { roots, all, symbolGlobal }
}

export const callGraph = async (m: FloatModel, fns: readonly Fn[]): Promise<RecGroup[]> => {
  const { ts } = m
  const known = new Set(fns)
  const cache = links(m.prog).functions
  const sites = new Map<Fn, CallSite[]>()
  const order = new Map<Fn, number>()
  for (const fn of fns) {
    order.set(fn, order.size)
    let info = cache.get(fn)
    if (!info) {
      const calls: CallSite[] = []
      const callbacks: Fn[] = []
      const indirect: CallSite["call"][] = []
      const scan = async (n: TsNode): Promise<void> => {
        if (ts.isFunctionLike(n)) {
          if (ts.isFunctionExpression(n) || ts.isArrowFunction(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)) callbacks.push(n)
          return
        }
        if (ts.isCallExpression(n)) {
          const target = await definitionOf(m.prog, n.expression)
          if (target !== undefined) calls.push({ from: fn, to: target, call: n })
          else if (ts.isIdentifier(n.expression)) indirect.push(n)
        }
        await forEachChildAsync(n, scan)
      }
      if (fn.body) await scan(fn.body)
      info = { calls, callbacks, indirect, writes: fn.body ? await assignedCells(m, fn.body) : new Set<string>() }
      cache.set(fn, info)
    }
    const local = info.calls.filter((site) => known.has(site.to))
    sites.set(fn, local)
    if (info.callbacks.length) {
      m.callbacks.set(fn, info.callbacks)
      for (const callback of info.callbacks) m.enclosing.set(callback, fn)
    }
    m.callEdges.set(fn, new Set(local.map((site) => site.to)))
    if (fn.body) m.writes.set(fn, info.writes)
  }
  let index = 0
  const visited = new Map<Fn, number>()
  const low = new Map<Fn, number>()
  const stack: Fn[] = []
  const active = new Set<Fn>()
  const groups: RecGroup[] = []
  const connect = (fn: Fn): void => {
    visited.set(fn, index)
    low.set(fn, index++)
    stack.push(fn)
    active.add(fn)
    for (const to of m.callEdges.get(fn) ?? []) {
      if (!visited.has(to)) {
        connect(to)
        low.set(fn, Math.min(low.get(fn)!, low.get(to)!))
      } else if (active.has(to)) low.set(fn, Math.min(low.get(fn)!, visited.get(to)!))
    }
    if (low.get(fn) !== visited.get(fn)) return
    const group = new Set<Fn>()
    for (let part = stack.pop(); part !== undefined; part = stack.pop()) {
      active.delete(part)
      group.add(part)
      if (part === fn) break
    }
    // Inspect each caller once instead of rescanning every edge per SCC.
    const calls = [...group].sort((a, b) => order.get(a)! - order.get(b)!).flatMap((f) => sites.get(f)!.filter((site) => group.has(site.to)))
    if (calls.length > 0) groups.push({ functions: [...group], calls })
  }
  for (const fn of fns) if (!visited.has(fn)) connect(fn)
  return groups
}

export const callbackBindings = async (m: FloatModel, files: ReadonlyMap<TsSourceFile, string>) => {
  const cache = links(m.prog).functions
  const writes = new Set([...m.writes.values()].flatMap((s) => [...s]))
  const checked: Dispatches = { bounds: [], edges: [] }
  for (const fn of m.callEdges.keys()) {
    if (m.opts.signal?.aborted) break
    if (!files.has(fn.getSourceFile())) continue
    await callbackFlow(m, fn, cache.get(fn)?.indirect ?? [], writes, checked)
  }
  return checked
}

import { forEachChildAsync } from "../../lang/ts/async"
import type { TsNode, TsSourceFile } from "../ast-utils"
import { classRefGraph } from "./float-class-graph"
import { linkedClassValue, moduleClassValues, moduleNamespace, namespaceExportValues } from "./float-class-exports"
import { symbolCell, type FloatModel, type FlowState, type Value } from "./float-model"

type Location = string | number

/** Two public entries can interfere through a live binding, through
 * aliased storage, or by passing control back into a selected file.
 * Project only independent histories. Initialization, explicit calls
 * and objects returned by entries still execute on the full store. */
export const independentClasses = async (m: FloatModel, s: FlowState, files: ReadonlySet<TsSourceFile>, graph: readonly TsSourceFile[]): Promise<ReadonlySet<number>> => {
  const { ts, prog } = m
  const independent = new Set<number>()
  if (graph.length === files.size) return independent
  const roots = new Map<number, Value>()
  const selected: Value[] = []
  for (const sf of graph) {
    for (const v of await moduleClassValues(m, s, sf)) {
      if (files.has(sf)) selected.push(v)
      else if (v.kind === "ref") roots.set(v.id, v)
    }
  }
  if (!roots.size) return independent
  const cells = s.cells.snapshot()
  const written = new Set([...m.writes.values()].flatMap((keys) => [...keys]))
  const footprint = async (code: readonly TsNode[], values: readonly Value[]) => {
    const seen = new Set<TsNode>()
    const touching = new Set<Location>()
    const todo = [...code]
    const pending = [...values]
    const scan = async (n: TsNode): Promise<void> => {
      if (seen.has(n) || ts.isImportDeclaration(n) || (ts.isTypeNode(n) && (!ts.isExpressionWithTypeArguments(n) || ts.isPartOfTypeNode(n)))) return
      seen.add(n)
      if (files.has(n.getSourceFile())) touching.add("entry")
      if (ts.isIdentifier(n)) {
        const key = await symbolCell(m, n)
        if (key && written.has(key) && cells.has(key)) touching.add(key)
        const v = (key ? (cells.get(key) ?? m.moduleCells.get(key)) : undefined) ?? (await moduleNamespace(m, s, n)) ?? (await linkedClassValue(m, s, n))
        if (v?.kind === "fn" || v?.kind === "ref") pending.push(v)
        const decl = (await prog.symbolOf(n))?.valueDeclaration
        if (decl && (ts.isFunctionLike(decl) || ts.isClassLike(decl))) todo.push(decl)
      }
      await forEachChildAsync(n, scan)
    }
    while (todo.length || pending.length) {
      while (todo.length) await scan(todo.pop()!)
      const ids = await classRefGraph(s, pending.splice(0), async (fn) => {
        todo.push(fn)
        return []
      })
      for (const id of ids) {
        if (touching.has(id)) continue
        touching.add(id)
        const obj = s.heap.get(id)
        if (obj?.classObject) todo.push(obj.classObject.definition.node)
        if (obj?.getters) for (const getter of obj.getters.values()) todo.push(getter)
        if (obj?.namespace) {
          pending.push(...(await namespaceExportValues(m, s, obj.namespace)))
          for (const d of obj.namespace.declarations ?? []) todo.push(d)
        }
      }
    }
    return touching
  }
  const reachable = await footprint([...files], selected)
  const index = new Map<Location, number[]>()
  const effects = new Map<number, Set<Location>>()
  for (const [id, root] of roots) {
    const slots = await footprint([], [root])
    effects.set(id, slots)
    for (const slot of slots) {
      const writers = index.get(slot) ?? []
      writers.push(id)
      index.set(slot, writers)
    }
    independent.add(id)
  }
  // Grow the connected component, including indirect communication
  // through a second class or an object stored under another name.
  for (const key of reachable) {
    for (const id of index.get(key) ?? []) {
      if (independent.delete(id)) for (const slot of effects.get(id)!) reachable.add(slot)
    }
  }
  return independent
}

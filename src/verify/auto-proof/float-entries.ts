// Recover the boundary of an ES module from symbol use, not spelling.
// A private function with only direct callers receives its actual argument
// partitions in the caller's heap. Escape, alias or cycle keeps an independent
// entry. Missing call coverage retains a universal fallback without treating
// a hypothetical external invocation as a concrete counterexample.
import { forEachChildAsync, mapAsync } from "../../lang/ts/async"
import type { CallExpression, Identifier, Symbol as TsSymbol } from "../../lang/ts"
import type { TsNode, TsSourceFile } from "../ast-utils"
import type { CallNode, FloatModel, Fn } from "./float-model"

type Caller = { readonly fn: Fn | undefined; readonly site: CallExpression }
type Calls = ReadonlyMap<Fn, readonly Caller[]>

const localCalls = async (m: FloatModel, file: TsSourceFile, roots: readonly Fn[]): Promise<Calls> => {
  const { ts, prog } = m
  const module = await prog.checker.getSymbolAtLocation(file)
  if (!module || !ts.isExternalModule(file)) return new Map()
  const visible = new Set(await mapAsync(await prog.checker.getExportsOfModule(module), async (s) => (s.flags & ts.SymbolFlags.Alias ? await prog.checker.getAliasedSymbol(s) : s)))
  const candidates = new Map<TsSymbol, { fn: Fn; name: Identifier; sites: Caller[] }>()
  for (const fn of roots) {
    const decl = fn.parent
    const name =
      ts.isFunctionDeclaration(fn) && fn.parent === file
        ? fn.name
        : ts.isVariableDeclaration(decl) &&
            decl.initializer === fn &&
            ts.isIdentifier(decl.name) &&
            ts.isVariableDeclarationList(decl.parent) &&
            decl.parent.flags & ts.NodeFlags.Const &&
            ts.isVariableStatement(decl.parent.parent) &&
            decl.parent.parent.parent === file
          ? decl.name
          : undefined
    if (!name) continue
    const sym = await prog.symbolOf(name)
    if (sym && !visible.has(sym) && sym.declarations?.length === 1) candidates.set(sym, { fn, name, sites: [] })
  }
  if (!candidates.size) return new Map()
  const names = new Set([...candidates.values()].map((c) => c.name.text))
  const walk = async (node: TsNode, owner?: Fn): Promise<void> => {
    if (!candidates.size || ts.isTypeNode(node)) return
    if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && node.expression.text === "eval") {
      // Direct eval may obtain any lexical binding.
      candidates.clear()
      return
    }
    if (ts.isIdentifier(node) && names.has(node.text)) {
      const parent = node.parent
      const symbol = ts.isShorthandPropertyAssignment(parent) ? await prog.checker.getShorthandAssignmentValueSymbol(parent) : await prog.symbolOf(node)
      const entry = symbol && candidates.get(symbol)
      if (entry && node !== entry.name) {
        if (ts.isCallExpression(parent) && parent.expression === node) entry.sites.push({ fn: owner, site: parent })
        else candidates.delete(symbol)
      }
    }
    const next = ts.isFunctionLike(node) ? (node as Fn) : owner
    await forEachChildAsync(node, async (child) => await walk(child, next))
  }
  await walk(file)
  return new Map([...candidates.values()].filter((c) => c.sites.length).map((c) => [c.fn, c.sites]))
}

const callsByFile = new WeakMap<FloatModel["prog"], WeakMap<TsSourceFile, Calls>>()

export const entryPlan = async (m: FloatModel, files: ReadonlySet<TsSourceFile>, roots: readonly Fn[], cyclic: ReadonlyMap<Fn, unknown>) => {
  const cache = callsByFile.get(m.prog) ?? new WeakMap<TsSourceFile, Calls>()
  callsByFile.set(m.prog, cache)
  const callers = new Map<Fn, readonly Caller[]>()
  for (const file of files) {
    const calls =
      cache.get(file) ??
      (await localCalls(
        m,
        file,
        roots.filter((fn) => fn.getSourceFile() === file)
      ))
    cache.set(file, calls)
    for (const [fn, sites] of calls) if (!cyclic.has(fn)) callers.set(fn, sites)
  }
  const order: Fn[] = []
  const visiting = new Set<Fn>()
  const rootSet = new Set(roots)
  const add = (fn: Fn) => {
    if (visiting.has(fn) || !rootSet.has(fn)) return
    visiting.add(fn)
    for (const site of callers.get(fn) ?? []) if (site.fn) add(site.fn)
    order.push(fn)
  }
  for (const root of roots) add(root)
  const entered = new Map<CallNode, Fn>()
  return {
    order,
    privateCalls: callers,
    enter: (site: CallNode, fn: Fn) => {
      if (callers.has(fn)) entered.set(site, fn)
    },
    begin: () => {
      entered.clear()
      const complete = new Set<Fn>()
      return {
        finish: (fn: Fn) => complete.add(fn),
        covered: (fn: Fn) => callers.get(fn)?.every(({ fn: parent, site }) => parent && complete.has(parent) && entered.get(site) === fn && !m.incompleteSites.has(site)),
      }
    },
  }
}

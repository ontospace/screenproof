// Backwards slice of a React entry through TypeScript value declarations.
// ES imports still initialize in source order. Include module statements that
// can mutate a reachable binding, including calls through aliases. A circular
// import can introduce a new dependency, so the work list runs to a fixed point.
import { forEachChildAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { TsNode, TsSourceFile, TsStatement } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import { sourceModule } from "./imports"
import type { Runtime, Component } from "./model"

export interface ModuleSlice {
  readonly active: ReadonlyMap<TsSourceFile, readonly TsStatement[]>
  readonly edges: ReadonlyMap<TsSourceFile, readonly TsSourceFile[]>
}
interface Index {
  readonly owner: WeakMap<TsNode, TsStatement | null>
  readonly leaf: WeakMap<TsNode, ReadonlySet<TsStatement>>
  readonly reads: WeakMap<TsNode, ReadonlySet<TsStatement>>
  readonly consumers: WeakMap<TsSourceFile, Map<TsStatement, Set<TsStatement>>>
  readonly edges: WeakMap<TsSourceFile, TsSourceFile[]>
}
const indexes = new WeakMap<DataflowProgram, Index>()
const forProgram = (p: DataflowProgram): Index => {
  const found = indexes.get(p)
  if (found) return found
  const i: Index = { leaf: new WeakMap(), owner: new WeakMap(), reads: new WeakMap(), consumers: new WeakMap(), edges: new WeakMap() }
  indexes.set(p, i)
  return i
}
const enclosing = (p: DataflowProgram, i: Index, n: TsNode): TsStatement | undefined => {
  if (i.owner.has(n)) return i.owner.get(n) ?? undefined
  let parent = n
  while (parent.parent && !p.ts.isSourceFile(parent.parent)) parent = parent.parent
  const stmt = p.ts.isStatement(parent) && !parent.getSourceFile().isDeclarationFile ? parent : undefined
  i.owner.set(n, stmt ?? null)
  return stmt
}
const references = async (p: DataflowProgram, i: Index, n: TsNode, leaf = false) => {
  const bucket = leaf ? i.leaf : i.reads
  const prior = bucket.get(n)
  if (prior) return prior
  const refs = new Set<TsStatement>()
  const { ts, checker } = p
  const visit = async (node: TsNode): Promise<void> => {
    if (ts.isTypeNode(node) || ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) return
    // The dynamic module still executes on demand. Its reads have to be
    // live now if a statically loaded module is shared with that import.
    if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword) {
      const spec = node.arguments[0]
      if (spec && ts.isStringLiteralLike(spec)) {
        const source = sourceModule(p, node.getSourceFile().fileName, spec.text)
        if (source) for (const stmt of source.statements) refs.add(stmt)
      }
    }
    if (ts.isIdentifier(node)) {
      const parent = node.parent
      if ((ts.isPropertyAssignment(parent) || ts.isMethodDeclaration(parent)) && parent.name === node) return
      // JSX attribute names and type members do not introduce lexical reads.
      if (ts.isJsxAttribute(parent) && parent.name === node) return
      if (leaf && (ts.isJsxClosingElement(parent) || ts.isJsxSelfClosingElement(parent) || ts.isJsxOpeningElement(parent)) && parent.tagName === node) return
      const sym = ts.isShorthandPropertyAssignment(parent) && parent.name === node ? await checker.getShorthandAssignmentValueSymbol(parent) : await p.symbolOf(node)
      const d = sym?.valueDeclaration ?? sym?.declarations?.[0]
      if (
        d &&
        (ts.isVariableDeclaration(d) || ts.isFunctionDeclaration(d) || ts.isClassDeclaration(d) || ts.isEnumDeclaration(d) || ts.isBindingElement(d) || ts.isExportAssignment(d))
      ) {
        const target = enclosing(p, i, d)
        if (target && !ts.isImportDeclaration(target) && !ts.isInterfaceDeclaration(target) && !ts.isTypeAliasDeclaration(target)) refs.add(target)
      }
    }
    await forEachChildAsync(node, visit)
  }
  await visit(n)
  bucket.set(n, refs)
  return refs
}
const affected = async (p: DataflowProgram, i: Index, file: TsSourceFile) => {
  const prior = i.consumers.get(file)
  if (prior) return prior
  const { ts } = p
  const map = new Map<TsStatement, Set<TsStatement>>()
  const connect = (def: TsStatement, use: TsStatement) => {
    if (def === use) return
    let group = map.get(def)
    if (!group) {
      group = new Set()
      map.set(def, group)
    }
    group.add(use)
  }
  for (const stmt of file.statements) {
    if (ts.isFunctionDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isImportDeclaration(stmt) || ts.isExportDeclaration(stmt))
      continue
    const seen = new Set<TsNode>()
    const followed = new Set<TsNode>()
    const target = async (node: TsNode): Promise<void> => {
      if (followed.has(node)) return
      followed.add(node)
      if (ts.isTypeNode(node) || ts.isFunctionLike(node)) return
      if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
        await target(node.expression)
        return
      }
      if (ts.isIdentifier(node)) {
        const sym = ts.isShorthandPropertyAssignment(node.parent) ? await p.checker.getShorthandAssignmentValueSymbol(node.parent) : await p.symbolOf(node)
        const decl = sym?.valueDeclaration
        const def = decl ? enclosing(p, i, decl) : undefined
        if (def && ts.isVariableStatement(def)) connect(def, stmt)
        if (decl && ts.isVariableDeclaration(decl) && decl.initializer) await target(decl.initializer)
        if (decl && ts.isBindingElement(decl)) {
          let binding: TsNode = decl
          while (ts.isBindingElement(binding) || ts.isArrayBindingPattern(binding) || ts.isObjectBindingPattern(binding)) binding = binding.parent
          if (ts.isVariableDeclaration(binding) && binding.initializer) await target(binding.initializer)
        }
        return
      }
      await forEachChildAsync(node, target)
    }
    const visit = async (node: TsNode): Promise<void> => {
      if (seen.has(node) || ts.isTypeNode(node) || ts.isFunctionLike(node)) return
      seen.add(node)
      if (ts.isCallExpression(node) || ts.isNewExpression(node)) {
        const dest = node.expression
        if (ts.isPropertyAccessExpression(dest) || ts.isElementAccessExpression(dest)) await target(dest.expression)
        for (const x of node.arguments ?? []) await target(x)
        const fn = ts.isCallExpression(node) ? await p.resolveCalleeDecl(node) : undefined
        if (fn?.body) await visit(fn.body)
      }
      if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment)
        await target(node.left)
      if (
        ts.isPostfixUnaryExpression(node) ||
        (ts.isPrefixUnaryExpression(node) && (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken))
      )
        await target(node.operand)
      if (ts.isDeleteExpression(node)) await target(node.expression)
      await forEachChildAsync(node, visit)
    }
    await visit(stmt)
  }
  i.consumers.set(file, map)
  return map
}
const dependencies = async (p: DataflowProgram, i: Index, file: TsSourceFile) => {
  const prior = i.edges.get(file)
  if (prior) return prior
  const { ts } = p
  const into = new Set<TsSourceFile>()
  for (const stmt of file.statements) {
    if (!ts.isImportDeclaration(stmt) && !ts.isExportDeclaration(stmt)) continue
    if (!stmt.moduleSpecifier || (ts.isImportDeclaration(stmt) ? isTypeOnlyImport(stmt.importClause) : stmt.isTypeOnly)) continue
    const mod = await p.symbolOf(stmt.moduleSpecifier)
    const f = (mod?.valueDeclaration ?? mod?.declarations?.[0])?.getSourceFile()
    if (f && !f.isDeclarationFile) into.add(f)
  }
  const result = [...into]
  i.edges.set(file, result)
  return result
}

export const sliceModule = async (rt: Runtime, file: TsSourceFile, roots: readonly Component[], host = false): Promise<ModuleSlice> => {
  const p = rt.program
  const i = forProgram(p)
  const { ts } = p
  const pending: TsStatement[] = []
  const active = new Map<TsSourceFile, Set<TsStatement>>()
  const add = (stmt: TsStatement) => {
    const f = stmt.getSourceFile()
    let set = active.get(f)
    if (!set) {
      set = new Set()
      active.set(f, set)
    }
    if (set.has(stmt)) return
    set.add(stmt)
    pending.push(stmt)
  }
  // Traverse the import closure separately from the use slice. The top
  // level of a sibling module may write a live binding through an alias.
  const reverse = new Map<TsStatement, Set<TsStatement>>()
  const indexed = new Set<TsSourceFile>()
  const indexWrites = async (root: TsSourceFile) => {
    const todo = [root]
    while (todo.length) {
      const f = todo.pop()!
      if (indexed.has(f)) continue
      indexed.add(f)
      for (const [binding, writes] of await affected(p, i, f)) {
        if (binding.getSourceFile() === f) continue
        let group = reverse.get(binding)
        if (!group) {
          group = new Set()
          reverse.set(binding, group)
        }
        for (const stmt of writes) group.add(stmt)
      }
      todo.push(...(await dependencies(p, i, f)))
    }
  }
  await indexWrites(file)
  const sources = new Set<TsSourceFile>()
  const enlist = async (sf: TsSourceFile) => {
    if (sources.has(sf)) return
    sources.add(sf)
    // Exported actions may update an external store after React subscribes.
    // Preserve the defining statement even when no local caller refers to it.
    if (host) {
      const mod = await p.checker.getSymbolAtLocation(sf)
      for (const raw of mod ? await p.checker.getExportsOfModule(mod) : []) {
        const sym = (raw.flags & ts.SymbolFlags.Alias) !== 0 ? await p.checker.getAliasedSymbol(raw) : raw
        const decl = sym.valueDeclaration
        if (!decl || decl.getSourceFile().isDeclarationFile) continue
        if (ts.isFunctionDeclaration(decl) || (ts.isVariableDeclaration(decl) && (await (await p.checker.getTypeOfSymbolAtLocation(sym, decl)).getCallSignatures()).length > 0)) {
          const statement = enclosing(p, i, decl)
          if (statement) add(statement)
        }
      }
    }
    // Side-effect-only imports can publish registrations or mutate live state.
    for (const x of sf.statements) {
      if (!ts.isImportDeclaration(x) || x.importClause) continue
      const target = (await p.symbolOf(x.moduleSpecifier))?.valueDeclaration?.getSourceFile()
      if (target && !target.isDeclarationFile) {
        await enlist(target)
        for (const stmt of target.statements) add(stmt)
      }
    }
  }
  await enlist(file)
  for (const root of roots) {
    const stmt = enclosing(p, i, root.node)
    if (stmt && ts.isPropertyAssignment(root.node)) {
      for (const dep of await references(p, i, root.fn, !host)) if (dep !== stmt) add(dep)
    } else if (stmt) add(stmt)
  }
  if (host) {
    for (const stmt of file.statements) {
      if (ts.isExpressionStatement(stmt) || ts.isExportAssignment(stmt) || ts.isIfStatement(stmt) || ts.isBlock(stmt) || ts.isTryStatement(stmt)) add(stmt)
      if (ts.isVariableStatement(stmt) && stmt.declarationList.declarations.some((d) => d.initializer && ts.isCallExpression(d.initializer))) add(stmt)
    }
  }
  while (pending.length) {
    const next = pending.pop()!
    const f = next.getSourceFile()
    await enlist(f)
    for (const dep of await references(p, i, next, !host)) add(dep)
    for (const statement of (await affected(p, i, f)).get(next) ?? []) add(statement)
    for (const writer of reverse.get(next) ?? []) add(writer)
  }
  const edges = new Map<TsSourceFile, TsSourceFile[]>()
  const sorted = new Map<TsSourceFile, TsStatement[]>()
  const all = new Set([...sources, ...active.keys()])
  // A re-exporting barrel can stand between an import and its definition.
  // Traverse the graph until the next live module. Do not execute unrelated
  // exports in the barrel merely because the package exposes them.
  const reachable = async (f: TsSourceFile) => {
    const seen = new Set([f])
    const children: TsSourceFile[] = []
    const follow = async (sf: TsSourceFile) => {
      if (seen.has(sf)) return
      seen.add(sf)
      if (all.has(sf)) {
        children.push(sf)
        return
      }
      for (const dep of await dependencies(p, i, sf)) await follow(dep)
    }
    for (const dep of await dependencies(p, i, f)) await follow(dep)
    return children
  }
  for (const sf of all) {
    const list = active.get(sf)
    sorted.set(sf, list ? sf.statements.filter((n) => list.has(n)) : [])
    edges.set(sf, all.size === 1 ? [] : await reachable(sf))
  }
  return { active: sorted, edges }
}

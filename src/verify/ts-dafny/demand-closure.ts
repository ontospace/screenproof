// Demand-driven per-module import closure from contract-bearing declarations.
// Keeps full transitive resolution for every symbol, type, constant, and
// contract-referenced helper reachable from verified roots.
import { unwrapExpr, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { requireSpecifiers } from "./commonjs-exports"
import { parseContracts } from "./contracts"
import { collectFnEntries } from "./lower-stmt-decls"

const ALL_EXPORTS = "*"
const SPEC_KEYWORDS = new Set(["forall", "exists", "old", "true", "false", "null", "undefined", "result"])
const IDENT_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/

/** Map from module specifier to requested export names (`"*"` means every export). */
export type NeededImports = ReadonlyMap<string, ReadonlySet<string>>

const addSpecIdents = (text: string, out: Set<string>): void => {
  for (const chain of text.split(/[^A-Za-z0-9_$.]+/)) {
    const head = chain.split(".")[0]
    if (head && IDENT_RE.test(head) && !SPEC_KEYWORDS.has(head)) out.add(head)
  }
}

const collectNodeIdents = (ts: TsModule, node: TsNode, out: Set<string>): void => {
  if (ts.isIdentifier(node)) {
    out.add(node.text)
    return
  }
  if (ts.isPropertyAccessExpression(node)) {
    collectNodeIdents(ts, node.expression, out)
    return
  }
  if (node.kind === ts.SyntaxKind.QualifiedName) {
    collectNodeIdents(ts, (node as import("../../lang/ts").QualifiedName).left, out)
    return
  }
  if (ts.isPropertyAssignment(node)) {
    if (ts.isComputedPropertyName(node.name)) collectNodeIdents(ts, node.name.expression, out)
    collectNodeIdents(ts, node.initializer, out)
    return
  }
  if (node.kind === ts.SyntaxKind.PropertySignature || node.kind === ts.SyntaxKind.PropertyDeclaration) {
    const prop = node as import("../../lang/ts").PropertySignature
    if (ts.isComputedPropertyName(prop.name)) collectNodeIdents(ts, prop.name.expression, out)
    if (prop.type) collectNodeIdents(ts, prop.type, out)
    if ("initializer" in node && node.initializer) collectNodeIdents(ts, node.initializer as TsNode, out)
    return
  }
  if (node.kind === ts.SyntaxKind.MethodSignature || node.kind === ts.SyntaxKind.MethodDeclaration) {
    const meth = node as import("../../lang/ts").MethodDeclaration
    if (ts.isComputedPropertyName(meth.name)) collectNodeIdents(ts, meth.name.expression, out)
    for (const p of meth.parameters) collectNodeIdents(ts, p, out)
    if (meth.type) collectNodeIdents(ts, meth.type, out)
    if (meth.body) collectNodeIdents(ts, meth.body, out)
    return
  }
  if (ts.isParameter(node)) {
    if (node.type) collectNodeIdents(ts, node.type, out)
    if (node.initializer) collectNodeIdents(ts, node.initializer, out)
    return
  }
  if (ts.isVariableDeclaration(node)) {
    if (node.type) collectNodeIdents(ts, node.type, out)
    if (node.initializer) collectNodeIdents(ts, node.initializer, out)
    return
  }
  ts.forEachChild(node, (child) => collectNodeIdents(ts, child, out))
}

const collectNodeWrites = (ts: TsModule, node: TsNode, out: Set<string>): void => {
  if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
    const left = unwrapExpr(ts, node.left)
    if (ts.isIdentifier(left)) out.add(left.text)
  } else if (
    (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
    (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
  ) {
    const operand = unwrapExpr(ts, node.operand)
    if (ts.isIdentifier(operand)) out.add(operand.text)
  }
  ts.forEachChild(node, (child) => collectNodeWrites(ts, child, out))
}

const declNamesOf = (ts: TsModule, stmt: import("../../lang/ts").Statement): readonly string[] => {
  if (ts.isFunctionDeclaration(stmt) || ts.isClassDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isEnumDeclaration(stmt)) {
    return stmt.name ? [stmt.name.text] : []
  }
  if (ts.isVariableStatement(stmt)) {
    const names: string[] = []
    const visit = (name: import("../../lang/ts").BindingName): void => {
      if (ts.isIdentifier(name)) names.push(name.text)
      else if (ts.isObjectBindingPattern(name) || ts.isArrayBindingPattern(name)) {
        for (const el of name.elements) {
          if (ts.isBindingElement(el)) visit(el.name!)
        }
      }
    }
    for (const d of stmt.declarationList.declarations) visit(d.name)
    return names
  }
  return []
}

const hasExportModifier = (ts: TsModule, stmt: import("../../lang/ts").Statement): boolean => {
  const mods = (stmt as { modifiers?: readonly import("../../lang/ts").ModifierLike[] }).modifiers
  return mods?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false
}

const hasDefaultModifier = (ts: TsModule, stmt: import("../../lang/ts").Statement): boolean => {
  const mods = (stmt as { modifiers?: readonly import("../../lang/ts").ModifierLike[] }).modifiers
  return mods?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword) ?? false
}

const isMutableVarStmt = (ts: TsModule, stmt: import("../../lang/ts").Statement): boolean => ts.isVariableStatement(stmt) && (stmt.declarationList.flags & ts.NodeFlags.Const) === 0

interface ImportBinding {
  readonly specifier: string
  readonly imported: string
}

interface ExportEdge {
  readonly specifier: string
  readonly imported: string
}

const contractDirectiveKinds = new Set(["requires", "ensures", "may-throw", "throws-iff", "invariant", "decreases", "assert", "verify", "type", "ghost"])

const indexFile = (ts: TsModule, sf: TsSourceFile) => {
  const parsed = parseContracts(ts, sf)
  const localDecls = new Map<string, import("../../lang/ts").Statement[]>()
  const mutableNames = new Set<string>()
  const stmtWrites = new Map<import("../../lang/ts").Statement, Set<string>>()
  const imports = new Map<string, ImportBinding[]>()
  const namedExports = new Map<string, { readonly local?: string; readonly edge?: ExportEdge }>()
  const starExports: string[] = []
  const defaultExportStmts: import("../../lang/ts").Statement[] = []
  const requiredByStmt = new Map<import("../../lang/ts").Statement, string[]>()
  const hasRequires = requireSpecifiers(ts, sf).length > 0

  const addLocal = (name: string, stmt: import("../../lang/ts").Statement): void => {
    const list = localDecls.get(name)
    if (list) list.push(stmt)
    else localDecls.set(name, [stmt])
  }
  const addImport = (local: string, specifier: string, imported: string): void => {
    const list = imports.get(local)
    if (list) list.push({ specifier, imported })
    else imports.set(local, [{ specifier, imported }])
  }

  for (const stmt of sf.statements) {
    if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) {
      const spec = stmt.moduleSpecifier.text
      const clause = stmt.importClause
      if (!clause) continue
      if (clause.name) addImport(clause.name.text, spec, "default")
      const bindings = clause.namedBindings
      if (bindings) {
        if (ts.isNamespaceImport(bindings)) addImport(bindings.name.text, spec, ALL_EXPORTS)
        else if (ts.isNamedImports(bindings)) {
          for (const el of bindings.elements) addImport(el.name.text, spec, (el.propertyName ?? el.name).text)
        }
      }
      continue
    }
    if (ts.isExportDeclaration(stmt)) {
      const spec = stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier) ? stmt.moduleSpecifier.text : undefined
      if (!stmt.exportClause) {
        if (spec) starExports.push(spec)
      } else if (ts.isNamedExports(stmt.exportClause)) {
        for (const el of stmt.exportClause.elements) {
          const exported = el.name.text
          const local = (el.propertyName ?? el.name).text
          if (spec) namedExports.set(exported, { edge: { specifier: spec, imported: local } })
          else namedExports.set(exported, { local })
        }
      } else if (ts.isNamespaceExport(stmt.exportClause) && spec) {
        namedExports.set(stmt.exportClause.name.text, { edge: { specifier: spec, imported: ALL_EXPORTS } })
      }
      continue
    }
    if (ts.isExportAssignment(stmt)) {
      defaultExportStmts.push(stmt)
      continue
    }
    const names = declNamesOf(ts, stmt)
    const exported = hasExportModifier(ts, stmt)
    const isDefault = hasDefaultModifier(ts, stmt)
    const isMutable = isMutableVarStmt(ts, stmt)
    for (const name of names) {
      addLocal(name, stmt)
      if (isMutable) mutableNames.add(name)
      if (exported) namedExports.set(name, { local: name })
    }
    if (isDefault) defaultExportStmts.push(stmt)
    if (hasRequires && ts.isVariableStatement(stmt)) {
      const localReqs: string[] = []
      const findReq = (n: TsNode): void => {
        if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "require" && n.arguments.length === 1 && ts.isStringLiteral(n.arguments[0]!)) {
          localReqs.push(n.arguments[0]!.text)
        }
        ts.forEachChild(n, findReq)
      }
      findReq(stmt)
      if (localReqs.length > 0) requiredByStmt.set(stmt, localReqs)
    }
    const writes = new Set<string>()
    collectNodeWrites(ts, stmt, writes)
    if (writes.size > 0) stmtWrites.set(stmt, writes)
  }

  return { parsed, localDecls, mutableNames, stmtWrites, imports, namedExports, starExports, defaultExportStmts, requiredByStmt }
}

const collectBindingNames = (ts: TsModule, name: import("../../lang/ts").BindingName, out: Set<string>): void => {
  if (ts.isIdentifier(name)) out.add(name.text)
  else if (ts.isObjectBindingPattern(name) || ts.isArrayBindingPattern(name)) {
    for (const el of name.elements) {
      if (ts.isBindingElement(el) && el.name) collectBindingNames(ts, el.name, out)
    }
  }
}

const collectLocalShadows = (ts: TsModule, fn: import("../../lang/ts").FunctionLikeDeclaration, out: Set<string>): void => {
  for (const p of fn.parameters) collectBindingNames(ts, p.name, out)
  if (!fn.body || !ts.isBlock(fn.body)) return
  const visit = (node: TsNode): void => {
    if (ts.isArrowFunction(node) || ts.isFunctionExpression(node) || node.kind === ts.SyntaxKind.MethodDeclaration) return
    if (ts.isFunctionDeclaration(node)) {
      if (node.name) out.add(node.name.text)
      return
    }
    if (ts.isVariableDeclaration(node)) collectBindingNames(ts, node.name, out)
    ts.forEachChild(node, visit)
  }
  visit(fn.body)
}

const seedFromEntry = (ts: TsModule, sf: TsSourceFile, index: ReturnType<typeof indexFile>, neededNames: Set<string>): boolean => {
  const entries = collectFnEntries(ts, sf, index.parsed)
  let hasRoot = false
  for (const entry of entries) {
    const { fn, directives } = entry
    const hasBodyDir =
      fn.body !== undefined && index.parsed.directives.some((d) => d.pos >= fn.body!.getStart(sf) && d.pos < fn.body!.getEnd() && contractDirectiveKinds.has(d.kind))
    const isContractRoot = directives.some((d) => contractDirectiveKinds.has(d.kind)) || hasBodyDir
    if (!isContractRoot) continue
    hasRoot = true
    const shadows = new Set<string>()
    collectLocalShadows(ts, fn, shadows)
    const ids = new Set<string>()
    collectNodeIdents(ts, fn, ids)
    for (const id of ids) if (!shadows.has(id)) neededNames.add(id)
    // Contract directives and signature types sit outside the function body's lexical scope.
    const specIds = new Set<string>()
    for (const p of fn.parameters) if (p.type) collectNodeIdents(ts, p.type, specIds)
    if (fn.type) collectNodeIdents(ts, fn.type, specIds)
    for (const d of directives) addSpecIdents(d.expr, specIds)
    if (fn.body !== undefined) {
      for (const d of index.parsed.directives) {
        if (d.pos >= fn.body.getStart(sf) && d.pos < fn.body.getEnd()) addSpecIdents(d.expr, specIds)
      }
    }
    const paramShadows = new Set<string>()
    for (const p of fn.parameters) collectBindingNames(ts, p.name, paramShadows)
    for (const id of specIds) if (!paramShadows.has(id)) neededNames.add(id)
  }
  for (const d of index.parsed.directives) {
    if (d.kind === "declare-type") addSpecIdents(d.expr, neededNames)
  }
  return hasRoot
}

const computeImports = (ts: TsModule, sf: TsSourceFile, requestedExports: ReadonlySet<string> | undefined): NeededImports => {
  const index = indexFile(ts, sf)
  const needed = new Map<string, Set<string>>()
  const request = (spec: string, exported: string): void => {
    const set = needed.get(spec)
    if (set) {
      if (!set.has(ALL_EXPORTS)) {
        if (exported === ALL_EXPORTS) {
          set.clear()
          set.add(ALL_EXPORTS)
        } else set.add(exported)
      }
    } else needed.set(spec, new Set([exported]))
  }

  const neededNames = new Set<string>()
  const neededStmts = new Set<import("../../lang/ts").Statement>()

  if (requestedExports === undefined) {
    if (!seedFromEntry(ts, sf, index, neededNames)) return needed
  } else if (requestedExports.has(ALL_EXPORTS)) {
    for (const stmt of sf.statements) {
      if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier)) request(stmt.moduleSpecifier.text, ALL_EXPORTS)
      else if (ts.isExportDeclaration(stmt) && stmt.moduleSpecifier && ts.isStringLiteral(stmt.moduleSpecifier)) request(stmt.moduleSpecifier.text, ALL_EXPORTS)
    }
    for (const spec of requireSpecifiers(ts, sf)) request(spec, ALL_EXPORTS)
    return needed
  } else {
    for (const exp of requestedExports) {
      const target = index.namedExports.get(exp)
      if (target?.local) neededNames.add(target.local)
      else if (target?.edge) request(target.edge.specifier, target.edge.imported)
      else if (exp === "default") {
        for (const stmt of index.defaultExportStmts) neededStmts.add(stmt)
      } else {
        for (const star of index.starExports) request(star, exp)
      }
    }
  }

  const visitedStmts = new Set<import("../../lang/ts").Statement>()
  const visitedNames = new Set<string>()
  const queueStmts = [...neededStmts]
  const queueNames = [...neededNames]
  const mutableQueued = new Set<string>()

  const enqueueStmt = (stmt: import("../../lang/ts").Statement): void => {
    if (visitedStmts.has(stmt)) return
    visitedStmts.add(stmt)
    const shadows = new Set<string>()
    if (ts.isFunctionDeclaration(stmt)) collectLocalShadows(ts, stmt, shadows)
    else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        const init = d.initializer ? unwrapExpr(ts, d.initializer) : undefined
        if (init && (ts.isArrowFunction(init) || ts.isFunctionExpression(init))) collectLocalShadows(ts, init, shadows)
      }
    }
    const ids = new Set<string>()
    collectNodeIdents(ts, stmt, ids)
    for (const d of index.parsed.directives) {
      if (d.pos >= stmt.getFullStart() && d.pos < stmt.getEnd()) addSpecIdents(d.expr, ids)
    }
    for (const id of ids) {
      if (!shadows.has(id) && !visitedNames.has(id)) queueNames.push(id)
    }
    for (const req of index.requiredByStmt.get(stmt) ?? []) request(req, ALL_EXPORTS)
  }

  while (queueStmts.length > 0 || queueNames.length > 0) {
    while (queueStmts.length > 0) enqueueStmt(queueStmts.pop()!)
    while (queueNames.length > 0) {
      const name = queueNames.pop()!
      if (visitedNames.has(name)) continue
      visitedNames.add(name)
      for (const imp of index.imports.get(name) ?? []) request(imp.specifier, imp.imported)
      for (const stmt of index.localDecls.get(name) ?? []) queueStmts.push(stmt)
      // Soundness: if a reachable declaration reads a mutable module-level
      // binding, pull in every local sibling statement that writes to it.
      if (index.mutableNames.has(name) && !mutableQueued.has(name)) {
        mutableQueued.add(name)
        for (const [stmt, writes] of index.stmtWrites) {
          if (writes.has(name)) queueStmts.push(stmt)
        }
      }
    }
  }
  return needed
}

/** Return imports needed by contract-bearing roots in the entry module. */
export const entryNeededImports = (ts: TsModule, sf: TsSourceFile): NeededImports => computeImports(ts, sf, undefined)

/** Return imports needed by a specific subset of exports from a dependency module. */
export const exportNeededImports = (ts: TsModule, sf: TsSourceFile, exports: ReadonlySet<string>): NeededImports => computeImports(ts, sf, exports)

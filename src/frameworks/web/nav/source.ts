import { parseSource } from "../../../lang/ts/client"
import { isTypeOnlyImport } from "../../../lang/ts/compat"
import type { FunctionLikeDeclaration, Identifier, Node, SourceFile } from "../../../lang/ts"
import type { DocumentElement } from "../../../extract/css/document"
import type { SourceBatch } from "../../../standard/define"
import { resolveLocalTsImport, unwrapExpr } from "../../../verify/ast-utils"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import { lowerProject as documentProject, moduleImports } from "../dom/source"
import type { DomPlan } from "../dom/source"
import { BLOB, FORM, HISTORY, NAVIGATION, type Rule, type Site } from "./model"

export interface Candidate {
  readonly rule: Rule
  readonly site: Site
  readonly node: Node
}
export interface Root {
  readonly file: SourceFile
  readonly node: FunctionLikeDeclaration
  readonly binding: Identifier | undefined
  readonly component: boolean
}
export interface Plan {
  readonly path: string
  readonly files: readonly SourceFile[]
  readonly candidates: readonly Candidate[]
  readonly rules: ReadonlySet<Rule>
  readonly roots: readonly Root[]
  readonly dependencies: ReadonlySet<string>
  readonly document: DomPlan | undefined
  readonly unavailable: readonly string[]
  readonly context: Node
}
export interface Project {
  readonly program: DataflowProgram
  readonly plans: readonly Plan[]
  readonly site: (node: Node) => Site
  readonly markupSite: (doc: DomPlan, element: DocumentElement) => Site
}
const filePath = (node: Node): string => node.getSourceFile().fileName.replace(/^\//, "")

const syntaxCandidates = (program: DataflowProgram, source: SourceFile, site: (node: Node) => Site): Candidate[] => {
  const { ts } = program
  const direct: Candidate[] = []
  const loose: Candidate[] = []
  let dom = false
  let route = false
  const named = (node: Node): void => {
    if (ts.isIdentifier(node) || ts.isStringLiteralLike(node)) {
      switch (node.text) {
        case "location":
          route = true
          return
        case "document":
        case "HTMLFormElement":
        case "HTMLAnchorElement":
          dom = true
          return
        case "pushState":
        case "replaceState":
        case "popstate":
        case "onpopstate":
          direct.push({ rule: HISTORY, site: site(node), node })
          return
        case "createObjectURL":
        case "revokeObjectURL":
          direct.push({ rule: BLOB, site: site(node), node })
          return
        case "onsubmit":
        case "onSubmit":
        case "requestSubmit":
        case "submit":
          loose.push({ rule: FORM, site: site(node), node })
          return
        case "href":
        case "assign":
        case "replace":
        case "open":
          loose.push({ rule: NAVIGATION, site: site(node), node })
          return
      }
    }
    if (ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)) {
      if (node.tagName.getText() === "form") {
        dom = true
        direct.push({ rule: FORM, site: site(node), node })
      }
      if (node.tagName.getText() === "a") {
        dom = true
        direct.push({ rule: NAVIGATION, site: site(node), node })
      }
    }
  }
  const visit = (node: Node): void => {
    named(node)
    ts.forEachChild(node, visit)
  }
  visit(source)
  return [
    ...direct,
    ...loose.filter(({ rule, node }) =>
      rule === FORM
        ? dom || node.getText().includes("requestSubmit") || (ts.isStringLiteralLike(node) && node.text === "submit")
        : dom || route || (ts.isIdentifier(node) && node.text === "open")
    ),
  ]
}

const reactHooks = new Set(["useEffect", "useLayoutEffect", "useState", "useRef", "useMemo", "useCallback"])
const isReactHookCall = async (program: DataflowProgram, expr: import("../../../lang/ts").Expression): Promise<boolean> => {
  const { ts, checker } = program
  const reference = ts.isPropertyAccessExpression(expr) ? expr.expression : expr
  const declaration = (await checker.getSymbolAtLocation(reference))?.declarations?.[0]
  if (declaration === undefined) return false
  const imported = ts.isImportSpecifier(declaration)
    ? declaration.parent.parent.parent
    : ts.isNamespaceImport(declaration)
      ? declaration.parent.parent
      : ts.isImportClause(declaration)
        ? declaration.parent
        : undefined
  if (!imported || !ts.isImportDeclaration(imported) || !ts.isStringLiteralLike(imported.moduleSpecifier) || imported.moduleSpecifier.text !== "react") return false
  if (ts.isImportSpecifier(declaration)) return reactHooks.has((declaration.propertyName ?? declaration.name).text)
  return ts.isPropertyAccessExpression(expr) && reactHooks.has(expr.name.text)
}

const moduleHasJsx = async (program: DataflowProgram, root: Node): Promise<boolean> => {
  const { ts } = program
  let found = false
  const calls: import("../../../lang/ts").CallExpression[] = []
  const visit = (node: Node): void => {
    if (found) return
    if (ts.isJsxElement(node) || ts.isJsxFragment(node) || ts.isJsxSelfClosingElement(node)) found = true
    else {
      if (ts.isCallExpression(node)) calls.push(node)
      ts.forEachChild(node, visit)
    }
  }
  visit(root)
  if (found) return true
  for (const call of calls) if (await isReactHookCall(program, call.expression)) return true
  return false
}

const rootsFor = async (program: DataflowProgram, file: SourceFile, candidates: readonly Candidate[]): Promise<Root[]> => {
  const { ts, checker } = program
  const sourceSymbol = await checker.getSymbolAtLocation(file)
  if (sourceSymbol === undefined) return []
  const roots: Root[] = []
  const seen = new Set<Node>()
  const anchors = new Set<Node>()
  for (const { node } of candidates) for (let owner: Node | undefined = node; owner !== undefined; owner = owner.parent) anchors.add(owner)
  const callable = (node: Node): node is FunctionLikeDeclaration => ts.isFunctionDeclaration(node) || ts.isArrowFunction(node) || ts.isFunctionExpression(node)
  const reaches = async (fn: Node): Promise<boolean> => {
    const checked = new Set<Node>()
    const has = async (node: Node): Promise<boolean> => {
      if (checked.has(node)) return false
      checked.add(node)
      if (anchors.has(node)) return true
      const edges: Node[] = []
      let hitAnchor = false
      const walk = (cur: Node): void => {
        if (hitAnchor) return
        if (cur !== node && anchors.has(cur)) {
          hitAnchor = true
          return
        }
        if (ts.isCallExpression(cur) || ts.isJsxOpeningElement(cur) || ts.isJsxSelfClosingElement(cur)) edges.push(cur)
        ts.forEachChild(cur, walk)
      }
      walk(node)
      if (hitAnchor) return true
      for (const cur of edges) {
        if (ts.isCallExpression(cur)) {
          const target = await program.resolveCalleeDecl(cur)
          if (target?.body !== undefined && (await has(target.body))) return true
        } else if (ts.isJsxOpeningElement(cur) || ts.isJsxSelfClosingElement(cur)) {
          const binding = (await program.symbolOf(cur.tagName))?.valueDeclaration
          const declaration = binding && ts.isVariableDeclaration(binding) ? binding.initializer : binding
          if (declaration && callable(declaration) && declaration.body && (await has(declaration.body))) return true
        }
      }
      return false
    }
    return await has(fn)
  }
  for (const alias of await checker.getExportsOfModule(sourceSymbol)) {
    const symbol = (alias.flags & ts.SymbolFlags.Alias) !== 0 ? await checker.getAliasedSymbol(alias) : alias
    const decl = symbol.valueDeclaration ?? symbol.declarations?.[0]
    if (decl === undefined) continue
    const possible = ts.isVariableDeclaration(decl) ? decl.initializer : ts.isExportAssignment(decl) ? decl.expression : decl
    const fn = possible !== undefined && ts.isExpression(possible) ? unwrapExpr(ts, possible) : possible
    if (fn === undefined || !callable(fn) || !fn.body || seen.has(fn) || !(await reaches(fn))) continue
    seen.add(fn)
    const name = ts.isVariableDeclaration(decl) || ts.isFunctionDeclaration(decl) ? decl.name : undefined
    roots.push({ file: fn.getSourceFile(), node: fn, binding: name && ts.isIdentifier(name) ? name : undefined, component: await moduleHasJsx(program, fn) })
  }
  return roots
}

const hostFramework = new Set(["react"])
const styles = (spec: string): boolean => spec.endsWith(".css") || spec.endsWith(".scss") || spec.endsWith(".sass")

export const sourceProject = async (ctx: SourceBatch, active: ReadonlySet<Rule>): Promise<Project> => {
  const documentLayer = await documentProject(ctx)
  const { program, paths } = documentLayer
  const { ts } = program
  const locationByNode = new WeakMap<Node, Site>()
  const visited = new Map<string, Candidate[]>()
  const site = (node: Node): Site => {
    const existing = locationByNode.get(node)
    if (existing !== undefined) return existing
    const place = documentLayer.site(node)
    const result = { ...place, column: place.column ?? 1, offset: node.getStart() }
    locationByNode.set(node, result)
    return result
  }
  const markupSite = (doc: DomPlan, element: DocumentElement): Site => {
    const before = ctx.opts.project.readFile(doc.path)?.slice(0, element.offset ?? 0) ?? ""
    const lineStart = Math.max(before.lastIndexOf("\n"), before.lastIndexOf("\r")) + 1
    return { file: doc.path, line: element.line, column: before.length - lineStart + 1, offset: element.order }
  }
  const candidatesOf = (file: SourceFile): readonly Candidate[] => {
    const path = filePath(file)
    const prior = visited.get(path)
    if (prior !== undefined) return prior
    const items = syntaxCandidates(program, file, site).filter((item) => active.has(item.rule))
    visited.set(path, items)
    return items
  }
  const usedInDocument = new Set<string>()
  const plans: Plan[] = []
  const walk = (entries: readonly string[]): { dependencies: Set<string>; files: SourceFile[]; unavailable: string[] } => {
    const dependencies = new Set<string>()
    const running = new Set<string>()
    const files: SourceFile[] = []
    const unavailable: string[] = []
    const visit = (path: string): void => {
      if (running.has(path)) {
        unavailable.push(`Cyclic local module initialization includes '${path}'.`)
        return
      }
      if (dependencies.has(path)) return
      dependencies.add(path)
      running.add(path)
      const source = program.getSourceFile(path)
      if (source === undefined) {
        unavailable.push(`Cannot load module '${path}'.`)
        return
      }
      for (const spec of moduleImports(program, source)) {
        const target = resolveLocalTsImport(path, spec, paths)
        if (target !== undefined) visit(target)
        else if (!hostFramework.has(spec) && !styles(spec)) {
          // Type-only statements have no runtime load side effects.
          const units = source.statements.filter(
            (stmt) =>
              (ts.isImportDeclaration(stmt) || ts.isExportDeclaration(stmt)) &&
              stmt.moduleSpecifier !== undefined &&
              ts.isStringLiteralLike(stmt.moduleSpecifier) &&
              stmt.moduleSpecifier.text === spec
          )
          if (
            units.some((stmt) => {
              if (ts.isExportDeclaration(stmt)) return !stmt.isTypeOnly
              if (!ts.isImportDeclaration(stmt)) return false
              const clause = stmt.importClause
              if (isTypeOnlyImport(clause)) return false
              if (clause?.name || !clause?.namedBindings || !ts.isNamedImports(clause.namedBindings)) return true
              return clause.namedBindings.elements.some((element) => !element.isTypeOnly)
            })
          )
            unavailable.push(`Runtime module '${spec}' is outside the local browser projection.`)
        }
      }
      running.delete(path)
      files.push(source)
    }
    for (const entry of entries) visit(entry)
    return { files, dependencies, unavailable }
  }
  for (const document of documentLayer.plans.filter((plan) => /\.html?$/i.test(plan.path))) {
    const graph = walk(document.scripts)
    for (const dependency of graph.dependencies) usedInDocument.add(dependency)
    const context = graph.files.at(-1) ?? (await parseSource(document.path, "", ".tsx"))
    const candidates = graph.files.flatMap(candidatesOf)
    for (const element of document.html?.elements ?? []) {
      if (element.tag !== "a" || !element.attributes.has("href") || !active.has(NAVIGATION)) continue
      candidates.push({ rule: NAVIGATION, site: markupSite(document, element), node: context })
    }
    if (candidates.length === 0 && document.html !== undefined) continue
    if (candidates.length === 0) {
      const raw = ctx.opts.project.readFile(document.path)
      if (raw === undefined) continue
      // The HTML parser could not establish even the document tree. Preserve
      // the unresolved document only when a relevant browser API is present.
      const diagnosticAst = await parseSource(document.path, raw, ".tsx")
      candidates.push(
        ...syntaxCandidates(program, diagnosticAst, (node) => {
          const start = node.getStart(diagnosticAst)
          const coordinates = diagnosticAst.getLineAndCharacterOfPosition(start)
          return { file: document.path, line: coordinates.line + 1, column: coordinates.character + 1, offset: start }
        }).filter((item) => active.has(item.rule))
      )
    }
    if (candidates.length === 0) continue
    plans.push({ ...graph, path: document.path, candidates, rules: new Set(candidates.map((candidate) => candidate.rule)), roots: [], document, context })
  }
  const imported = new Set<string>()
  for (const { path } of ctx.codeFiles) {
    const file = program.getSourceFile(path)
    if (!file) continue
    for (const spec of moduleImports(program, file)) {
      const target = resolveLocalTsImport(path, spec, paths)
      if (target !== undefined) imported.add(target)
    }
  }
  for (const { path } of ctx.codeFiles) {
    if (usedInDocument.has(path)) continue
    const context = program.getSourceFile(path)
    if (context === undefined) continue
    const own = candidatesOf(context)
    if (own.length === 0 && imported.has(path)) continue
    const graph = walk([path])
    const candidates = graph.files.flatMap(candidatesOf)
    if (candidates.length === 0) continue
    const roots = await rootsFor(program, context, candidates)
    if (imported.has(path) && roots.length === 0) continue
    plans.push({ ...graph, path, candidates, rules: new Set(candidates.map((candidate) => candidate.rule)), roots, document: undefined, context })
  }
  const only = ctx.opts.onlyFiles
  const selected = only === undefined ? plans : plans.filter((plan) => only.has(plan.path) || [...plan.dependencies].some((dependency) => only.has(dependency)))
  return { program, plans: selected, site, markupSite }
}

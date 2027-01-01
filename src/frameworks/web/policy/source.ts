import type { FunctionLikeDeclaration, Identifier, Node, SourceFile } from "typescript"
import type { DocumentElement } from "../../../extract/css/document"
import type { SourceBatch } from "../../../standard/define"
import { resolveLocalTsImport, unwrapExpr } from "../../../verify/ast-utils"
import type { DataflowProgram } from "../../../verify/ts-dataflow"
import { lowerProject, moduleImports, type DomPlan } from "../dom/source"
import { ACTIVATION, BFCACHE, COOKIE, SANDBOX, TRUSTED, type Rule, type Site, type SiteOf } from "./model"

export interface Candidate {
  readonly rule: Rule
  readonly node: Node
}

export interface Root {
  readonly name: string
  readonly function: FunctionLikeDeclaration
  readonly binding: Identifier | undefined
}

export interface Plan {
  readonly path: string
  readonly files: readonly SourceFile[]
  readonly roots: readonly Root[]
  readonly candidates: readonly Candidate[]
  readonly document: DomPlan | undefined
  readonly markupSite: (element: DocumentElement) => Node
  readonly problems: readonly string[]
  readonly sourceSite: Node
}

export interface Project {
  readonly program: DataflowProgram
  readonly site: SiteOf
  readonly paths: ReadonlySet<string>
  readonly plans: readonly Plan[]
}

const activationNames = new Set(["open", "requestFullscreen", "showPicker", "clipboard", "PaymentRequest", "userActivation"])
const sandboxNames = new Set(["sandbox", "iframe", "srcdoc", "contentWindow", "contentDocument", "open", "top", "alert", "submit", "requestSubmit"])
const trustedNames = new Set(["innerHTML", "outerHTML", "insertAdjacentHTML", "trustedTypes", "TrustedHTML", "TrustedScript", "eval", "setHTMLUnsafe"])
const cookieNames = new Set(["cookie", "set-cookie", "SharedArrayBuffer", "crossOriginIsolated"])
const lifecycleNames = new Set(["unload", "onunload", "pageshow", "onpageshow", "pagehide", "onpagehide", "WebSocket"])

const scan = (ctx: SourceBatch, rules: ReadonlySet<Rule>, file: SourceFile): Candidate[] => {
  const { ts } = ctx
  const found: Candidate[] = []
  const add = (rule: Rule, node: Node): void => {
    if (rules.has(rule)) found.push({ rule, node })
  }
  let browser = false
  let computed: Node | undefined
  const visit = (node: Node): void => {
    if (ts.isIdentifier(node) || ts.isStringLiteralLike(node)) {
      const name = node.text
      if (["document", "window", "globalThis", "navigator"].includes(name)) browser = true
      if (activationNames.has(name)) add(ACTIVATION, node)
      if (sandboxNames.has(name)) add(SANDBOX, node)
      if (trustedNames.has(name) || name === "script") add(TRUSTED, node)
      if (cookieNames.has(name) || name.toLowerCase() === "set-cookie") add(COOKIE, node)
      if (lifecycleNames.has(name) || (name === "fetch" && ctx.opts.options?.get(BFCACHE)?.revalidateUrls !== undefined)) add(BFCACHE, node)
    }
    if (ts.isCallExpression(node)) {
      const callee = node.expression
      const name = ts.isIdentifier(callee) ? callee.text : ts.isPropertyAccessExpression(callee) ? callee.name.text : ""
      if ((name === "setTimeout" || name === "setInterval") && node.arguments[0] && !ts.isFunctionLike(node.arguments[0])) add(TRUSTED, node)
      if (name === "write" || name === "writeln") add(TRUSTED, node)
    }
    if (ts.isElementAccessExpression(node)) computed ??= node
    ts.forEachChild(node, visit)
  }
  visit(file)
  if (browser && computed !== undefined) {
    for (const rule of rules) if (!found.some((candidate) => candidate.rule === rule) && ctx.opts.options?.has(rule)) add(rule, computed)
  }
  return found
}

const exported = (program: DataflowProgram, source: SourceFile, path: string): Root[] => {
  const { ts, checker } = program
  const module = checker.getSymbolAtLocation(source)
  if (!module) return []
  const result: Root[] = []
  for (const symbol of checker.getExportsOfModule(module)) {
    const resolved = (symbol.flags & ts.SymbolFlags.Alias) !== 0 ? checker.getAliasedSymbol(symbol) : symbol
    const decl = resolved.valueDeclaration
    if (!decl) continue
    const initializer = ts.isVariableDeclaration(decl) ? decl.initializer : ts.isExportAssignment(decl) ? decl.expression : decl
    const fn = initializer !== undefined && ts.isExpression(initializer) ? unwrapExpr(ts, initializer) : initializer
    if (!fn || (!ts.isFunctionDeclaration(fn) && !ts.isArrowFunction(fn) && !ts.isFunctionExpression(fn)) || !fn.body) continue
    const binding = ts.isVariableDeclaration(decl) || ts.isFunctionDeclaration(decl) ? decl.name : undefined
    result.push({ name: `${path}#${symbol.getName()}`, function: fn, binding: binding !== undefined && ts.isIdentifier(binding) ? binding : undefined })
  }
  return result
}

const nameCharacters = "abcdefghijklmnopqrstuvwxyz0123456789:-"
const rawElements = new Set(["script", "style", "textarea", "title", "xmp", "plaintext"])

/** The tree parser has already matched start/end tags. Recover start offsets
 * from the original bytes so sibling elements on one line have distinct sites. */
const markupOffsets = (source: string): ReadonlyMap<string, readonly number[]> => {
  const result = new Map<string, number[]>()
  const lower = source.toLowerCase()
  let position = 0
  let line = 1
  const move = (next: number): void => {
    for (let index = position; index < next; index += 1) {
      if (source[index] === "\n" || (source[index] === "\r" && source[index + 1] !== "\n")) line += 1
    }
    position = next
  }
  while (position < source.length) {
    const start = source.indexOf("<", position)
    if (start < 0) break
    move(start)
    if (source.startsWith("<!--", start)) {
      const close = source.indexOf("-->", start + 4)
      if (close < 0) break
      move(close + 3)
      continue
    }
    let end = start + 1
    while (end < source.length && nameCharacters.includes(lower[end]!)) end += 1
    const tag = lower.slice(start + 1, end)
    if (tag === "") {
      move(end)
      continue
    }
    const key = `${line}:${tag}`
    const matches = result.get(key) ?? []
    matches.push(start)
    result.set(key, matches)
    let quote = ""
    while (end < source.length) {
      const char = source[end++]!
      if (quote !== "") {
        if (char === quote) quote = ""
      } else if (char === '"' || char === "'") quote = char
      else if (char === ">") break
    }
    move(end)
    if (rawElements.has(tag)) {
      const close = lower.indexOf("</" + tag, position)
      if (close < 0) break
      move(close)
    }
  }
  return result
}

export const sourceProject = (ctx: SourceBatch, active: ReadonlySet<Rule>): Project => {
  const project = lowerProject(ctx)
  const { program, paths } = project
  const { ts } = program
  const siteOverrides = new WeakMap<Node, Site>()
  const site: SiteOf = (node) => {
    const existing = siteOverrides.get(node)
    if (existing) return existing
    const source = node.getSourceFile()
    const place = project.site(node)
    const offset = node.getStart(source)
    const coordinates = source.getLineAndCharacterOfPosition(offset)
    return { file: place.file, line: coordinates.line + 1, column: coordinates.character + 1, offset }
  }
  const allCode = new Set(ctx.codeFiles.map(({ path }) => path))
  const imports = new Set<string>()
  const missingImports = (file: SourceFile, name: string): boolean => {
    const associated = file.statements.filter(
      (node) =>
        (ts.isImportDeclaration(node) || ts.isExportDeclaration(node)) && node.moduleSpecifier && ts.isStringLiteralLike(node.moduleSpecifier) && node.moduleSpecifier.text === name
    )
    return associated.some((node) => {
      if (ts.isExportDeclaration(node)) return !node.isTypeOnly
      if (!ts.isImportDeclaration(node)) return false
      const clause = node.importClause
      if (clause?.isTypeOnly) return false
      return (
        clause?.name !== undefined || !clause?.namedBindings || !ts.isNamedImports(clause.namedBindings) || clause.namedBindings.elements.some((element) => !element.isTypeOnly)
      )
    })
  }
  const moduleGraph = (entry: readonly string[]): { files: SourceFile[]; problems: string[] } => {
    const files: SourceFile[] = []
    const problems: string[] = []
    const seen = new Set<string>()
    const visiting = new Set<string>()
    const load = (path: string): void => {
      if (visiting.has(path)) {
        problems.push(`A cyclic local module dependency includes '${path}'.`)
        return
      }
      if (seen.has(path)) return
      seen.add(path)
      visiting.add(path)
      const file = program.getSourceFile(path)
      if (!file) {
        problems.push(`The local module '${path}' is unavailable.`)
        return
      }
      if ((file as SourceFile & { readonly parseDiagnostics?: readonly unknown[] }).parseDiagnostics?.length)
        problems.push(`The module '${path}' contains TypeScript parse errors.`)
      for (const specifier of moduleImports(program, file)) {
        const resolved = resolveLocalTsImport(path, specifier, paths)
        if (resolved !== undefined) load(resolved)
        else if (!specifier.endsWith(".css") && missingImports(file, specifier)) problems.push(`The runtime module '${specifier}' is outside the local Web policy projection.`)
      }
      visiting.delete(path)
      files.push(file)
    }
    for (const path of entry) load(path)
    return { files, problems }
  }
  const plans: Plan[] = []
  const attached = new Set<string>()
  const candidates = new Map<string, Candidate[]>()
  const find = (files: readonly SourceFile[]): Candidate[] =>
    files.flatMap((file) => {
      const cached = candidates.get(file.fileName)
      if (cached !== undefined) return cached
      const result = scan(ctx, active, file)
      candidates.set(file.fileName, result)
      return result
    })
  for (const html of project.plans.filter((plan) => plan.path.toLowerCase().endsWith(".html") || plan.path.toLowerCase().endsWith(".htm"))) {
    const graph = moduleGraph(html.scripts)
    for (const file of graph.files) attached.add(file.fileName.slice(1))
    const source = ctx.opts.project.readFile(html.path) ?? ""
    const sourceSite = ts.createSourceFile(html.path, source, ts.ScriptTarget.ES2022, true)
    const positions = markupOffsets(source)
    const mapped = new Map<DocumentElement, Node>()
    const occurrences = new Map<string, number>()
    for (const element of html.html?.elements ?? []) {
      const key = `${element.line}:${element.tag}`
      const count = occurrences.get(key) ?? 0
      occurrences.set(key, count + 1)
      const offset = positions.get(key)?.[count] ?? 0
      const { character } = sourceSite.getLineAndCharacterOfPosition(offset)
      const node = ts.factory.createIdentifier(element.tag)
      siteOverrides.set(node, { file: html.path, line: element.line, column: character + 1, offset })
      mapped.set(element, node)
    }
    const markupSite = (element: DocumentElement): Node => mapped.get(element) ?? sourceSite
    const hits = find(graph.files)
    for (const element of html.html?.elements ?? []) {
      if (element.tag === "iframe" && active.has(SANDBOX)) hits.push({ rule: SANDBOX, node: markupSite(element) })
      if ([...element.attributes.keys()].some((name) => name === "onunload") && active.has(BFCACHE)) hits.push({ rule: BFCACHE, node: markupSite(element) })
    }
    if (html.html === undefined && source !== "") {
      const diagnostic = ts.createSourceFile(html.path, source, ts.ScriptTarget.ES2022, true, ts.ScriptKind.TSX)
      hits.push(...scan(ctx, active, diagnostic))
    }
    if (hits.length === 0) continue
    const unsupportedInline = html.html?.elements.some((element) =>
      [...element.attributes.keys()].some((key) => key.startsWith("on") && (key !== "onunload" || element.tag !== "body"))
    )
    const problems = [
      ...graph.problems,
      ...(html.issues ?? []).filter(
        (problem) =>
          !problem.startsWith("element <iframe>") &&
          !problem.startsWith("stylesheet ") &&
          !problem.startsWith("element <select>") &&
          (unsupportedInline || !problem.includes("inline handler compilation"))
      ),
    ]
    // The document projection runs modules after building the tree; parser
    // checkpoints must be modeled before combining multiple startup scripts.
    if (html.scripts.length > 1) problems.push("Multiple startup script checkpoints need a document script scheduling profile.")
    plans.push({ ...graph, path: html.path, roots: [], candidates: hits, document: html, markupSite, problems, sourceSite })
  }
  for (const path of allCode) {
    const file = program.getSourceFile(path)
    if (!file) continue
    for (const specifier of moduleImports(program, file)) {
      const resolved = resolveLocalTsImport(path, specifier, paths)
      if (resolved !== undefined) imports.add(resolved)
    }
  }
  const loaded = new Set<string>()
  for (const path of allCode) {
    const source = program.getSourceFile(path)
    if (!source || attached.has(path) || (imports.has(path) && ctx.opts.entry !== path)) continue
    const graph = moduleGraph([path])
    for (const file of graph.files) loaded.add(file.fileName.slice(1))
    const hits = find(graph.files)
    if (hits.length === 0) continue
    const roots = exported(program, source, path)
    plans.push({ ...graph, path, roots, candidates: hits, document: undefined, markupSite: () => source, sourceSite: source })
  }
  for (const path of allCode) {
    // A cycle can leave every module without a graph entry point.
    if (loaded.has(path) || attached.has(path) || !imports.has(path)) continue
    const source = program.getSourceFile(path)
    if (!source) continue
    const graph = moduleGraph([path])
    for (const file of graph.files) loaded.add(file.fileName.slice(1))
    const hits = find(graph.files)
    if (hits.length > 0) plans.push({ ...graph, path, roots: [], candidates: hits, document: undefined, markupSite: () => source, sourceSite: source })
  }
  return {
    program,
    paths,
    site,
    plans: plans.filter((plan) => {
      const only = ctx.opts.onlyFiles
      return (ctx.opts.entry === undefined || ctx.opts.entry === plan.path) && (only === undefined || only.has(plan.path) || plan.files.some((file) => only.has(site(file).file)))
    }),
  }
}

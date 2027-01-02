import { isTypeOnlyImport } from "../../../lang/ts/compat"
import type { FunctionLikeDeclaration, Node, SourceFile } from "../../../lang/ts"
import { isStyleImport, resolveCssPath } from "../../../extract/css/paths"
import { readCssDocument } from "../../../extract/css/document"
import { isCodeRel, resolveLocalTsImport } from "../../../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../../../verify/ts-dataflow"
import { readStyles, styleGapFindings } from "../../../kernel/sources"
import { failedSource } from "../../../lang/scss/origin"
import type { SourceBatch } from "../../../standard/define"
import { parseStylesheets, type CssSource } from "../../../extract/css/syntax"
import { FIXED, FOCUS, LIVE, SHADOW, WAIT, type DomRule, type DomSite, type InputDocument } from "./model"

export interface DomPlan extends InputDocument {
  readonly modulePaths: ReadonlySet<string>
  readonly rules: ReadonlySet<DomRule>
  readonly jsx: boolean
}

export interface ProjectModel {
  readonly program: DataflowProgram
  readonly paths: ReadonlySet<string>
  readonly sources: ReadonlyMap<string, CssSource>
  readonly plans: readonly DomPlan[]
  readonly site: (node: Node) => DomSite
}

const isHtml = (path: string): boolean => path.toLowerCase().endsWith(".html") || path.toLowerCase().endsWith(".htm")

const names = new Set(["document", "window", "HTMLElement", "Element", "HTMLCollection", "HTMLDivElement", "HTMLDialogElement", "ShadowRoot", "NodeListOf"])
const timedEvents = new Set(["animationend", "transitionend", "animationcancel", "transitioncancel"])
export const candidateRules = (source: Node, program: DataflowProgram): ReadonlySet<DomRule> => {
  const { ts } = program
  const out = new Set<DomRule>()
  let web = false
  let loop = false
  let collection = false
  let listener = false
  let shadow = false
  const visit = (node: Node): void => {
    if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node)) {
      out.add(FOCUS)
      out.add(FIXED)
    }
    if (ts.isForStatement(node) || ts.isForOfStatement(node) || ts.isWhileStatement(node)) loop = true
    if (ts.isIdentifier(node)) {
      web ||= names.has(node.text)
      shadow ||= node.text === "attachShadow" || node.text === "shadowRoot"
      listener ||= node.text === "addEventListener"
      collection ||= node.text === "children" || node.text === "getElementsByTagName" || node.text === "getElementsByClassName"
      if (["showModal", "showPopover", "focus", "inert", "classList", "style", "hidden"].includes(node.text)) out.add(FOCUS)
      if (["ontransitionend", "onanimationend", "onTransitionEnd", "onAnimationEnd"].includes(node.text)) out.add(WAIT)
    } else if (ts.isStringLiteralLike(node)) {
      if (timedEvents.has(node.text)) out.add(WAIT)
      if (node.text === "aria-hidden" || node.text === "aria-modal") out.add(FOCUS)
    }
    ts.forEachChild(node, visit)
  }
  visit(source)
  if ((loop || web) && collection) out.add(LIVE)
  if ((listener || shadow) && web) out.add(SHADOW)
  if (!web && !out.has(FIXED)) {
    out.delete(FOCUS)
    out.delete(WAIT)
  }
  return out
}

export const moduleImports = (program: DataflowProgram, source: SourceFile): string[] => {
  const { ts } = program
  return source.statements.flatMap((node) => {
    if (!ts.isImportDeclaration(node) && !ts.isExportDeclaration(node)) return []
    if (ts.isImportDeclaration(node) && isTypeOnlyImport(node.importClause)) return []
    if (ts.isExportDeclaration(node) && node.isTypeOnly) return []
    const spec = node.moduleSpecifier
    return spec !== undefined && ts.isStringLiteralLike(spec) ? [spec.text] : []
  })
}

const styleRulesFor = (paths: readonly string[], program: DataflowProgram, allPaths: ReadonlySet<string>, css: ReadonlyMap<string, CssSource>): CssSource[] => {
  const imported = new Map<string, CssSource>()
  const seen = new Set<string>()
  const visit = (path: string): void => {
    if (seen.has(path)) return
    seen.add(path)
    const source = program.getSourceFile(path)
    if (source === undefined) return
    for (const spec of moduleImports(program, source)) {
      const resolved = resolveCssPath(path, spec)
      const sheet = resolved === undefined ? undefined : css.get(resolved)
      if (sheet !== undefined) imported.set(sheet.filePath, sheet)
      else if (resolved !== undefined && isStyleImport(resolved) && (spec.startsWith(".") || spec.startsWith("/")))
        imported.set(resolved, failedSource(resolved, 1, `The imported stylesheet '${spec}' is missing from the local snapshot or is not a stylesheet entry.`, path))
      else {
        const dependency = resolveLocalTsImport(path, spec, allPaths)
        if (dependency !== undefined) visit(dependency)
      }
    }
  }
  for (const path of paths) visit(path)
  return [...imported.values()]
}

interface SharedDomBase {
  readonly project: SourceBatch["opts"]["project"]
  readonly styles: Awaited<ReturnType<typeof readStyles>>
  readonly sources: ReadonlyMap<string, CssSource>
  readonly html: readonly InputDocument[]
  readonly inlinePaths: ReadonlyMap<string, string>
  readonly program: DataflowProgram
  readonly paths: ReadonlySet<string>
  readonly rulesByFile: ReadonlyMap<string, ReadonlySet<DomRule>>
  readonly importsByFile: ReadonlyMap<string, readonly string[]>
  readonly importedFiles: ReadonlySet<string>
}

const domBaseCache = new WeakMap<readonly SourceBatch["codeFiles"][number][], SharedDomBase>()

const buildDomBase = async (ctx: SourceBatch): Promise<SharedDomBase> => {
  const cached = domBaseCache.get(ctx.codeFiles)
  if (cached !== undefined && cached.project === ctx.opts.project) return cached
  const styles = await readStyles(ctx.opts)
  const sources = new Map(styles.files.map((file) => [file.filePath, file] as const))
  const code = [...ctx.codeFiles]
  const inlinePaths = new Map<string, string>()
  const html: InputDocument[] = []
  for (const path of ctx.opts.project.files.filter(isHtml)) {
    const source = ctx.opts.project.readFile(path)
    if (source === undefined) continue
    const input = { filePath: path, source }
    const parsed = readCssDocument(input, sources)
    if (parsed === undefined) {
      html.push({ path, scripts: [], styleSources: [], styleOrderKnown: true, assumptions: [], issues: ["The HTML document is outside the validated document tree grammar."] })
      continue
    }
    const declarative = parsed.elements.some((node) => node.tag === "template" && node.attributes.has("shadowrootmode"))
    const issues = parsed.issues.filter(
      (issue) =>
        ![
          "<script> can change stylesheet or document state",
          "element <dialog> needs generated, foreign, or interactive DOM semantics",
          "element <template> needs generated, foreign, or interactive DOM semantics",
          "inline styling or event handlers are outside the static document model",
        ].includes(issue)
    )
    if (
      declarative &&
      parsed.elements.some((node) => node.tag === "template" && node.attributes.has("shadowrootmode") && !["open", "closed"].includes(node.attributes.get("shadowrootmode") ?? ""))
    )
      issues.push("A declarative shadow root uses an unsupported mode.")
    if (
      declarative &&
      parsed.elements.some((node) => {
        if (node.tag !== "style" && node.tag !== "link") return false
        for (let owner = node.parent; owner !== undefined; owner = owner.parent) if (owner.tag === "template") return true
        return false
      })
    )
      issues.push("Stylesheets inside declarative shadow roots need a separate stylesheet scope.")
    const scripts: string[] = []
    let index = 0
    for (const node of parsed.elements) {
      let template = false
      for (let owner = node.parent; owner !== undefined; owner = owner.parent) template ||= owner.tag === "template"
      if (template) {
        if (node.tag === "script") index += 1
        continue
      }
      if ([...node.attributes.keys()].some((key) => key.startsWith("on"))) issues.push("HTML event handler attributes require inline handler compilation.")
      if (node.tag !== "script") continue
      index += 1
      const body = node.raw
      const type = node.attributes.get("type")?.trim().toLowerCase() ?? ""
      if (type === "application/json" || type === "application/ld+json") continue
      if (type !== "" && type !== "text/javascript" && type !== "module") {
        issues.push(`Unsupported script type '${type}'.`)
        continue
      }
      if (node.attributes.has("async") || node.attributes.has("nomodule")) {
        issues.push("An async or conditional script needs execution-order modeling.")
        continue
      }
      const src = node.attributes.get("src")
      const deferred = type === "module" || (src !== undefined && node.attributes.has("defer"))
      const scriptsOnlyFollow = parsed.elements.slice(node.order + 1).every((element) => element.tag === "script")
      if (!deferred && !scriptsOnlyFollow) {
        issues.push("A parser-blocking script precedes nodes in the document; creation order is not projected.")
        continue
      }
      if (src !== undefined) {
        const resolved = resolveCssPath(path, src)
        if (resolved === undefined || !ctx.codeFiles.some((item) => item.path === resolved)) issues.push(`Local script '${src}' is unavailable.`)
        else scripts.push(resolved)
      } else if (body !== undefined) {
        const synthetic = `${path}.screenproof-inline-${index}.${type === "module" ? "mjs" : "js"}`
        const preceding = source.slice(0, body.start).split(/\r\n|[\r\n]/)
        const prefix = "\n".repeat(preceding.length - 1) + " ".repeat(preceding.at(-1)!.length)
        inlinePaths.set(synthetic, path)
        scripts.push(synthetic)
        code.push({ path: synthetic, code: prefix + body.text })
      } else issues.push("Inline script text was not associated with its document node.")
    }
    html.push({
      path,
      html: parsed,
      scripts,
      styleSources: parsed.sheets,
      issues,
      styleOrderKnown: true,
      assumptions: ["Parsed HTML in document order", "local script entry points and loaded author styles"],
    })
  }
  const program = await getOrCreateDataflowProgram(ctx.ts, inlinePaths.size === 0 ? ctx.codeFiles : code)
  const paths = new Set(code.map(({ path }) => path))
  const rulesByFile = new Map<string, ReadonlySet<DomRule>>()
  const importsByFile = new Map<string, readonly string[]>()
  const importedFiles = new Set<string>()
  for (const path of paths) {
    const sf = program.getSourceFile(path)
    if (sf === undefined) continue
    rulesByFile.set(path, candidateRules(sf, program))
    const specs = moduleImports(program, sf)
    importsByFile.set(path, specs)
    for (const spec of specs) {
      const target = resolveLocalTsImport(path, spec, paths)
      if (target !== undefined) importedFiles.add(target)
    }
  }
  const base: SharedDomBase = { project: ctx.opts.project, styles, sources, html, inlinePaths, program, paths, rulesByFile, importsByFile, importedFiles }
  domBaseCache.set(ctx.codeFiles, base)
  return base
}

export const lowerProject = async (ctx: SourceBatch): Promise<ProjectModel> => {
  const base = await buildDomBase(ctx)
  const { styles, sources, html, inlinePaths, program, paths, rulesByFile, importsByFile, importedFiles } = base
  const coveredScripts = new Set<string>()
  const scriptRules = (entries: readonly string[]): { rules: Set<DomRule>; modulePaths: Set<string> } => {
    const rules = new Set<DomRule>()
    const seen = new Set<string>()
    const visit = (path: string): void => {
      if (seen.has(path)) return
      seen.add(path)
      coveredScripts.add(path)
      const local = rulesByFile.get(path)
      if (local !== undefined) for (const rule of local) rules.add(rule)
      for (const spec of importsByFile.get(path) ?? []) {
        const dependency = resolveLocalTsImport(path, spec, paths)
        if (dependency !== undefined) visit(dependency)
      }
    }
    for (const path of entries) visit(path)
    return { rules, modulePaths: seen }
  }

  const plans: DomPlan[] = html.map((doc) => {
    const { rules, modulePaths } = scriptRules(doc.scripts)
    rules.add(FIXED)
    rules.add(FOCUS)
    if (doc.html === undefined) for (const code of [LIVE, SHADOW, WAIT] as const) rules.add(code)
    if (doc.html?.elements.some((node) => node.tag === "template" && node.attributes.has("shadowrootmode"))) rules.add(SHADOW)
    const additional = styleRulesFor(doc.scripts, program, paths, sources)
    const styleSources = [...doc.styleSources, ...additional.filter((item) => !doc.styleSources.some((prior) => prior.filePath === item.filePath))]
    return { ...doc, modulePaths, styleSources, styleOrderKnown: additional.length === 0, rules, jsx: false }
  })
  const entries = [...ctx.codeFiles.filter((item) => !importedFiles.has(item.path)), ...ctx.codeFiles.filter((item) => importedFiles.has(item.path))]
  for (const item of entries) {
    if (coveredScripts.has(item.path)) continue
    const { rules, modulePaths } = scriptRules([item.path])
    if (![...rules].some((rule) => ctx.opts.enabledRuleIds.has(rule))) continue
    const jsx = item.path.endsWith(".tsx") || item.path.endsWith(".jsx")
    const sheets = styleRulesFor([item.path], program, paths, sources)
    const implicit = sheets.length === 0 && sources.size > 0 && (jsx || html.length === 0)
    const styleSources = implicit ? [...sources.values()] : sheets
    plans.push({
      path: item.path,
      scripts: [item.path],
      modulePaths,
      styleSources,
      rules,
      jsx,
      styleOrderKnown: styleSources.length <= 1 || !implicit,
      assumptions: [
        "Closed local module execution with an initially empty body",
        ...(jsx ? ["Isolated JSX mount"] : []),
        ...(implicit ? ["Supplied project stylesheets are assumed to be loaded by this entry"] : []),
      ],
      issues: [],
    })
  }
  if (plans.length === 0 && [...sources.values()].some((item) => parseStylesheets([item]).rules.some((style) => style.declarations.some((decl) => decl.property === "position")))) {
    const rules = new Set<DomRule>([FIXED])
    plans.push({
      path: sources.keys().next().value!,
      scripts: [],
      modulePaths: new Set(),
      styleSources: [...sources.values()],
      rules,
      jsx: false,
      styleOrderKnown: false,
      assumptions: [],
      issues: ["A DOM tree is required to determine an animated fixed element's actual ancestors."],
    })
  }
  // A plan reports the failures of its own stylesheets. Other unread files are gaps of the project.
  const planned = new Set(plans.flatMap((plan) => plan.styleSources.map(({ filePath }) => filePath)))
  const readers = new Set([FIXED, ...plans.flatMap((plan) => [...plan.rules])].filter((rule) => rule === FIXED || rule === FOCUS || rule === WAIT))
  const open = styles.gaps.filter(({ path }) => !planned.has(path))
  ctx.findings.push(...styleGapFindings(ctx.opts, open, readers))
  ctx.trustBoundary.push(...styles.trustBoundary)
  return {
    program,
    sources,
    plans,
    paths,
    site: (node) => {
      const sf = node.getSourceFile()
      const path = sf.fileName.replace(/^\//, "")
      const { line, character } = sf.getLineAndCharacterOfPosition(node.getStart(sf))
      return { file: inlinePaths.get(path) ?? path, line: line + 1, column: character + 1 }
    },
  }
}

export const bodyFunctions = (program: DataflowProgram, root: SourceFile): FunctionLikeDeclaration[] => {
  const { ts } = program
  const functions: FunctionLikeDeclaration[] = []
  const visit = (node: Node): void => {
    if ((ts.isFunctionDeclaration(node) || ts.isArrowFunction(node) || ts.isFunctionExpression(node)) && node.body !== undefined) functions.push(node)
    ts.forEachChild(node, visit)
  }
  visit(root)
  return functions
}

export const localModule = (model: ProjectModel, owner: SourceFile, reference: string): string | undefined => {
  const from = owner.fileName.replace(/^\//, "")
  const path = resolveLocalTsImport(from, reference, model.paths)
  return path !== undefined && isCodeRel(path) ? path : undefined
}

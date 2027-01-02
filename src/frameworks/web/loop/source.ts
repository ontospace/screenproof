import type { Node, SourceFile } from "../../../lang/ts"
import { readStyles, styleGapFindings } from "../../../kernel/sources"
import type { SourceBatch, SourceInput } from "../../../standard/define"
import { readCssDocument, type CssDocument } from "../../../extract/css/document"
import type { CssSource } from "../../../extract/css/syntax"
import { resolveLocalTsImport } from "../../../verify/ast-utils"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../../../verify/ts-dataflow"
import { ambient, imports, relativeUrl, type DocumentPlan, type Project, type Script } from "../storage/source"
import { atDocumentOffset, scriptBodies } from "../storage/html-scripts"
import { closedNumberSlots, type ClosedNumberSlot } from "./recurrence"
import { CAUSE, DRIFT, RACE, REJECT, STARVE, type LoopRule } from "./model"

export interface LoopCandidate {
  readonly node: Node
  readonly hostName?: string
  readonly rules: readonly LoopRule[]
}

export interface LoopScene {
  readonly plan: DocumentPlan
  readonly document?: CssDocument
  readonly entry?: string
  readonly wallClock: boolean
  readonly quotient: ReadonlyMap<string, ClosedNumberSlot>
  readonly candidates: readonly LoopCandidate[]
  readonly paths: ReadonlySet<string>
}

export interface LoopProject extends Project {
  readonly loopScenes: readonly LoopScene[]
  readonly digestInput: readonly SourceInput[]
  readonly stylesheets: readonly CssSource[]
}

const triggers = new Map<string, readonly LoopRule[]>([
  ["setTimeout", [RACE, DRIFT, CAUSE, REJECT]],
  ["setInterval", [RACE, DRIFT, CAUSE, REJECT]],
  ["requestAnimationFrame", [RACE, DRIFT, CAUSE, REJECT]],
  ["queueMicrotask", [STARVE, RACE, CAUSE, REJECT]],
  ["MutationObserver", [STARVE, CAUSE]],
  ["ResizeObserver", [STARVE, CAUSE]],
  ["Promise", [REJECT, STARVE, CAUSE]],
  ["then", [REJECT, STARVE, CAUSE]],
  ["catch", [REJECT, STARVE, CAUSE]],
  ["finally", [REJECT, STARVE, CAUSE]],
  ["addEventListener", [RACE, CAUSE, REJECT]],
  ["dispatchEvent", [RACE, CAUSE, REJECT]],
  ["onmessage", [RACE, CAUSE, REJECT]],
  ["MessageChannel", [RACE, CAUSE, REJECT]],
  ["postMessage", [RACE, CAUSE, REJECT]],
  ["fetch", [RACE, CAUSE, REJECT]],
  ["location", [CAUSE]],
  ["localStorage", [CAUSE]],
  ["sessionStorage", [CAUSE]],
  ["now", [DRIFT]],
  ["Date", [DRIFT]],
])

const candidates = async (df: DataflowProgram, input: SourceFile): Promise<LoopCandidate[]> => {
  const { ts } = df
  const pending: { readonly node: Node; readonly checkAmbient: boolean; readonly candidate: LoopCandidate }[] = []
  const hasJsDoc = input.text.includes("screenproof-no-effects")
  const walk = (node: Node): void => {
    if (ts.isIdentifier(node) || ts.isStringLiteralLike(node)) {
      const ids = triggers.get(node.text)
      if (ids !== undefined) {
        const parent = node.parent
        const member = (ts.isPropertyAccessExpression(parent) && parent.name === node) || (ts.isElementAccessExpression(parent) && parent.argumentExpression === node)
        if (member) pending.push({ node, checkAmbient: false, candidate: { node: parent, rules: ids, hostName: node.text } })
        else if (ts.isIdentifier(node)) pending.push({ node, checkAmbient: true, candidate: { node, rules: ids, hostName: node.text } })
      }
    }
    if (ts.isAwaitExpression(node)) pending.push({ node, checkAmbient: false, candidate: { node, rules: [REJECT, CAUSE] } })
    if (hasJsDoc && ts.getJSDocTags(node).some((tag) => tag.tagName.text === "screenproof-no-effects"))
      pending.push({ node, checkAmbient: false, candidate: { node, rules: [CAUSE] } })
    ts.forEachChild(node, walk)
  }
  walk(input)
  const result: LoopCandidate[] = []
  for (const item of pending) {
    if (!item.checkAmbient || (await ambient(df, item.node))) result.push(item.candidate)
  }
  return result
}

interface Page {
  readonly plan: DocumentPlan
  readonly document?: CssDocument
}

const parsePage = (path: string, html: string, asset: Project["asset"], inline: SourceInput[], stylesheet: ReadonlyMap<string, CssSource>): Page => {
  const parsed = readCssDocument({ filePath: path, source: html }, stylesheet, { allowInlineStyle: true, collectText: true })
  if (parsed === undefined) return { plan: { path, scripts: [], incomplete: "The HTML document cannot be lowered into a closed local tree." } }
  const scripts: Script[] = []
  const deferred: Script[] = []
  const text = scriptBodies(html)
  let scriptIndex = 0
  let incomplete: string | undefined
  for (const element of parsed.elements) {
    if (["base", "iframe", "object", "template", "svg"].includes(element.tag) || element.tag.includes("-") || [...element.attributes.keys()].some((name) => name.startsWith("on")))
      incomplete = "The document has external, generated, or inline-handler behavior outside this browser event projection."
    if (element.tag !== "script") continue
    const body = text[scriptIndex++]
    const type = element.attributes.get("type")?.trim().toLowerCase()
    if (type !== undefined && type !== "" && type !== "module" && type !== "text/javascript" && type !== "application/javascript") continue
    const src = element.attributes.get("src")
    if (element.attributes.has("nomodule")) continue
    const module = type === "module"
    if ((src !== undefined || module) && element.attributes.has("async")) {
      incomplete = "An asynchronously loaded HTML script needs document/parser task-order semantics."
      continue
    }
    const reference = src === undefined ? `${path}.screenproof-loop-${scriptIndex}.js` : asset(path, src)
    if (reference === undefined || (src === undefined && body === undefined)) {
      incomplete = "A document script is unavailable in the supplied snapshot."
      continue
    }
    if (src === undefined && body !== undefined) inline.push({ path: reference, code: atDocumentOffset(html, body.start, body.text) })
    const defer = module || (src !== undefined && element.attributes.has("defer"))
    ;(defer ? deferred : scripts).push({ path: reference, module, deferred: defer })
  }
  if ([...scripts, ...deferred].filter((script) => !script.module).length > 1)
    incomplete = "Multiple classic scripts need shared global environment initialization and parser checkpoints."
  return { document: parsed, plan: { path, scripts: [...scripts, ...deferred], ...(incomplete === undefined ? {} : { incomplete }) } }
}

export const lowerProject = async (ctx: SourceBatch): Promise<LoopProject> => {
  const files = new Set(ctx.codeFiles.map(({ path }) => path))
  const dependency: Project["dependency"] = (owner, reference) => resolveLocalTsImport(owner, reference, files)
  const asset: Project["asset"] = (owner, reference) => {
    const path = relativeUrl(owner, reference)
    if (path === undefined) return undefined
    return files.has(path) ? path : dependency(owner, reference)
  }
  const inline: SourceInput[] = []
  const pages: Page[] = []
  const digestInput = [...ctx.codeFiles]
  const styles = await readStyles(ctx.opts)
  const stylesheet = new Map(styles.files.map((file) => [file.filePath, file]))
  for (const path of ctx.opts.project.files) {
    if (!path.endsWith(".html") && !path.endsWith(".htm")) continue
    const html = ctx.opts.project.readFile(path)
    if (html !== undefined) {
      digestInput.push({ path, code: html })
      pages.push(parsePage(path, html, asset, inline, stylesheet))
    }
  }
  digestInput.push(...styles.files.map(({ filePath, source }) => ({ path: filePath, code: source })))
  const scriptUrls = new Map<string, string>()
  const moduleScripts = new Set<string>()
  const documents = new Map<string, DocumentPlan>()
  for (const { plan } of pages) {
    documents.set(plan.path, plan)
    for (const script of plan.scripts) {
      if (!files.has(script.path)) scriptUrls.set(script.path, plan.path)
      if (script.module) moduleScripts.add(script.path)
    }
  }
  for (const item of inline) files.add(item.path)
  const inputs = [...ctx.codeFiles, ...inline].map((file) => (moduleScripts.has(file.path) ? { ...file, code: file.code + "\nexport {};\n" } : file))
  const df = await getOrCreateDataflowProgram(ctx.ts, inputs)
  const scanned = new Map<string, LoopCandidate[]>()
  const links = new Map<string, string[]>()
  const dependencies = new Set<string>()
  for (const file of files) {
    const source = df.getSourceFile(file)
    if (source === undefined) continue
    scanned.set(file, await candidates(df, source))
    const resolved = imports(df, source).flatMap((reference) => dependency(file, reference) ?? [])
    links.set(file, resolved)
    for (const dep of resolved) dependencies.add(dep)
  }
  const visited = new Set<string>()
  const loopScenes: LoopScene[] = []
  const append = async ({ plan, document }: Page, entry?: string): Promise<void> => {
    const paths = new Set<string>([plan.path])
    const walk = (path: string): void => {
      if (visited.has(path) && paths.has(path)) return
      paths.add(path)
      visited.add(path)
      for (const dep of links.get(path) ?? []) walk(dep)
    }
    for (const script of plan.scripts) walk(script.path)
    const selected = [...paths].flatMap((path) => scanned.get(path) ?? [])
    if (selected.length === 0) return
    const wallClock = selected.some(({ hostName }) => hostName === "Date")
    const quotient = await closedNumberSlots(df, paths, scriptUrls)
    loopScenes.push({ plan, paths, wallClock, quotient, candidates: selected, ...(document === undefined ? {} : { document }), ...(entry === undefined ? {} : { entry }) })
  }
  for (const page of pages) await append(page)
  const ordered = [...files].sort((a, b) => Number(dependencies.has(a)) - Number(dependencies.has(b)))
  for (const file of ordered) {
    if (visited.has(file)) continue
    const source = df.getSourceFile(file)
    if (source !== undefined) await append({ plan: { path: file, scripts: [{ path: file, module: df.ts.isExternalModule(source) }] } }, file)
  }
  // Only a page with stylesheets reads styles, so only its rules depend on an unread file.
  const readers = loopScenes.flatMap(({ document, candidates: sites }) => (document === undefined || document.sheets.length === 0 ? [] : sites.flatMap(({ rules }) => rules)))
  if (readers.length > 0) {
    ctx.findings.push(...styleGapFindings(ctx.opts, styles.gaps, readers))
    ctx.trustBoundary.push(...styles.trustBoundary)
  }
  return { df, files, scriptUrls, documents, dependency, asset, digestInput, loopScenes, stylesheets: [...stylesheet.values()], scenes: [] }
}

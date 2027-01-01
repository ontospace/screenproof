import { readCssDocument, type CssDocument } from "../extract/css/document"
import { isStylePath, resolveCssPath } from "../extract/css/paths"
import { readProjectStyles, sassLoadPaths } from "../extract/css/project-styles"
import type { Budget } from "../extract/css/reflow/geometry"
import { parseStylesheets, type CssSource } from "../extract/css/syntax"
import { checkDocument, LayoutResults, visualOrderIds, type VisualOrderRule } from "../extract/css/visual-order/analysis"
import { lowerJsxDocuments } from "../extract/css/visual-order/jsx"
import { styleSource, type StyleSource } from "../extract/css/visual-order/styles"
import { emptyAnalysis, type AnalysisInput, type AnalysisReport } from "../kernel/analysis"
import { compilerAnalysis } from "../kernel/analysis-evidence"
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { isCodeRel, isTsxRel, loadTypeScript } from "../verify/ast-utils"

const htmlFile = (path: string): boolean => path.toLowerCase().endsWith(".html") || path.toLowerCase().endsWith(".htm")

export const appliesToVisualOrder = (project: Pick<ProjectSnapshot, "files">): boolean => project.files.some((path) => htmlFile(path) || isStylePath(path) || isTsxRel(path))

const scopedDocument = (files: ReadonlySet<string> | undefined, doc: CssDocument, styles: StyleSource): boolean => {
  if (files === undefined || files.has(doc.file) || [...styles.paths].some((path) => files.has(path))) return true
  return doc.elements.some(
    (node) =>
      files.has(node.file) ||
      ["src", "poster"].some((key) => {
        const url = node.attributes.get(key)
        const path = url === undefined ? undefined : resolveCssPath(node.file, url)
        return path !== undefined && files.has(path)
      })
  )
}

const trust: Readonly<Record<VisualOrderRule, TrustBoundaryItem>> = {
  "a11y/reading-flow": {
    surface: "a11y/reading-flow",
    reason:
      "Uses finite mounted HTML/JSX states, horizontal writing mode and the configured reading-flow browser profile. Browser or assistive-technology navigation outside those states requires runtime evidence.",
    mitigation: "Replay the reported DOM targets and sequential focus order with the supported browsers and assistive technologies.",
  },
  "a11y/rtl-bidi": {
    surface: "a11y/rtl-bidi",
    reason:
      "Compares ordered author cascades and affine boxes and text-line extents when the document root dir changes. Arbitrary Unicode shaping, replaced pixel painting, live DOM and application locale changes require runtime evidence.",
    mitigation: "Replay the two root directions on the same viewport against the deployed document.",
  },
  "performance/cls-zero": {
    surface: "performance/cls-zero",
    reason:
      "Pairs static rendered frames around intrinsic media settlement and around the swap of each web font, with Chromium's logical starting points, clipping and movement threshold. Asset decoding failures, the metrics of swapped fonts, a swap in the same frame as a media load, app mutations, user input, scrolling and unrelated sources of CLS require runtime evidence.",
    mitigation: "Capture layout-shift entries while real resources settle in the browser.",
  },
}

const orderProperties = new Set([
  "order",
  "flex-flow",
  "flex-direction",
  "reading-flow",
  "reading-order",
  "grid",
  "grid-area",
  "grid-row",
  "grid-column",
  "grid-template-areas",
  "grid-auto-flow",
])
const rtlProperties = new Set(["direction", "unicode-bidi", "writing-mode", "margin", "padding", "inset", "left", "right", "text-align", "float", "clear", "object-position"])

const candidate = (code: VisualOrderRule, property: string): boolean =>
  code === "a11y/reading-flow"
    ? orderProperties.has(property)
    : code === "a11y/rtl-bidi" && (rtlProperties.has(property) || ["margin-", "padding-", "inset-"].some((prefix) => property.startsWith(prefix)))

const run = async (input: AnalysisInput): Promise<AnalysisReport> => {
  const rules = visualOrderIds.filter((id) => input.enabledRuleIds.has(id))
  if (rules.length === 0) return emptyAnalysis()
  const { project } = input
  const paths = [...new Set([...(input.allProjectPaths ?? []), ...project.files])]
  if (!paths.some((path) => htmlFile(path) || isStylePath(path) || isTsxRel(path))) return emptyAnalysis()
  const selected = (path: string): boolean => input.onlyFiles === undefined || input.onlyFiles.has(path)
  const enumerated = new Set(paths)
  const readFile = (path: string): string | undefined => (enumerated.has(path) ? project.readFile(path) : undefined)
  const cap = input.maxStates === undefined ? 1024 : Number.isSafeInteger(input.maxStates) && input.maxStates > 0 ? input.maxStates : 0
  const deadline = input.timeoutMs === undefined ? undefined : globalThis.performance.now() + input.timeoutMs
  const readingFlowSupported = input.options?.get("a11y/reading-flow")?.readingFlowSupported !== false
  const configuration = { readFile, readingFlowSupported }
  const budgets = new Map<VisualOrderRule, Budget>(
    rules.map((rule) => [rule, { remaining: cap, ...(input.signal === undefined ? {} : { signal: input.signal }), ...(deadline === undefined ? {} : { deadline }) }])
  )
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const boundaries = rules.map((rule) => trust[rule])
  const knownStyles = new Set<string>()
  const collect = (out: LayoutResults): void => {
    const { findings: rows, claims } = out.output()
    findings.push(...rows)
    if (input.capHit === undefined) proved.push(...claims)
  }
  const note = (location: string, message: string): void => {
    for (const code of rules) findings.push({ code, location, message, severity: "inconclusive", level: "unverified" })
  }
  if (input.capHit !== undefined) note(project.rootDir, `Project snapshot was truncated by ${input.capHit}.`)
  const compiled = await readProjectStyles({ rootDir: project.rootDir, readFile }, paths, {
    sassLoadPaths: sassLoadPaths(input.options, rules),
    ...(input.signal === undefined ? {} : { signal: input.signal }),
  })
  const available = compiled.files
  boundaries.push(...compiled.trustBoundary)
  const styleFiles = new Map(available.map((sheet) => [sheet.filePath, sheet]))
  const inspect = (document: CssDocument, output: LayoutResults): void => {
    const styles = styleSource(document, available, cap, readingFlowSupported)
    for (const path of styles.paths) knownStyles.add(path)
    if (!scopedDocument(input.onlyFiles, document, styles)) return
    for (const rule of rules) checkDocument(document, styles, rule, output, budgets.get(rule)!, configuration)
  }
  for (const file of paths.filter(htmlFile)) {
    const code = readFile(file)
    if (code === undefined) {
      if (selected(file)) note(file, "HTML source is unavailable from the project snapshot.")
      continue
    }
    const doc: CssSource = { filePath: file, source: code }
    const parseOptions = { allowInlineStyle: true, collectText: true }
    const parsed = readCssDocument(doc, styleFiles, parseOptions)
    if (parsed === undefined) {
      if (selected(file) || [...(input.onlyFiles ?? [])].some(isStylePath)) note(file, "HTML needs a supported standards-mode document and browser tree-construction semantics.")
      continue
    }
    const output = new LayoutResults(file, readingFlowSupported)
    inspect(parsed, output)
    collect(output)
  }
  const tsx = paths.filter(isTsxRel)
  if (tsx.length > 0) {
    const ts = await loadTypeScript()
    if (ts === undefined) for (const file of tsx.filter(selected)) note(file, "The TypeScript parser is unavailable for JSX layout.")
    else {
      const code = paths.filter(isCodeRel).flatMap((path) => {
        const code = readFile(path)
        if (code === undefined && selected(path) && isTsxRel(path)) note(path, "JSX source is unavailable from the project snapshot.")
        return code === undefined ? [] : [{ path, code }]
      })
      const entries = await lowerJsxDocuments(ts, code, styleFiles, {
        maxStates: cap,
        ...(input.signal === undefined ? {} : { signal: input.signal }),
        ...(deadline === undefined ? {} : { deadline }),
        ...(input.onlyFiles === undefined ? {} : { onlyFiles: input.onlyFiles }),
      })
      for (const { file, line, name, issues, documents } of entries) {
        const output = new LayoutResults(`${file}:${line} (${name})`, readingFlowSupported)
        for (const reason of issues) for (const rule of rules) output.issue(rule, reason, reason.reason)
        for (const document of documents) inspect(document, output)
        collect(output)
      }
    }
  }
  for (const sheet of available) {
    if (knownStyles.has(sheet.filePath) || !selected(sheet.filePath)) continue
    const parsed = parseStylesheets([sheet], available)
    for (const code of rules) {
      const first = parsed.rules.find((rule) => rule.declarations.some(({ property }) => candidate(code, property)))
      if (first !== undefined)
        findings.push({
          code,
          location: `${first.file}:${first.line}`,
          severity: "inconclusive",
          level: "unverified",
          message: "The stylesheet has no resolved HTML or JSX render tree for this layout check.",
        })
    }
  }
  const key = (row: ReceiptFinding): string => JSON.stringify([row.code, row.location, row.message, row.severity, row.counterexample])
  return { findings: [...new Map(findings.map((row) => [key(row), row])).values()], proved, trustBoundary: boundaries, coveredRuleIds: new Set(rules) }
}

export const visualOrderAnalysis = compilerAnalysis({ phase: "extract", run })

import { canKeyboardFocus, documentElementId, type CssDocument, type DocumentElement } from "../extract/css/document"
import { describeMedia } from "../extract/css/media"
import { isStylePath } from "../extract/css/paths"
import { readProjectStyles, sassLoadPaths } from "../extract/css/project-styles"
import type { CssSite, CssSource } from "../extract/css/syntax"
import { decideLayout, type LayoutDecision } from "../extract/css/reflow/decision"
import { layoutDocument } from "../extract/css/reflow/flow"
import { budgetIssue, exploreGeometry, type Budget, type Geometry } from "../extract/css/reflow/geometry"
import { buildObligations, criticalRule, expansionRule, reflowRule, reflowRuleIds, type LayoutSite, type ReflowRule } from "../extract/css/reflow/obligations"
import { prepareDocument, readLayoutDocument, screenStates, styleAccess, type DocumentModel, type ScreenState } from "../extract/css/reflow/source"
import { ElementStyles } from "../extract/css/reflow/styles"
import { gridFlow } from "../extract/css/visual-order/grid"
import { lowerJsxDocuments } from "../extract/css/visual-order/jsx"
import { intrinsicFor, mediaInputs, type MediaInput } from "../extract/css/visual-order/media"
import { isCodeRel, isTsxRel, loadTypeScript } from "../verify/ast-utils"
import { compilerAnalysis } from "../kernel/analysis-evidence"
import { emptyAnalysis, type Analysis, type AnalysisInput, type AnalysisReport } from "../kernel/analysis"
import { computeDigest, mintEngineReceipt, type EngineReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"

const extension = (file: string): string => file.slice(file.lastIndexOf(".")).toLowerCase()
const isCss = isStylePath
const isHtml = (file: string): boolean => [".html", ".htm"].includes(extension(file))
const isComponent = (file: string): boolean => [".jsx", ".tsx", ".vue", ".svelte"].includes(extension(file))
export const appliesToReflow = (project: { readonly files: readonly string[] }): boolean => project.files.some((file) => isCss(file) || isHtml(file) || isComponent(file))

const property: Readonly<Record<ReflowRule, string>> = {
  [expansionRule]: "Rendered text remains available under the configured inline advance expansion",
  [reflowRule]: "The rendered site reflows at 320 CSS pixels without viewport horizontal overflow or clipped controls",
  [criticalRule]: "The identified critical field remains available without clipping or truncation",
}

const location = (site: CssSite): string => `${site.file}:${site.line}`
const subject = (site: LayoutSite): string => `${location(site.node)} (${site.subject})`
const incomplete = (code: ReflowRule, where: string, message: string): ReceiptFinding => ({ code, location: where, message, severity: "inconclusive", level: "unverified" })

const trustBoundary = (code: ReflowRule): TrustBoundaryItem => ({
  surface: code,
  reason:
    code === reflowRule
      ? "The source model constrains a 320 CSS-pixel content viewport, equivalent to a 1280 CSS-pixel page at 400% zoom. Local scrolling remains available on its scrollable side. Box geometry uses a standards-mode desktop user-agent profile with overlay scrollbars. Media lengths in em and rem use an initial font size of 16px."
      : code === expansionRule
        ? "The source model varies shaped inline advances from their original size through the configured factor over 320–2560 CSS-pixel widths. Source text, available break opportunities, and font settings determine layout. Translation content, dynamic renderers, and browser shaping can require rendered metrics."
        : "Critical subjects come from explicit data-screenproof-critical markup or Schema.org checkout price fields. The source model covers 320–2560 CSS-pixel widths with the captured author cascade. Business meaning and text not present in the document require a supplied model.",
  mitigation: "Supply a complete static document and local stylesheets. Use an explicit geometry contract or a rendered observation for unresolved browser behavior.",
})

const describeState = ({ focused, interaction }: ScreenState): Readonly<Record<string, string | boolean>> => ({
  ...(focused === undefined ? {} : { focused: documentElementId(focused), focusVisible: interaction?.focusVisible !== false }),
  ...(interaction?.hovered === undefined ? {} : { hovered: documentElementId(interaction.hovered) }),
  ...(interaction?.pressed === undefined ? {} : { pressed: documentElementId(interaction.pressed) }),
})

const canRefuteInteraction = (state: ScreenState, baseline: (node: DocumentElement) => import("../extract/css/values").StyleValues, geometry: Geometry): boolean => {
  if (state.interaction?.hovered !== undefined || state.interaction?.pressed !== undefined || state.interaction?.focusVisible === false) return false
  if (state.focused === undefined) return true
  if (!canKeyboardFocus(state.focused)) return false
  const resting = new ElementStyles(geometry, baseline)
  if (!resting.text(state.focused).visibility) return false
  for (let node: DocumentElement | undefined = state.focused; node !== undefined; node = node.parent) if (resting.display(node) === "none") return false
  return true
}

type RenderInputs = Readonly<Record<string, string | number | boolean>>

const eventFinding = (
  code: ReflowRule,
  decision: LayoutDecision,
  environment: string,
  state: ScreenState,
  expansion: number,
  interactionKnown: boolean,
  renderInputs?: RenderInputs
): ReceiptFinding => {
  if (decision.kind === "issue") {
    return incomplete(code, decision.goal === undefined ? environment : subject(decision.goal.site), `${decision.reason} [${environment}]`)
  }
  const { goal, assignment, spec, constraints, inlineAdvances } = decision
  if (!interactionKnown) return incomplete(code, subject(goal.site), "The modeled clipping depends on an interaction that needs actual focus or pointer hit-testing evidence.")
  const { category, container, value } = goal
  const counterexample = JSON.stringify({
    viewport: { vw: assignment.vw, vh: assignment.vh },
    environment,
    interaction: describeState(state),
    ...(renderInputs === undefined ? {} : { renderInputs }),
    expansionFactor: expansion,
    inlineAdvances,
    target: goal.site.subject,
    targetOrder: goal.site.node.order,
    container,
    kind: category,
    ...(value === undefined ? {} : { text: value }),
    assignment,
    violated: goal.atom.id,
  })
  return {
    code,
    location: subject(goal.site),
    message: `${goal.site.subject} can suffer ${category} at ${container}.`,
    severity: "error",
    level: "interval-proved",
    counterexample,
    receipt: mintEngineReceipt({
      ruleId: code,
      engine: "interval",
      status: "sat",
      projection: "violated",
      assertionCount: 1,
      queryDigest: computeDigest(JSON.stringify(["css-affine-layout-v1", spec, counterexample])),
    }),
    meta: { constraints, spec },
  }
}

const checkDocument = (
  model: DocumentModel,
  code: ReflowRule,
  factor: number,
  budget: Budget,
  media: readonly MediaInput[],
  renderInputs?: RenderInputs
): { readonly findings: readonly ReceiptFinding[]; readonly proved: readonly ReceiptClaim[] } => {
  const document = model.document
  const findings: ReceiptFinding[] = model.issues.map((issue) => incomplete(code, location(issue), issue.message))
  if (findings.length > 0) return { findings, proved: [] }
  const found = new Map<string, ReceiptFinding>()
  const sites = new Map<string, { readonly site: LayoutSite; readonly receipts: EngineReceipt[] }>()
  const sourceDigest = computeDigest(
    JSON.stringify([document.elements.map((node) => [node.file, node.line, node.tag, node.parent?.order, [...node.attributes], document.text?.get(node)]), model.sheet])
  )
  let blocked = false
  const loaded = (1n << BigInt(media.length)) - 1n
  const keep = (finding: ReceiptFinding): void => {
    const key = JSON.stringify([finding.location, finding.severity, finding.message.split(" [")[0]])
    if (!found.has(key)) found.set(key, finding)
  }
  for (const environment of model.media.environments) {
    if (code === reflowRule && (environment.width.lo === environment.width.hi ? environment.width.lo !== 320 : 320 <= environment.width.lo || 320 >= environment.width.hi)) continue
    if (code !== reflowRule && (environment.width.hi < 320 || environment.width.lo > 2560)) continue
    for (const state of screenStates(model)) {
      const stop = budgetIssue(budget)
      if (stop !== undefined) {
        keep(incomplete(code, document.file, stop))
        blocked = true
        break
      }
      const display = describeMedia(environment)
      const values = styleAccess(model, environment, state)
      const resting = state.focused === undefined ? values : styleAccess(model, environment, {})
      exploreGeometry(
        document.root,
        environment,
        budget,
        code === reflowRule ? 320 : undefined,
        (geometry) => {
          const styles = new ElementStyles(geometry, values, model.fonts)
          const vertical = model.usesVerticalClip || code !== reflowRule
          const scene = layoutDocument(document, styles, {
            expansionFactor: factor,
            vertical,
            grid: gridFlow,
            intrinsicMedia: intrinsicFor(geometry, media, loaded),
            ...(code === reflowRule ? { nativeContents: "outer" } : {}),
          })
          if (scene === undefined) return undefined
          return buildObligations(document, scene, styles, code, vertical)
        },
        (obligations, geometry) => {
          if (obligations === undefined) return
          const { findings: decisions, verified } = decideLayout(obligations, geometry, code, [sourceDigest, display, describeState(state), factor, renderInputs])
          const interruption = budgetIssue({ ...budget, remaining: 1 })
          if (interruption !== undefined) {
            blocked = true
            keep(incomplete(code, document.file, interruption))
            return
          }
          const exposed = decisions.some((decision) => decision.kind === "refutation")
          const known = !exposed || canRefuteInteraction(state, resting, geometry)
          for (const decision of decisions) {
            if (decision.kind === "issue" && decision.goal === undefined) {
              blocked = true
              keep(incomplete(code, document.file, decision.reason))
            } else keep(eventFinding(code, decision, display, state, factor, known, renderInputs))
          }
          for (const { site, receipt } of verified) {
            const key = subject(site)
            const tracked = sites.get(key)
            if (tracked === undefined) sites.set(key, { site, receipts: [receipt] })
            else tracked.receipts.push(receipt)
          }
        },
        (site, reason) => {
          blocked = true
          keep(incomplete(code, location(site), `${reason} [${display}]`))
        }
      )
    }
    if (blocked && budgetIssue(budget) !== undefined) break
  }

  findings.push(...found.values())
  const unproved = new Set(findings.map((finding) => finding.location))
  const proved: ReceiptClaim[] = []
  if (!blocked) {
    for (const [where, { site, receipts }] of sites) {
      if (unproved.has(where)) continue
      proved.push({
        ruleId: code,
        level: "interval-proved",
        file: site.node.file,
        line: site.node.line,
        subject: where,
        property: property[code],
        detail: `${receipts.length} feasible affine layout cases across the screen media and modeled interaction states.${renderInputs === undefined ? "" : " The checked initial JSX render uses captured props, styles and a standard document host."}${code === expansionRule ? ` Text advance multiplier 1–${factor}.` : ""}`,
        receipts,
      })
    }
  }
  return { findings, proved }
}

const run = async (input: AnalysisInput): Promise<AnalysisReport> => {
  const enabled = reflowRuleIds.filter((id) => input.enabledRuleIds.has(id))
  if (enabled.length === 0 || !appliesToReflow(input.project)) return emptyAnalysis()
  const coveredRuleIds = new Set(enabled)
  const trust = enabled.map(trustBoundary)
  const allPaths = [...new Set([...(input.allProjectPaths ?? []), ...input.project.files])]
  const scope = (path: string): boolean => input.onlyFiles === undefined || input.onlyFiles.has(path)
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const unavailable = (path: string, message: string): void => {
    for (const code of enabled) findings.push(incomplete(code, path, message))
  }
  if (input.capHit !== undefined) {
    unavailable(input.project.rootDir, `The project snapshot is incomplete after reaching ${input.capHit}.`)
    return { findings, proved, trustBoundary: trust, coveredRuleIds }
  }
  const read = (path: string): CssSource[] => {
    const source = input.project.readFile(path)
    if (source !== undefined) return [{ filePath: path, source }]
    if (scope(path)) unavailable(path, "The required source file is unavailable in the project snapshot.")
    return []
  }
  const styles = await readProjectStyles(input.project, allPaths, {
    sassLoadPaths: sassLoadPaths(input.options, enabled),
    ...(input.signal === undefined ? {} : { signal: input.signal }),
  })
  const css = styles.files
  trust.push(...styles.trustBoundary)
  for (const path of styles.unavailable) if (scope(path)) unavailable(path, "The required source file is unavailable in the project snapshot.")
  const available = new Map(css.map((file) => [file.filePath.startsWith("./") ? file.filePath.slice(2) : file.filePath, file]))
  const bound = input.maxStates ?? 2048
  const limit = Number.isFinite(bound) ? Math.max(1, Math.min(16_384, Math.floor(bound))) : 2048
  const budgets = new Map<ReflowRule, Budget>(
    enabled.map((id) => [
      id,
      {
        remaining: limit,
        ...(input.signal === undefined ? {} : { signal: input.signal }),
        ...(input.timeoutMs === undefined ? {} : { deadline: globalThis.performance.now() + input.timeoutMs }),
      },
    ])
  )
  const rawFactor = input.options?.get(expansionRule)?.expansionFactor ?? 1.4
  const factor = typeof rawFactor === "number" && Number.isFinite(rawFactor) && rawFactor >= 1 && rawFactor <= 2.5 ? rawFactor : undefined
  if (enabled.includes(expansionRule) && factor === undefined)
    findings.push(incomplete(expansionRule, input.project.rootDir, "expansionFactor must be a number between 1 and 2.5."))
  const analyze = (document: CssDocument, renderInputs?: RenderInputs): { findings: ReceiptFinding[]; proved: ReceiptClaim[] } => {
    const output = { findings: [] as ReceiptFinding[], proved: [] as ReceiptClaim[] }
    const model = prepareDocument(document, css, limit)
    const referenced = model.rules.some(({ file, entry }) => scope(file) || (entry !== undefined && scope(entry))) || document.sheets.some(({ filePath }) => scope(filePath))
    if (renderInputs === undefined && !scope(document.file) && !referenced) return output
    const media = mediaInputs(document, (path) => input.project.readFile(path))
    for (const code of enabled) {
      if (code === expansionRule && factor === undefined) continue
      const report = checkDocument(model, code, code === expansionRule ? factor! : 1, budgets.get(code)!, media, renderInputs)
      output.findings.push(...report.findings)
      output.proved.push(...report.proved)
    }
    return output
  }
  const html = allPaths.filter(isHtml).flatMap(read)
  for (const source of html) {
    const document = readLayoutDocument(source, available)
    if (document === undefined) {
      if (scope(source.filePath)) unavailable(source.filePath, "The supplied HTML needs rendered tree evidence to establish its layout.")
      continue
    }
    const report = analyze(document)
    findings.push(...report.findings)
    proved.push(...report.proved)
  }
  const components = allPaths.filter(isTsxRel)
  const unloweredComponent = allPaths.find((path) => scope(path) && [".vue", ".svelte"].includes(extension(path)))
  if (unloweredComponent !== undefined) unavailable(unloweredComponent, "This component source needs its rendered DOM and stylesheet snapshot.")
  if (components.length > 0 && (input.onlyFiles === undefined || [...input.onlyFiles].some((path) => isCodeRel(path) || isCss(path)))) {
    const ts = await loadTypeScript()
    if (ts === undefined) unavailable(components[0]!, "The JSX compiler is unavailable, so the component DOM cannot be lowered.")
    else {
      const code = allPaths.filter(isCodeRel).flatMap((path) => read(path).map((entry) => ({ path, code: entry.source })))
      const roots = await lowerJsxDocuments(ts, code, available, {
        maxStates: limit,
        ...(input.signal === undefined ? {} : { signal: input.signal }),
        ...(input.onlyFiles === undefined ? {} : { onlyFiles: input.onlyFiles }),
        ...(input.timeoutMs === undefined ? {} : { deadline: globalThis.performance.now() + input.timeoutMs }),
      })
      for (const entry of roots) {
        for (const issue of entry.issues) unavailable(location(issue), issue.reason)
        const reports = entry.documents.map((mounted) => analyze({ ...mounted, textIsDecoded: true }, mounted.inputs))
        const entryFindings = reports.flatMap((report) => report.findings)
        findings.push(...entryFindings)
        if (entry.issues.length !== 0 || entryFindings.some(({ severity }) => severity === "inconclusive")) continue
        const blocked = new Set(entryFindings.map((finding) => JSON.stringify([finding.code, finding.location])))
        const unique = new Map<string, ReceiptClaim>()
        for (const claim of reports.flatMap((report) => report.proved)) {
          const key = JSON.stringify([claim.ruleId, claim.subject])
          const prior = unique.get(key)
          if (prior === undefined) unique.set(key, claim)
          else unique.set(key, { ...claim, receipts: [...(prior.receipts ?? []), ...(claim.receipts ?? [])] })
        }
        for (const [key, claim] of unique) if (!blocked.has(key)) proved.push(claim)
      }
      if (roots.length === 0 && html.length === 0) {
        const owner = components.find(scope)
        if (owner !== undefined) unavailable(owner, "No rendered JSX document could be established from the requested sources.")
      }
    }
  } else if (html.length === 0 && components.length === 0) {
    const site = input.project.files.find((path) => scope(path) && (isCss(path) || isHtml(path) || isComponent(path)))
    if (site !== undefined) unavailable(site, "The CSS layout rules need a rendered document to bind style, text, and containing blocks.")
  }
  return { findings, proved, trustBoundary: trust, coveredRuleIds }
}

export const reflowAnalysis: Analysis = compilerAnalysis({
  phase: "extract",
  run,
})

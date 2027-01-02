import { compilerAnalysis } from "../kernel/analysis-evidence"
import { checkContrast } from "../check/color/contrast"
import { analyzeMotionFlash } from "../check/motion/flash"
import { lowerCssBundle, lowerCssDocumentFocus } from "../extract/css"
import { checkCssFocusClearance, cssFocusLocation } from "../extract/css/focus"
import { caseId, type CssRuleKind } from "../extract/css/model"
import { isStyledComponent, isStylePath } from "../extract/css/paths"
import { readProjectStyles, sassLoadPaths } from "../extract/css/project-styles"
import { parseStylesheets } from "../extract/css/syntax"
import { emptyAnalysis, type Analysis, type AnalysisReport } from "../kernel/analysis"
import type { RuleDiagnostic } from "../kernel/types"
import type { ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"

export const cssRuleIds = {
  contrast: "a11y/contrast",
  motion: "a11y/motion-flash",
  focus: "a11y/focus-not-obscured",
} as const
type ColorScheme = "light" | "dark"
type CssRuleId = (typeof cssRuleIds)[CssRuleKind]

const isCss = (file: string): boolean => isStylePath(file) || isStyledComponent(file)
const isHtml = (file: string): boolean => /\.html?$/i.test(file)
export const appliesToCss = (project: { readonly files: readonly string[] }): boolean => project.files.some(isCss)
export const appliesToCssGeometry = (project: { readonly files: readonly string[] }): boolean => project.files.some((file) => isCss(file) || isHtml(file))

const fromDiagnostic = (code: CssRuleId, diagnostic: RuleDiagnostic, counterexample?: string): ReceiptFinding => ({
  code,
  location: diagnostic.location,
  message: diagnostic.message,
  severity: diagnostic.severity === "inconclusive" ? "inconclusive" : diagnostic.severity === "error" ? "error" : "warning",
  level: diagnostic.proofLevel ?? "unverified",
  ...(counterexample === undefined && diagnostic.counterexample === undefined ? {} : { counterexample: diagnostic.counterexample ?? counterexample! }),
})

const cssAnalysis: Analysis = {
  phase: "extract",
  run: async (options): Promise<AnalysisReport> => {
    const kinds = new Set((Object.keys(cssRuleIds) as CssRuleKind[]).filter((kind) => options.enabledRuleIds.has(cssRuleIds[kind])))
    if (kinds.size === 0 || !(appliesToCss(options.project) || (kinds.has("focus") && appliesToCssGeometry(options.project)))) return Promise.resolve(emptyAnalysis())
    const paths = [...new Set([...(options.allProjectPaths ?? []), ...options.project.files])]
    const findings: ReceiptFinding[] = []
    const proved: ReceiptClaim[] = []
    const trustBoundary: TrustBoundaryItem[] = []
    const coveredRuleIds = new Set([...kinds].map((kind) => cssRuleIds[kind]))
    const styles = await readProjectStyles(options.project, paths, {
      components: true,
      sassLoadPaths: sassLoadPaths(options.options, coveredRuleIds),
      ...(options.signal === undefined ? {} : { signal: options.signal }),
    })
    trustBoundary.push(...styles.trustBoundary)
    const unread = (location: string, message: string): void => {
      for (const code of coveredRuleIds) findings.push({ code, location, severity: "inconclusive", level: "unverified", message })
    }
    for (const path of styles.unavailable) unread(path, "CSS source is unavailable.")
    for (const path of styles.unusedPartials) unread(path, "No stylesheet entry loads this Sass partial, so its rules were not checked.")
    const present = [...styles.files, ...styles.components.filter(({ scoped }) => !scoped).flatMap(({ sheets }) => sheets)]
    if (options.capHit !== undefined)
      for (const code of coveredRuleIds)
        findings.push({
          code,
          location: options.project.rootDir,
          severity: "inconclusive",
          level: "unverified",
          message: `Project snapshot was truncated by ${options.capHit}.`,
        })
    const bundleOptions = {
      rules: kinds,
      knownFileOrder: false,
      ...(options.maxStates === undefined ? {} : { maxStates: options.maxStates }),
      ...(options.signal === undefined ? {} : { signal: options.signal }),
    }
    const shared = lowerCssBundle(present, bundleOptions)
    const report = { contrast: [...shared.contrast], motion: [...shared.motion], focus: [...shared.focus], incomplete: [...shared.incomplete] }
    for (const { file, sheets, scoped } of styles.components) {
      if (!scoped) continue
      // Scoped rules see the shared stylesheets, but never the scoped rules of another component.
      const own = new Set([file, ...parseStylesheets(sheets, present).rules.map((rule) => rule.file)])
      const local = lowerCssBundle([...present, ...sheets], bundleOptions)
      report.contrast.push(...local.contrast.filter(({ site }) => own.has(site.file)))
      report.motion.push(...local.motion.filter(({ site }) => own.has(site.file)))
      report.focus.push(...local.focus.filter(({ site }) => own.has(site.file)))
      report.incomplete.push(...local.incomplete.filter((issue) => own.has(issue.file)))
    }
    const checked = new Map<CssRuleId, number>()
    const executed = (code: CssRuleId, count = 1): void => {
      checked.set(code, (checked.get(code) ?? 0) + count)
    }
    // One scheme can pass while the other fails, so each contrast finding keeps the scheme of its case.
    const schemeOf = new Map<ReceiptFinding, ColorScheme>()
    const addContrast = (finding: ReceiptFinding, scheme: ColorScheme | undefined): void => {
      findings.push(finding)
      if (scheme !== undefined) schemeOf.set(finding, scheme)
    }
    for (const { rule, file, line, selector, environment, colorScheme, message } of report.incomplete)
      addContrast(
        {
          code: cssRuleIds[rule],
          location: `${file}:${line}${selector === undefined ? "" : ` (${selector})`}`,
          severity: "inconclusive",
          level: "unverified",
          message: environment === undefined ? message : `${message} [${environment}]`,
        },
        rule === "contrast" ? colorScheme : undefined
      )

    const configured = (options.options?.get(cssRuleIds.contrast) ?? {}) as { readonly minRatio?: number; readonly mode?: "wcag21" | "apca"; readonly minLc?: number }
    for (const contrast of report.contrast) {
      const { input, site, textSize } = contrast
      const result = checkContrast({
        ...input,
        ...(configured.minRatio === undefined ? {} : { minRatio: configured.minRatio }),
        ...(configured.mode === "apca" ? { includeApca: true } : {}),
        ...(configured.minLc === undefined ? {} : { minApcaLc: configured.minLc }),
      })
      executed(cssRuleIds.contrast)
      const { ratio } = result
      if (textSize === "unknown" && configured.minRatio === undefined && ratio.hi >= 3 && ratio.lo < 4.5) {
        addContrast(
          {
            code: cssRuleIds.contrast,
            location: input.id,
            severity: "inconclusive",
            level: "unverified",
            message: "The contrast depends on the computed text size and weight. The large-text threshold cannot be selected from the CSS evidence.",
            meta: { ratio, environment: site.environment, selectorMatch: site.match },
          },
          site.colorScheme
        )
      } else
        for (const diagnostic of result.diagnostics) {
          addContrast(
            fromDiagnostic(
              cssRuleIds.contrast,
              diagnostic,
              diagnostic.severity === "error"
                ? JSON.stringify({ foreground: input.foreground, background: input.background, ratio, environment: site.environment, selectorMatch: site.match })
                : undefined
            ),
            site.colorScheme
          )
        }
    }

    for (const animation of report.motion) {
      const { site, reducedMotion, tracks, running, inactive } = animation
      for (const reason of animation.incomplete)
        findings.push({
          code: cssRuleIds.motion,
          location: caseId(site),
          severity: "inconclusive",
          level: "unverified",
          message: `${reason} [${site.environment}]`,
        })
      if (inactive) executed(cssRuleIds.motion)
      if (reducedMotion && running.length > 0) {
        findings.push({
          code: cssRuleIds.motion,
          location: caseId(site),
          severity: "error",
          level: "static-ir-proved",
          message: `The reduced-motion cascade still runs ${running.map(({ name }) => `'${name}'`).join(", ")}.`,
          counterexample: JSON.stringify({ environment: site.environment, selectorMatch: site.match, animation: running }),
        })
      }
      for (const track of tracks) {
        const result = analyzeMotionFlash(track.spec)
        executed(cssRuleIds.motion)
        for (const diagnostic of result.diagnostics) {
          const converted = fromDiagnostic(cssRuleIds.motion, diagnostic)
          findings.push({ ...converted, meta: { environment: site.environment, selectorMatch: site.match, animationTrack: track.property, trajectory: track.spec } })
        }
      }
    }

    for (const focus of report.focus) {
      const decision = checkCssFocusClearance(focus)
      executed(cssRuleIds.focus, decision.checked)
      if (decision.status !== "proved")
        findings.push({
          code: cssRuleIds.focus,
          location: cssFocusLocation(focus),
          severity: decision.status === "refuted" ? "warning" : "inconclusive",
          level: decision.status === "refuted" ? "interval-proved" : "unverified",
          message: decision.message ?? "Could not establish root scroll alignment clearance.",
          ...(decision.counterexample === undefined ? {} : { counterexample: decision.counterexample }),
          meta: { environment: focus.site.environment, selectorMatch: focus.site.match, constraints: decision.constraints },
        })
    }

    if (kinds.has("focus")) {
      const html = paths.filter(isHtml).flatMap((filePath) => {
        const source = options.project.readFile(filePath)
        return source === undefined ? [] : [{ filePath, source }]
      })
      const traced = lowerCssDocumentFocus(html, present, {
        ...(options.maxStates === undefined ? {} : { maxStates: options.maxStates }),
        ...(options.signal === undefined ? {} : { signal: options.signal }),
      })
      for (const issue of traced.incomplete)
        findings.push({
          code: cssRuleIds.focus,
          location: `${issue.file}:${issue.line}${issue.selector === undefined ? "" : ` (${issue.selector})`}`,
          severity: "inconclusive",
          level: "unverified",
          message: issue.message,
        })
      for (const decision of traced.decisions) {
        const location = `${decision.document}:${decision.line} (${decision.target} under ${decision.overlay})`
        if (
          decision.status === "proved" &&
          !traced.incomplete.some((issue) => issue.file === decision.document) &&
          !traced.decisions.some((other) => other.document === decision.document && other.target === decision.target && other.status !== "proved")
        ) {
          const related = traced.decisions.filter((other) => other.document === decision.document && other.target === decision.target && other.overlay === decision.overlay)
          if (related[0] === decision)
            proved.push({
              ruleId: cssRuleIds.focus,
              file: decision.document,
              line: decision.line,
              subject: location,
              level: "interval-proved",
              property: "The fixed focused component retains visible area outside the modeled overlay",
              detail: `${related.length} screen media cases with the complete focused box in the viewport, in modeled static keyboard focus.`,
            })
        } else if (decision.status !== "proved")
          findings.push({
            code: cssRuleIds.focus,
            location,
            message: decision.message,
            severity: decision.status === "refuted" ? "error" : "inconclusive",
            level: decision.status === "refuted" ? "interval-proved" : "unverified",
            ...(decision.witness === undefined ? {} : { counterexample: JSON.stringify({ viewport: decision.witness, target: decision.target, overlay: decision.overlay }) }),
            meta: { environment: decision.environment, constraints: decision.constraints },
          })
      }
    }

    const addClaim = (code: CssRuleId, property: string, detail: string, level: ProofLevel): void => {
      const count = checked.get(code) ?? 0
      if (count === 0 || findings.some((finding) => finding.code === code)) return
      proved.push({ ruleId: code, subject: code, property, level, detail: `${count} evaluated CSS cases. ${detail}` })
    }
    const contrastProperty = "Contrast of computed CSS text paint over its modeled backdrop"
    const contrastDetail = "Outward-rounded sRGB contrast intervals over the author cascade, screen media and selector states."
    const schemes = [...new Set(report.contrast.flatMap(({ site }) => site.colorScheme ?? []))]
    if (new Set([...schemes, ...schemeOf.values()]).size < 2) addClaim(cssRuleIds.contrast, contrastProperty, contrastDetail, "interval-proved")
    else
      for (const scheme of schemes) {
        const count = report.contrast.filter(({ site }) => site.colorScheme === scheme).length
        if (findings.some((finding) => finding.code === cssRuleIds.contrast && (schemeOf.get(finding) ?? scheme) === scheme)) continue
        proved.push({
          ruleId: cssRuleIds.contrast,
          subject: `${cssRuleIds.contrast} (${scheme} color scheme)`,
          property: contrastProperty,
          level: "interval-proved",
          detail: `${count} evaluated CSS cases with prefers-color-scheme: ${scheme}. ${contrastDetail}`,
        })
      }
    addClaim(
      cssRuleIds.motion,
      "CSS animation flash windows and reduced-motion cascade",
      "Outward-rounded color thresholds, bounded transition windows, and resolved animation lists.",
      "interval-proved"
    )
    addClaim(
      cssRuleIds.focus,
      "Root scroll alignment clears the declared pinned edge bands",
      "Exact affine geometry over screen viewport cells, when CSS creates the modeled fixed or pinned sticky band and scrolling aligns a target to the root padding edge.",
      "interval-proved"
    )

    for (const kind of kinds) {
      const code = cssRuleIds[kind]
      trustBoundary.push({
        surface: code,
        reason:
          kind === "focus"
            ? "CSS edge clearance describes root scroll alignment. Actual focused target boxes, paint order, containing blocks, and scrollbar geometry depend on the rendered document."
            : kind === "motion"
              ? "CSS cases model individual author animation trajectories for matched elements. Screen area, dynamic script, and composited page rendering require runtime evidence."
              : "CSS cases assume the supplied author stylesheets are loaded, and an initial font size of 16px for media lengths in em and rem. Actual text, inline styles, user styles, and surrounding paint depend on the rendered document.",
        mitigation: "Supply a rendered document or an explicit portable model for the remaining behavior.",
      })
    }
    const deduped = new Map<string, { readonly finding: ReceiptFinding; readonly schemes: Set<ColorScheme> }>()
    for (const finding of findings) {
      const key = JSON.stringify([finding.code, finding.location, finding.severity, finding.message.replace(/ \[(?:[^\]]+)\]$/, "")])
      const entry = deduped.get(key) ?? { finding, schemes: new Set<ColorScheme>() }
      deduped.set(key, entry)
      const scheme = schemeOf.get(finding)
      if (scheme !== undefined) entry.schemes.add(scheme)
    }
    const modeled = new Set([...schemes, ...schemeOf.values()])
    const unique = [...deduped.values()].map(({ finding, schemes: [only, other] }) =>
      modeled.size < 2 || only === undefined || other !== undefined ? finding : { ...finding, message: `${finding.message} This result applies to the ${only} color scheme.` }
    )
    return Promise.resolve({ findings: unique, proved, trustBoundary, coveredRuleIds })
  },
}

export const cssSourceAnalysis = compilerAnalysis(cssAnalysis)

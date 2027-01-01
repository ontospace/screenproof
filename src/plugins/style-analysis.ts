import { compilerAnalysis } from "../kernel/analysis-evidence"
import { checkContrast } from "../check/color/contrast"
import { analyzeMotionFlash } from "../check/motion/flash"
import { lowerCssBundle, lowerCssDocumentFocus } from "../extract/css"
import { checkCssFocusClearance, cssFocusLocation } from "../extract/css/focus"
import { caseId, type CssRuleKind } from "../extract/css/model"
import { emptyAnalysis, type Analysis, type AnalysisReport } from "../kernel/analysis"
import type { RuleDiagnostic } from "../kernel/types"
import type { ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"

export const cssRuleIds = {
  contrast: "a11y/contrast",
  motion: "a11y/motion-flash",
  focus: "a11y/focus-not-obscured",
} as const
type CssRuleId = (typeof cssRuleIds)[CssRuleKind]

const isCss = (file: string): boolean => /\.css$/i.test(file)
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
    const files = paths.filter(isCss)
    const findings: ReceiptFinding[] = []
    const proved: ReceiptClaim[] = []
    const trustBoundary: TrustBoundaryItem[] = []
    const coveredRuleIds = new Set([...kinds].map((kind) => cssRuleIds[kind]))
    const present = files.flatMap((filePath) => {
      const source = options.project.readFile(filePath)
      if (source !== undefined) return [{ filePath, source }]
      for (const code of coveredRuleIds) findings.push({ code, location: filePath, severity: "inconclusive", level: "unverified", message: "CSS source is unavailable." })
      return []
    })
    if (options.capHit !== undefined)
      for (const code of coveredRuleIds)
        findings.push({
          code,
          location: options.project.rootDir,
          severity: "inconclusive",
          level: "unverified",
          message: `Project snapshot was truncated by ${options.capHit}.`,
        })
    const report = lowerCssBundle(present, {
      rules: kinds,
      knownFileOrder: false,
      ...(options.maxStates === undefined ? {} : { maxStates: options.maxStates }),
      ...(options.signal === undefined ? {} : { signal: options.signal }),
    })
    const checked = new Map<CssRuleId, number>()
    const executed = (code: CssRuleId, count = 1): void => {
      checked.set(code, (checked.get(code) ?? 0) + count)
    }
    for (const { rule, file, line, selector, environment, message } of report.incomplete)
      findings.push({
        code: cssRuleIds[rule],
        location: `${file}:${line}${selector === undefined ? "" : ` (${selector})`}`,
        severity: "inconclusive",
        level: "unverified",
        message: environment === undefined ? message : `${message} [${environment}]`,
      })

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
        findings.push({
          code: cssRuleIds.contrast,
          location: input.id,
          severity: "inconclusive",
          level: "unverified",
          message: "The contrast depends on the computed text size and weight. The large-text threshold cannot be selected from the CSS evidence.",
          meta: { ratio, environment: site.environment, selectorMatch: site.match },
        })
      } else
        for (const diagnostic of result.diagnostics) {
          findings.push(
            fromDiagnostic(
              cssRuleIds.contrast,
              diagnostic,
              diagnostic.severity === "error"
                ? JSON.stringify({ foreground: input.foreground, background: input.background, ratio, environment: site.environment, selectorMatch: site.match })
                : undefined
            )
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
    addClaim(
      cssRuleIds.contrast,
      "Contrast of computed CSS text paint over its modeled backdrop",
      "Outward-rounded sRGB contrast intervals over the author cascade, screen media and selector states.",
      "interval-proved"
    )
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
              : "CSS cases assume the supplied author stylesheets are loaded. Actual text, inline styles, user styles, and surrounding paint depend on the rendered document.",
        mitigation: "Supply a rendered document or an explicit portable model for the remaining behavior.",
      })
    }
    const deduped = new Map<string, ReceiptFinding>()
    for (const finding of findings) {
      const key = JSON.stringify([finding.code, finding.location, finding.severity, finding.message.replace(/ \[(?:[^\]]+)\]$/, "")])
      if (!deduped.has(key)) deduped.set(key, finding)
    }
    return Promise.resolve({ findings: [...deduped.values()], proved, trustBoundary, coveredRuleIds })
  },
}

export const cssSourceAnalysis = compilerAnalysis(cssAnalysis)

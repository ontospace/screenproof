import type { LinearWitness } from "../../../check/layout/linear-proof"
import type { ProofLevel, ReceiptClaim, ReceiptFinding } from "../../../receipt"
import { documentElementId, type CssDocument, type DocumentElement } from "../document"
import { describeMedia } from "../media"
import { budgetIssue, type Budget } from "../reflow/geometry"
import type { CssSite } from "../syntax"
import { combineWorlds, decideGeometry, exactRect, reachable } from "./decision"
import { affectedFonts, swappingFaces } from "./font-swap"
import { loadedMedia, mediaInputs, type MediaInput } from "./media"
import { mirrorObligations, subjects } from "./mirror"
import { itemName, potentialFocus, readingOrder } from "./reading"
import { movementThreshold, shiftSubjects, shifts, visibleShiftWitness } from "./shift"
import { interactionStates, withDirection, type StyleSource } from "./styles"
import { checkedState, reportState, traceLayout, type Trace } from "./trace"

export const visualOrderIds = ["a11y/reading-flow", "a11y/rtl-bidi", "performance/cls-zero"] as const
export type VisualOrderRule = (typeof visualOrderIds)[number]

const properties: Readonly<Record<VisualOrderRule, string>> = {
  "a11y/reading-flow": "Sequential keyboard and CSS reading orders follow visual layout order",
  "a11y/rtl-bidi": "Corresponding rendered CSS boxes and text line extents mirror when the root direction changes",
  "performance/cls-zero": "Modeled visible content is stable when pending intrinsic media sizes and web fonts become known",
}

const levels: Readonly<Record<VisualOrderRule, ProofLevel>> = {
  "a11y/reading-flow": "model-checked",
  "a11y/rtl-bidi": "interval-proved",
  "performance/cls-zero": "interval-proved",
}

export interface ScopeOutput {
  readonly findings: readonly ReceiptFinding[]
  readonly claims: readonly ReceiptClaim[]
}

export class LayoutResults {
  readonly findings: ReceiptFinding[] = []
  readonly #issues = new Set<string>()
  readonly #blocked = new Set<VisualOrderRule>()
  readonly #sites = new Map<string, { code: VisualOrderRule; site: CssSite; checked: number; failed: boolean }>()
  constructor(
    readonly entry: string,
    readonly readingFlowSupported: boolean
  ) {}

  private location(site: CssSite): string {
    if ("tag" in site) return `${site.file}:${site.line} (${documentElementId(site as DocumentElement)})`
    return `${site.file}:${site.line}`
  }

  private state(code: VisualOrderRule, site: CssSite) {
    const id = this.location(site)
    const key = `${code}\n${id}`
    const cached = this.#sites.get(key)
    if (cached !== undefined) return cached
    const state = { code, site, checked: 0, failed: false }
    this.#sites.set(key, state)
    return state
  }

  checked(code: VisualOrderRule, site: CssSite, count = 1): void {
    this.state(code, site).checked += count
  }

  issue(code: VisualOrderRule, site: CssSite, message: string): void {
    this.#blocked.add(code)
    const location = this.location(site)
    const unique = `${code}\n${location}\n${message}`
    if (this.#issues.has(unique)) return
    this.#issues.add(unique)
    this.findings.push({ code, location, message, severity: "inconclusive", level: "unverified", meta: { entry: this.entry } })
  }

  refuted(
    code: VisualOrderRule,
    subject: CssSite,
    at: CssSite,
    message: string,
    trace: Trace,
    witness: LinearWitness,
    details: Readonly<Record<string, unknown>>,
    constraints?: string
  ): void {
    const state = this.state(code, subject)
    if (state.failed) return
    const pointer = checkedState(trace)
    if (pointer !== undefined) {
      this.issue(code, at, pointer)
      return
    }
    state.failed = true
    const location = this.location(at)
    this.findings.push({
      code,
      location,
      message,
      severity: "error",
      level: levels[code],
      counterexample: JSON.stringify({ viewport: { vw: witness.vw, vh: witness.vh }, state: reportState(trace), ...details }),
      meta: { entry: this.entry, environment: describeMedia(trace.environment), assignment: witness, ...(constraints === undefined ? {} : { constraints }) },
    })
  }

  output(): ScopeOutput {
    const claims: ReceiptClaim[] = []
    for (const { code, site, checked, failed } of this.#sites.values()) {
      if (checked === 0 || failed || this.#blocked.has(code)) continue
      const profile =
        code === "a11y/reading-flow"
          ? this.readingFlowSupported
            ? "CSS reading-flow is enabled."
            : "CSS reading-flow is unsupported in the configured browser profile."
          : code === "performance/cls-zero"
            ? `The Chromium layout-instability model uses the ${movementThreshold}px movement threshold.`
            : "The same screen media cell and input metrics constrain both directions."
      claims.push({
        ruleId: code,
        file: site.file,
        line: site.line,
        subject: this.location(site),
        level: levels[code],
        property: properties[code],
        detail: `${checked} feasible order checks or paired-layout obligations in ${this.entry}, across modeled screen widths from 320 to 2560 CSS pixels. ${profile}`,
      })
    }
    return { findings: this.findings, claims }
  }
}

const mediaAtDocument = (media: readonly MediaInput[], document: CssDocument): readonly MediaInput[] =>
  media.map((item) => ({
    ...item,
    node: document.elements.find((node) => node.order === item.node.order)!,
  }))

const resources = (media: readonly MediaInput[], mask: bigint): readonly Readonly<Record<string, unknown>>[] =>
  media.flatMap((resource, index) =>
    !loadedMedia(mask, index)
      ? []
      : [
          {
            target: documentElementId(resource.node),
            url: resource.url.startsWith("data:") ? "inline data URL" : resource.url,
            size: resource.pixels,
          },
        ]
  )

const programLimit = (budget: Budget, code: VisualOrderRule, site: CssSite, into: LayoutResults): boolean => {
  const issue = budgetIssue(budget)
  if (issue === undefined) return true
  into.issue(code, site, issue)
  return false
}

export interface DocumentOptions {
  readonly readingFlowSupported: boolean
  readonly readFile: (path: string) => string | undefined
}

export const checkDocument = (doc: CssDocument, source: StyleSource, rule: VisualOrderRule, into: LayoutResults, budget: Budget, options: DocumentOptions): void => {
  for (const reason of doc.issues) into.issue(rule, doc.root, reason)
  for (const issue of source.sheet.issues) into.issue(rule, issue, issue.message)
  if (doc.issues.length > 0 || source.sheet.issues.length > 0) return
  if (source.media.exceeded) {
    into.issue(rule, doc.root, "CSS media partition exceeded the configured state budget.")
    return
  }
  if ("events" in doc && doc.events instanceof Set) {
    const events =
      rule === "performance/cls-zero"
        ? ["onLoad", "onError", "onLoadedMetadata", "onLoadedData", "onResize"]
        : rule === "a11y/reading-flow"
          ? ["onFocus", "onBlur", "onKeyDown", "onKeyUp", "onKeyPress"]
          : []
    if (events.some((event) => doc.events instanceof Set && doc.events.has(event))) {
      into.issue(rule, doc.root, "Mounted JSX event callbacks can change this layout during the verified transition.")
      return
    }
  }
  if (doc.elements.some((node) => node.tag === "input" && node.attributes.get("type")?.toLowerCase() === "image")) {
    into.issue(rule, doc.root, "Image form controls need a replaced-control sizing and focus model.")
    return
  }
  const media = mediaInputs(doc, options.readFile)
  const faces = rule === "performance/cls-zero" ? swappingFaces(source.sheet.fonts ?? []) : []
  if (rule === "performance/cls-zero" && media.length === 0 && faces.length === 0) return
  const count = 1n << BigInt(media.length)
  const directions = rule === "a11y/rtl-bidi" ? ([withDirection(doc, "ltr"), withDirection(doc, "rtl")] as const) : undefined
  const incomplete = (site: CssSite, reason: string): void => into.issue(rule, site, reason)
  for (const environment of source.media.environments) {
    if (environment.width.hi < 320 || environment.width.lo > 2560 || environment.height.hi <= 0) continue
    for (const interaction of interactionStates(doc, source, potentialFocus)) {
      if (!programLimit(budget, rule, doc.root, into)) return
      if (rule === "a11y/reading-flow") {
        for (let mask = 0n; mask < count; mask++) {
          if (!programLimit(budget, rule, doc.root, into)) return
          const traces = traceLayout(doc, source, environment, interaction, media, mask, budget, (trace) => readingOrder(trace, options.readingFlowSupported), incomplete)
          for (const { trace, value, spec } of traces) {
            if (value.length === 0) continue
            const feasible = reachable(spec, true)
            if (feasible.status === "inconclusive") {
              incomplete(doc.root, feasible.reason)
              continue
            }
            if (feasible.status !== "feasible") continue
            for (const result of value) {
              into.checked(rule, result.scope, result.checked)
              const inversion = result.inversions.find(({ mode }) => mode === "keyboard") ?? result.inversions[0]
              if (inversion === undefined) continue
              const { witness } = feasible
              into.refuted(
                rule,
                result.scope,
                result.scope,
                `${inversion.mode === "keyboard" ? "Keyboard focus" : "Reading order"} goes from '${itemName(inversion.first)}' to '${itemName(inversion.second)}' against their visual order.`,
                trace,
                witness,
                {
                  direction: result.direction,
                  readingFlow: result.flow,
                  mode: inversion.mode,
                  actualOrder: inversion.actual.map(itemName),
                  visualOrder: inversion.visual.map(itemName),
                  pair: [inversion.first, inversion.second].map((item) => ({ element: itemName(item), rect: exactRect(item.rect, witness) })),
                  loaded: resources(media, mask),
                }
              )
            }
          }
        }
      } else if (rule === "a11y/rtl-bidi") {
        const [ltr, rtl] = directions!
        for (let mask = 0n; mask < count; mask++) {
          if (!programLimit(budget, rule, doc.root, into)) return
          const left = traceLayout(ltr, source, environment, interaction, mediaAtDocument(media, ltr), mask, budget, subjects, incomplete)
          const right = traceLayout(rtl, source, environment, interaction, mediaAtDocument(media, rtl), mask, budget, subjects, incomplete)
          for (const before of left)
            for (const after of right) {
              if (!programLimit(budget, rule, doc.root, into)) return
              budget.remaining--
              const worlds = combineWorlds(before, after)
              for (const subject of mirrorObligations(before.trace, after.trace, worlds, before.value, after.value)) {
                const decided = decideGeometry(worlds.spec, subject.obligations)
                if (decided.status === "proved") into.checked(rule, subject.site)
                else if (decided.status === "inconclusive") incomplete(subject.site, decided.reason)
                else if (decided.status === "refuted") {
                  if (
                    media.some(
                      (item, index) =>
                        loadedMedia(mask, index) && item.pixels === undefined && Object.keys(decided.witness).some((name) => name.includes(`media_${item.node.order}_`))
                    )
                  ) {
                    incomplete(subject.site, "Mirroring depends on an unavailable intrinsic media size.")
                    continue
                  }
                  into.refuted(
                    rule,
                    subject.site,
                    subject.site,
                    `The rendered ${subject.kind} of '${documentElementId(subject.site)}' changes under the LTR/RTL comparison.`,
                    before.trace,
                    decided.witness,
                    {
                      comparison: subject.comparison,
                      kind: subject.kind,
                      ltr: subject.first === undefined ? null : exactRect(subject.first, decided.witness),
                      rtl: subject.second === undefined ? null : exactRect(subject.second, decided.witness),
                      loaded: resources(media, mask),
                    },
                    decided.constraints
                  )
                }
              }
            }
        }
      } else {
        const traces = new Map<bigint, ReturnType<typeof traceLayout<ReturnType<typeof shiftSubjects>>>>()
        for (let mask = 0n; mask < count; mask++) {
          if (!programLimit(budget, rule, doc.root, into)) return
          traces.set(mask, traceLayout(doc, source, environment, interaction, media, mask, budget, shiftSubjects, incomplete))
        }
        for (const face of faces)
          for (const pair of traces.values())
            for (const before of pair) {
              const fonts = affectedFonts(before.trace, face)
              if (fonts.size === 0) continue
              for (const after of pair) {
                if (!programLimit(budget, rule, doc.root, into)) return
                budget.remaining--
                const worlds = combineWorlds(before, after, fonts)
                const feasible = reachable(worlds.spec)
                if (feasible.status === "infeasible") continue
                if (feasible.status === "inconclusive") {
                  incomplete(doc.root, feasible.reason)
                  continue
                }
                into.checked(rule, face.rule)
                const model = shifts(before.value, after.value, before.trace, after.trace, worlds)
                for (const { node, reason } of model.issues) incomplete(node, reason)
                for (const subject of model.checks) {
                  const decided = decideGeometry(worlds.spec, subject.obligations)
                  if (decided.status === "inconclusive") incomplete(subject.site, decided.reason)
                  // The solver selects the metrics of both fonts. The source does not contain them, so this is not a counterexample.
                  if (decided.status === "refuted")
                    incomplete(
                      face.rule,
                      `The swap to the web font '${face.family}' can move '${documentElementId(subject.site)}'. The metrics of the fallback font and the web font are not in the source (${face.descriptors === "" ? "no metric or font-display descriptors" : face.descriptors}).`
                    )
                }
              }
            }
        for (const [old, first] of traces)
          for (const [next, second] of traces) {
            if (old === next || (old & next) !== old) continue
            const changed = next ^ old
            const settling = media.filter((_, index) => loadedMedia(changed, index))
            for (const before of first)
              for (const after of second) {
                if (!programLimit(budget, rule, doc.root, into)) return
                budget.remaining--
                const worlds = combineWorlds(before, after)
                const feasible = reachable(worlds.spec)
                if (feasible.status === "infeasible") continue
                if (feasible.status === "inconclusive") {
                  incomplete(doc.root, feasible.reason)
                  continue
                }
                const model = shifts(before.value, after.value, before.trace, after.trace, worlds)
                for (const { node, reason } of model.issues) incomplete(node, reason)
                for (const event of settling) into.checked(rule, event.node)
                for (const subject of model.checks) {
                  const decided = decideGeometry(worlds.spec, subject.obligations)
                  if (decided.status === "inconclusive") incomplete(subject.site, decided.reason)
                  if (decided.status !== "refuted") continue
                  if (settling.some((item) => item.pixels === undefined)) {
                    incomplete(subject.site, "Media settlement can move this rendered content, but the source does not establish the loaded intrinsic size.")
                    continue
                  }
                  const exact = decideGeometry(worlds.spec, subject.exactObligations)
                  if (exact.status !== "refuted" || !visibleShiftWitness(subject, exact.witness)) {
                    incomplete(subject.site, "The modeled displacement is near the browser movement or visible-pixel threshold. A rendered frame pair is needed.")
                    continue
                  }
                  const asset = settling[0]!
                  const witness = exact.witness
                  for (const event of settling)
                    into.refuted(
                      rule,
                      event.node,
                      subject.site,
                      `Settling media at '${documentElementId(asset.node)}' moves '${documentElementId(subject.site)}' in the modeled viewport.`,
                      before.trace,
                      witness,
                      {
                        media: resources(media, changed),
                        previouslyLoaded: resources(media, old),
                        neighbor: documentElementId(subject.site),
                        before: exactRect(subject.first, witness),
                        after: exactRect(subject.second, witness),
                      },
                      exact.constraints
                    )
                }
              }
          }
      }
    }
  }
}

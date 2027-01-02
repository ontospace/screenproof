import { URL } from "node:url"
// Shared live browser crawl probes (geometry, focus, reflow, CLS, headers, jank, statechart) for check and crawl commands.
import {
  auditClsPairedState,
  auditFocusCliff,
  auditFocusNotObscured,
  auditLiveRouteHeaders,
  auditPageGeometry,
  auditPageJank,
  auditReflow,
  crawlStatechart,
  launchBrowser,
  type CrawlReport,
  type GeometryReport,
  type LaunchedEngineKind,
} from "../browser/index"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import type { Statechart } from "../statechart/types"
export type CrawlEngine = "auto" | "blood" | "chromium"

/** Options for running the live browser crawl probe suite against an explicit HTTP(S) URL. */
export interface CrawlProbeOptions {
  readonly url: string
  readonly engine: CrawlEngine
  readonly strictLayout: boolean
  readonly allowRemoteBlood: boolean
  readonly statechart?: Statechart
  readonly signal: AbortSignal
}

/** Outcome of `runCrawlProbe` shared between `screenproof crawl` and `screenproof check --crawl`. */
export type CrawlProbeResult =
  | {
      readonly status: "skipped-needs-chromium"
      readonly reason: string
      readonly hint: string
      readonly findings: readonly ReceiptFinding[]
    }
  | { readonly status: "cancelled" }
  | {
      readonly status: "completed"
      readonly engine: LaunchedEngineKind
      readonly geometry: GeometryReport
      readonly crawl?: CrawlReport
      readonly findings: readonly ReceiptFinding[]
      readonly proved: readonly ReceiptClaim[]
      readonly trustBoundary: readonly TrustBoundaryItem[]
    }

const DEFAULT_JANK_SAMPLE_MS = 400

/** Return true when `value` is an explicit HTTP or HTTPS URL. */
export { isValidHttpUrl } from "../kernel/severity"

const runBrowserProbe = async (label: string, fn: () => Promise<void>, trustBoundary: TrustBoundaryItem[]): Promise<void> => {
  try {
    await fn()
  } catch (err: unknown) {
    trustBoundary.push({
      surface: `browser/${label}`,
      reason: err instanceof Error ? err.message : String(err),
      mitigation: "Run with --engine chromium for full Blink capability coverage.",
    })
  }
}

/** Navigate to `opts.url` and execute geometry, focus, reflow, CLS, header, jank, and optional statechart probes. */
export const runCrawlProbe = async (opts: CrawlProbeOptions): Promise<CrawlProbeResult> => {
  const { url, engine, strictLayout, allowRemoteBlood, statechart, signal } = opts
  const launched = await launchBrowser({ engine, strictLayout, allowRemoteBlood })
  if (launched.status === "skipped-needs-chromium") {
    return {
      status: "skipped-needs-chromium",
      reason: launched.reason,
      hint: launched.hint,
      findings: [{ severity: "inconclusive", code: "browser/skipped-needs-chromium", location: url, message: `${launched.reason} ${launched.hint}.` }],
    }
  }

  try {
    if (signal.aborted) return { status: "cancelled" }
    await launched.page.navigate(url)
    const findings: ReceiptFinding[] = []
    const proved: ReceiptClaim[] = []
    const trustBoundary: TrustBoundaryItem[] = []

    const geometry = await auditPageGeometry(launched.page)
    for (const issue of geometry.issues) {
      findings.push({ severity: "error", code: `browser/${issue.code}`, location: issue.selector, message: issue.message })
    }
    if (geometry.ok) {
      proved.push({ subject: url, property: "Live DOM geometry oracle", level: "oracle-checked", detail: `${geometry.controlCount} control(s) via ${launched.engine}.` })
    }

    await runBrowserProbe(
      "focus-not-obscured",
      async () => {
        const focus = await auditFocusNotObscured(launched.page)
        for (const sel of focus.obscuredSelectors) {
          findings.push({ severity: "error", code: "browser/focus-obscured", location: sel, message: `Focused element "${sel}" is obscured by sticky/fixed chrome.` })
        }
        if (focus.ok) proved.push({ subject: url, property: "Focus not obscured", level: "oracle-checked", detail: `${focus.checkedCount} focusable element(s) checked.` })
      },
      trustBoundary
    )

    await runBrowserProbe(
      "focus-cliff",
      async () => {
        const hasDialogPair = await launched.page.evaluate<{ open?: string; close?: string }>(
          `(() => { const o = document.querySelector("[aria-haspopup=dialog], [data-dialog-open]"); const c = document.querySelector("[data-dialog-close], [aria-label=Close]"); return { open: o ? (o.id ? "#" + o.id : o.tagName.toLowerCase()) : undefined, close: c ? (c.id ? "#" + c.id : c.tagName.toLowerCase()) : undefined }; })()`
        )
        if (hasDialogPair.open !== undefined && hasDialogPair.close !== undefined) {
          const cliff = await auditFocusCliff(launched.page, { openSelector: hasDialogPair.open, closeSelector: hasDialogPair.close })
          if (!cliff.ok) {
            findings.push({ severity: "error", code: "browser/focus-cliff", location: hasDialogPair.open, message: "Closing dialog did not restore focus to the opener control." })
          }
        }
      },
      trustBoundary
    )

    await runBrowserProbe(
      "reflow",
      async () => {
        const reflow = await auditReflow(launched.page)
        for (const row of reflow.results) {
          if (!row.ok) {
            findings.push({
              severity: "error",
              code: "browser/reflow-overflow",
              location: url,
              message: `Horizontal overflow at ${row.width}px (scrollWidth=${row.scrollWidth} > clientWidth=${row.clientWidth}).`,
            })
          }
        }
        if (reflow.ok) proved.push({ subject: url, property: "320px/390px/1280px reflow", level: "oracle-checked", detail: `${reflow.results.length} viewport(s) clean.` })
      },
      trustBoundary
    )

    await runBrowserProbe(
      "cls-paired-state",
      async () => {
        const beforeScroll = await launched.page.evaluate<{ x: number; y: number }>(`({ x: window.scrollX, y: window.scrollY })`)
        let afterScroll = beforeScroll
        const cls = await auditClsPairedState(
          launched.page,
          async () => {
            afterScroll = await launched.page.evaluate<{ x: number; y: number }>(
              `(() => { const sx = window.scrollX, sy = window.scrollY; window.scrollTo({ left: sx, top: sy + 120, behavior: "instant" }); window.scrollTo({ left: sx, top: sy, behavior: "instant" }); return { x: window.scrollX, y: window.scrollY }; })()`
            )
          },
          ["main", "header", "nav"]
        )
        if (!cls.observerSupported) {
          trustBoundary.push({
            surface: "browser/layout-shift",
            reason: `Engine "${launched.engine}" does not support PerformanceObserver(layout-shift) (blood-browser gap #1086); only DOM box deltas were checked.`,
            mitigation: "Run with --engine chromium for full LayoutShift CLS measurement.",
          })
        }
        const scrollRestored = Math.abs(afterScroll.x - beforeScroll.x) <= 0.5 && Math.abs(afterScroll.y - beforeScroll.y) <= 0.5
        if (!cls.ok) {
          if (cls.cumulativeLayoutShift > 0.001) {
            findings.push({
              severity: "error",
              code: "browser/cls-shift",
              location: url,
              message: `Paired state transition shifted layout (cls=${cls.cumulativeLayoutShift.toFixed(3)}).`,
            })
          } else if (!scrollRestored) {
            trustBoundary.push({
              surface: "browser/cls-paired-state",
              reason: `Scroll probe did not return to (${beforeScroll.x}, ${beforeScroll.y}) (landed at (${afterScroll.x}, ${afterScroll.y})); skipping box-delta comparison.`,
              mitigation: "Run with --engine chromium or inspect smooth-scroll/overflow rules on the page.",
            })
          } else if (cls.shiftedIds.length > 0) {
            const deltas = cls.pairs
              .filter((p) => cls.shiftedIds.includes(p.id))
              .map(
                (p) =>
                  `${p.id} (dx=${(p.after.x - p.before.x).toFixed(1)}, dy=${(p.after.y - p.before.y).toFixed(1)}, dw=${(p.after.width - p.before.width).toFixed(1)}, dh=${(p.after.height - p.before.height).toFixed(1)})`
              )
              .join(", ")
            findings.push({
              severity: "error",
              code: "browser/cls-shift",
              location: url,
              message: `Paired state transition moved element boxes: ${deltas}.`,
            })
          }
        }
      },
      trustBoundary
    )

    await runBrowserProbe(
      "route-headers",
      async () => {
        const parsed = new URL(url)
        const { report } = await auditLiveRouteHeaders(parsed.origin, [{ route: parsed.pathname || "/", sensitive: false }])
        for (const issue of report.findings) {
          findings.push({ severity: "warning", code: "browser/missing-security-header", location: url, message: issue.message })
        }
      },
      trustBoundary
    )

    await runBrowserProbe(
      "jank",
      async () => {
        const jank = await auditPageJank(launched.page, { sampleMs: DEFAULT_JANK_SAMPLE_MS })
        for (const f of jank.findings) {
          findings.push({ severity: f.severity, code: `browser/jank-${f.code}`, location: url, message: f.message, level: f.level })
        }
        trustBoundary.push(...jank.trustBoundary)
        if (jank.ok) proved.push({ subject: url, property: "Live jank oracle", level: "oracle-checked", detail: `${jank.frames} frame(s), p95=${jank.p95Ms.toFixed(1)}ms.` })
      },
      trustBoundary
    )

    const crawl = statechart !== undefined ? await crawlStatechart(launched.page, statechart) : undefined
    for (const f of crawl?.failures ?? []) {
      findings.push({ severity: "error", code: `crawl/${f.reason}`, location: f.actionKey, message: f.message })
    }

    return {
      status: "completed",
      engine: launched.engine,
      geometry,
      ...(crawl !== undefined ? { crawl } : {}),
      findings,
      proved,
      trustBoundary,
    }
  } finally {
    await launched.close()
  }
}

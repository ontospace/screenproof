// lemmascript-exempt(io-adapter): Opt-in self-contained HTML visual failure replay report emitter (--html <file>).
import { mkdirSync, writeFileSync } from "node:fs"
import { dirname, resolve } from "node:path"
import type { CrawlReport } from "./crawler"
import type { GeometryIssue, GeometryReport } from "./geometry-oracle"
import type { BrowserCapabilityGap, LaunchedEngineKind } from "./launcher"

/** Optional screenshot frame embedded in the self-contained HTML replay report. */
export interface HtmlReportScreenshot {
  readonly label: string
  readonly pngBase64: string
}

/** Input payload for `renderHtmlReport` and `writeHtmlReport`. */
export interface HtmlReportInput {
  readonly title: string
  readonly targetUrl?: string
  readonly engine?: LaunchedEngineKind | "none"
  readonly timestamp?: string
  readonly geometry?: GeometryReport
  readonly crawl?: CrawlReport
  readonly capabilityGaps?: readonly BrowserCapabilityGap[]
  readonly screenshots?: readonly HtmlReportScreenshot[]
  /** Optional custom inline SVG mark injected into the header slot. */
  readonly svgMark?: string
}

const DEFAULT_SVG_MARK = `<svg viewBox="0 0 24 24" width="24" height="24" fill="none" stroke="currentColor" stroke-width="2" aria-hidden="true"><rect x="3" y="4" width="18" height="16" rx="2"/><path d="M8 12l3 3 5-6"/></svg>`

const escapeHtml = (value: string): string => value.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;").replaceAll("'", "&#39;")

const renderIssueRows = (issues: readonly GeometryIssue[]): string => {
  if (issues.length === 0) return `<p class="sp-empty">No geometry issues reported.</p>`
  const rows = issues
    .map((issue) => `<tr><td><code>${escapeHtml(issue.code)}</code></td><td><code>${escapeHtml(issue.selector)}</code></td><td>${escapeHtml(issue.message)}</td></tr>`)
    .join("")
  return `<table><thead><tr><th>Code</th><th>Selector</th><th>Message</th></tr></thead><tbody>${rows}</tbody></table>`
}

const renderCrawlSection = (crawl: CrawlReport | undefined): string => {
  if (crawl === undefined) return ""
  const failureItems =
    crawl.failures.length === 0
      ? `<p class="sp-empty">No crawl failures reported.</p>`
      : `<ol class="sp-failures">${crawl.failures
          .map((failure) => {
            const trace = failure.replayTrace.length > 0 ? failure.replayTrace.map((t) => escapeHtml(t)).join(" &rarr; ") : "initial"
            return `<li><strong>${escapeHtml(failure.reason)}</strong> on <code>${escapeHtml(failure.actionKey)}</code>: ${escapeHtml(failure.message)}<div class="sp-trace">Replay: <code>${trace}</code></div></li>`
          })
          .join("")}</ol>`
  const rollback = crawl.rollbackMode !== undefined ? `<span>Rollback: <code>${escapeHtml(crawl.rollbackMode)}</code></span>` : ""
  return `<section class="sp-card">
  <h2>Statechart Crawl</h2>
  <div class="sp-meta">
    <span>Visited: <strong>${crawl.visitedActions.length}</strong></span>
    <span>Missing: <strong>${crawl.missingDomActions.length}</strong></span>
    <span>Clicks: <strong>${crawl.clickCount}</strong></span>
    ${rollback}
  </div>
  ${failureItems}
</section>`
}

const renderScreenshotsSection = (shots: readonly HtmlReportScreenshot[] | undefined): string => {
  if (shots === undefined || shots.length === 0) return ""
  const items = shots
    .map(
      (shot) =>
        `<figure class="sp-shot"><img alt="${escapeHtml(shot.label)}" src="data:image/png;base64,${escapeHtml(shot.pngBase64)}" /><figcaption>${escapeHtml(shot.label)}</figcaption></figure>`
    )
    .join("")
  return `<section class="sp-card"><h2>Failure Replay Snapshots</h2><div class="sp-shots">${items}</div></section>`
}

/** Render a zero-dependency, self-contained HTML visual failure replay report. */
export const renderHtmlReport = (input: HtmlReportInput): string => {
  const passed = (input.geometry?.ok ?? true) && (input.crawl?.ok ?? true)
  const statusLabel = passed ? "PASS" : "FAIL"
  const statusClass = passed ? "sp-pass" : "sp-fail"
  const timestamp = input.timestamp ?? new Date().toISOString()
  const mark = input.svgMark ?? DEFAULT_SVG_MARK
  const gaps =
    input.capabilityGaps !== undefined && input.capabilityGaps.length > 0
      ? `<div class="sp-gaps">Routed capability gaps: ${input.capabilityGaps.map((g) => `<code>${escapeHtml(g)}</code>`).join(" ")}</div>`
      : ""
  const targetLine = input.targetUrl !== undefined ? `<span>Target: <code>${escapeHtml(input.targetUrl)}</code></span>` : ""
  const engineLine = input.engine !== undefined ? `<span>Engine: <code>${escapeHtml(input.engine)}</code></span>` : ""
  const geoSection =
    input.geometry !== undefined
      ? `<section class="sp-card"><h2>Geometry Oracle (${input.geometry.controlCount} control(s))</h2>${renderIssueRows(input.geometry.issues)}</section>`
      : ""

  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width,initial-scale=1" />
<title>${escapeHtml(input.title)} — Screenproof Report</title>
<style>
:root{color-scheme:light dark;font-family:ui-sans-serif,system-ui,-apple-system,sans-serif}
body{margin:0;padding:24px;background:#0f1117;color:#e6edf3;line-height:1.45}
.sp-wrap{max-width:980px;margin:0 auto;display:grid;gap:16px}
.sp-header{display:flex;align-items:center;justify-content:space-between;gap:12px;padding:16px 20px;border:1px solid #2b3240;border-radius:10px;background:#161b24}
.sp-brand{display:flex;align-items:center;gap:12px}
.sp-mark{display:grid;place-items:center;width:36px;height:36px;border-radius:8px;background:#1f2937;color:#60a5fa}
h1{font-size:18px;margin:0}h2{font-size:15px;margin:0 0 10px}
.sp-badge{padding:4px 10px;border-radius:999px;font-weight:700;font-size:12px;letter-spacing:.04em}
.sp-pass{background:#123824;color:#4ade80;border:1px solid #1f6f43}
.sp-fail{background:#3d171c;color:#f87171;border:1px solid #8a2c37}
.sp-card{padding:16px 20px;border:1px solid #2b3240;border-radius:10px;background:#161b24}
.sp-meta{display:flex;flex-wrap:wrap;gap:14px;font-size:13px;color:#9da7b3;margin-bottom:8px}
.sp-gaps{font-size:12px;color:#fbbf24;margin-top:6px}
table{width:100%;border-collapse:collapse;font-size:13px}
th,td{text-align:left;padding:8px;border-bottom:1px solid #2b3240;vertical-align:top}
code{font-family:ui-monospace,SFMono-Regular,Menlo,monospace;font-size:12px;background:#212836;padding:1px 5px;border-radius:4px}
.sp-failures{margin:0;padding-left:18px;display:grid;gap:10px;font-size:13px}
.sp-trace{margin-top:4px;color:#9da7b3;font-size:12px}
.sp-shots{display:grid;grid-template-columns:repeat(auto-fit,minmax(260px,1fr));gap:12px}
.sp-shot{margin:0;border:1px solid #2b3240;border-radius:8px;overflow:hidden;background:#0d1016}
.sp-shot img{display:block;width:100%;height:auto}
.sp-shot figcaption{padding:6px 10px;font-size:12px;color:#9da7b3}
.sp-empty{margin:0;color:#8b949e;font-size:13px}
</style>
</head>
<body>
<main class="sp-wrap">
  <header class="sp-header">
    <div class="sp-brand">
      <div class="sp-mark">${mark}</div>
      <div>
        <h1>${escapeHtml(input.title)}</h1>
        <div class="sp-meta">${engineLine}${targetLine}<span>${escapeHtml(timestamp)}</span></div>
        ${gaps}
      </div>
    </div>
    <span class="sp-badge ${statusClass}">${statusLabel}</span>
  </header>
  ${geoSection}
  ${renderCrawlSection(input.crawl)}
  ${renderScreenshotsSection(input.screenshots)}
</main>
</body>
</html>
`
}

/** Write a self-contained HTML replay report to disk, creating parent directories if needed. */
export const writeHtmlReport = (filePath: string, input: HtmlReportInput): string => {
  const absPath = resolve(filePath)
  mkdirSync(dirname(absPath), { recursive: true })
  const html = renderHtmlReport(input)
  writeFileSync(absPath, html, "utf8")
  return absPath
}

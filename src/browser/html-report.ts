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
  /** Optional findings emitted by `screenproof check` or `prove`. */
  readonly findings?: readonly { readonly severity: string; readonly code: string; readonly location: string; readonly message: string }[]
  /** Optional proved claims emitted by `screenproof check` or `prove`. */
  readonly proved?: readonly { readonly subject: string; readonly property: string; readonly level: string }[]
}

const DEFAULT_SVG_MARK = `<svg viewBox="0 0 64 64" width="32" height="32" aria-hidden="true"><rect x="0" y="0" width="64" height="64" rx="14" fill="#09090B"/><path d="M32.00,9.50 L40.31,14.30 L20.83,48.05 L12.51,43.25 L12.51,20.75 Z M32.00,14.70 L34.34,16.05 L19.36,42.00 L17.02,40.65 L17.02,23.35 Z" fill="#FAFAFA" fill-rule="evenodd"/><path d="M43.17,15.95 L51.49,20.75 L51.49,43.25 L32.00,54.50 L23.69,49.70 Z M40.92,19.85 L46.98,23.35 L46.98,40.65 L32.00,49.30 L25.94,45.80 Z" fill="#FAFAFA" fill-rule="evenodd"/><polygon points="41.96,20.45 46.98,23.35 46.98,40.65 32.00,49.30 26.98,46.40" fill="#2DD4BF"/></svg>`

const BUILTIN_SVG_MARKS: Readonly<Record<string, string>> = {
  default: DEFAULT_SVG_MARK,
  prism: DEFAULT_SVG_MARK,
}

const ALLOWED_SVG_TAGS = new Set(["svg", "g", "path", "rect", "circle", "ellipse", "line", "polyline", "polygon"])
const ALLOWED_SVG_ATTRS = new Set([
  "xmlns",
  "viewbox",
  "width",
  "height",
  "x",
  "y",
  "x1",
  "y1",
  "x2",
  "y2",
  "cx",
  "cy",
  "r",
  "rx",
  "ry",
  "d",
  "points",
  "fill",
  "fill-rule",
  "fill-opacity",
  "stroke",
  "stroke-width",
  "stroke-linecap",
  "stroke-linejoin",
  "stroke-opacity",
  "stroke-dasharray",
  "stroke-dashoffset",
  "opacity",
  "transform",
  "aria-hidden",
  "role",
  "class",
])
const DATA_ATTR_RE = /^data-[a-z0-9-]+$/
const SVG_TOKEN_RE = /<(\/?)([a-zA-Z][a-zA-Z0-9:-]*)([^<>]*?)(\/?)>/g
const SVG_ATTR_RE = /([a-zA-Z_:][a-zA-Z0-9_.:-]*)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'=<>`]+))/g
const UNSAFE_SVG_VALUE_RE = /(?:javascript|vbscript|data)\s*:|expression\s*\(|url\s*\(/i

const safeFromCodePoint = (cp: number): string => (cp >= 0 && cp <= 0x10ffff ? String.fromCodePoint(cp) : "")

const decodeBasicEntities = (value: string): string =>
  value
    .replaceAll(/&#x([0-9a-f]+);?/gi, (_m, hex: string) => safeFromCodePoint(Number.parseInt(hex, 16)))
    .replaceAll(/&#([0-9]+);?/g, (_m, dec: string) => safeFromCodePoint(Number.parseInt(dec, 10)))
    .replaceAll("&colon;", ":")
    .replaceAll("&tab;", "")
    .replaceAll("&newline;", "")

const stripControlAndSpace = (raw: string): string => {
  let out = ""
  for (let i = 0; i < raw.length; i += 1) {
    const code = raw.charCodeAt(i)
    if (code > 32 && code !== 127) out += raw[i] ?? ""
  }
  return out
}

const hasUnsafeSvgValue = (rawValue: string): boolean => {
  const normalized = stripControlAndSpace(decodeBasicEntities(rawValue))
  return UNSAFE_SVG_VALUE_RE.test(normalized) || normalized.includes("<") || normalized.includes(">")
}

const escapeHtml = (value: string): string => value.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;").replaceAll('"', "&quot;").replaceAll("'", "&#39;")

/** Strictly sanitize an optional inline SVG mark or fall back to the built-in prism mark. */
const resolveSvgMark = (raw: string | undefined): string => {
  if (raw === undefined) return DEFAULT_SVG_MARK
  const trimmed = raw.trim()
  const builtin = Object.hasOwn(BUILTIN_SVG_MARKS, trimmed) ? BUILTIN_SVG_MARKS[trimmed] : undefined
  if (builtin !== undefined) return builtin
  if (!/^<svg[\s>]/i.test(trimmed) || !/<\/svg\s*>$/i.test(trimmed)) return DEFAULT_SVG_MARK
  if (trimmed.includes("<!--") || trimmed.includes("<!") || trimmed.includes("<?")) return DEFAULT_SVG_MARK

  SVG_TOKEN_RE.lastIndex = 0
  const out: string[] = []
  const stack: string[] = []
  let cursor = 0
  let rootSeen = false

  for (let match = SVG_TOKEN_RE.exec(trimmed); match !== null; match = SVG_TOKEN_RE.exec(trimmed)) {
    const gap = trimmed.slice(cursor, match.index)
    if (gap.trim().length > 0) return DEFAULT_SVG_MARK
    cursor = match.index + match[0].length

    const isClose = match[1] === "/"
    const rawTag = match[2] ?? ""
    const tag = rawTag.toLowerCase()
    const rawAttrs = match[3] ?? ""
    const isSelfClose = match[4] === "/"

    if (!ALLOWED_SVG_TAGS.has(tag)) return DEFAULT_SVG_MARK
    if (isClose) {
      if (rawAttrs.trim().length > 0 || isSelfClose || stack.pop() !== tag) return DEFAULT_SVG_MARK
      out.push(`</${tag}>`)
      continue
    }

    if (!rootSeen) {
      if (tag !== "svg") return DEFAULT_SVG_MARK
      rootSeen = true
    } else if (stack.length === 0) {
      return DEFAULT_SVG_MARK
    }

    const attrsOut: string[] = []
    SVG_ATTR_RE.lastIndex = 0
    let attrCursor = 0
    for (let am = SVG_ATTR_RE.exec(rawAttrs); am !== null; am = SVG_ATTR_RE.exec(rawAttrs)) {
      if (rawAttrs.slice(attrCursor, am.index).trim().length > 0) return DEFAULT_SVG_MARK
      attrCursor = am.index + am[0].length
      const attrName = am[1] ?? ""
      const lowerAttr = attrName.toLowerCase()
      if (lowerAttr.startsWith("on")) return DEFAULT_SVG_MARK
      if (!ALLOWED_SVG_ATTRS.has(lowerAttr) && !DATA_ATTR_RE.test(lowerAttr)) return DEFAULT_SVG_MARK
      const attrValue = am[2] ?? am[3] ?? am[4] ?? ""
      if (lowerAttr === "xmlns" && attrValue !== "http://www.w3.org/2000/svg") return DEFAULT_SVG_MARK
      if (hasUnsafeSvgValue(attrValue)) return DEFAULT_SVG_MARK
      attrsOut.push(` ${escapeHtml(attrName)}="${escapeHtml(attrValue)}"`)
    }
    if (rawAttrs.slice(attrCursor).trim().length > 0) return DEFAULT_SVG_MARK

    if (isSelfClose) {
      out.push(`<${tag}${attrsOut.join("")} />`)
    } else {
      stack.push(tag)
      out.push(`<${tag}${attrsOut.join("")}>`)
    }
  }

  if (trimmed.slice(cursor).trim().length > 0 || !rootSeen || stack.length !== 0) return DEFAULT_SVG_MARK
  return out.join("")
}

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

const renderCheckFindingsSection = (findings: HtmlReportInput["findings"], proved: HtmlReportInput["proved"]): string => {
  const parts: string[] = []
  if (findings !== undefined && findings.length > 0) {
    const rows = findings
      .map(
        (f) =>
          `<tr><td><code>${escapeHtml(f.severity.toUpperCase())}</code></td><td><code>${escapeHtml(f.code)}</code></td><td><code>${escapeHtml(f.location)}</code></td><td>${escapeHtml(f.message)}</td></tr>`
      )
      .join("")
    parts.push(
      `<section class="sp-card"><h2>Findings (${findings.length})</h2><table><thead><tr><th>Severity</th><th>Rule</th><th>Location</th><th>Message</th></tr></thead><tbody>${rows}</tbody></table></section>`
    )
  }
  if (proved !== undefined && proved.length > 0) {
    const rows = proved.map((p) => `<tr><td><code>${escapeHtml(p.subject)}</code></td><td>${escapeHtml(p.property)}</td><td><code>${escapeHtml(p.level)}</code></td></tr>`).join("")
    parts.push(
      `<section class="sp-card"><h2>Verified Claims (${proved.length})</h2><table><thead><tr><th>Subject</th><th>Property</th><th>Level</th></tr></thead><tbody>${rows}</tbody></table></section>`
    )
  }
  return parts.join("\n  ")
}

/** Render a self-contained HTML failure replay report. */
export const renderHtmlReport = (input: HtmlReportInput): string => {
  const hasErrors = input.findings?.some((f) => f.severity === "error") ?? false
  const passed = (input.geometry?.ok ?? true) && (input.crawl?.ok ?? true) && !hasErrors
  const statusLabel = passed ? "PASS" : "FAIL"
  const statusClass = passed ? "sp-pass" : "sp-fail"
  const timestamp = input.timestamp ?? new Date().toISOString()
  const mark = resolveSvgMark(input.svgMark)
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
  ${renderCheckFindingsSection(input.findings, input.proved)}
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

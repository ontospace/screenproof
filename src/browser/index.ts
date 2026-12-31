// lemmascript-exempt(io-adapter): Barrel exports for the dual-engine pure-CDP browser oracle, crawler, and HTML replay report.
export { CdpClient, CdpError, connectCdpPage, createCdpPage } from "./cdp-client"
export type { CapturedResponseHeaders, CdpClientOptions, CdpEventMessage, CdpPage } from "./cdp-client"
export { crawlStatechart } from "./crawler"
export type { CrawlFailure, CrawlReport, CrawlRollbackMode, CrawlerOptions } from "./crawler"
export {
  applyPseudoLocale,
  auditClsPairedState,
  auditFocusCliff,
  auditFocusNotObscured,
  auditLiveRouteHeaders,
  auditPageGeometry,
  auditReflow,
  captureLayoutBoxes,
  evaluateGeometrySnapshot,
  toPseudoLocaleText,
} from "./geometry-oracle"
export type {
  BrowserPageLike,
  ControlSnapshot,
  FocusCliffReport,
  FocusObstructionReport,
  GeometryAuditOptions,
  GeometryIssue,
  GeometryReport,
  LayoutBoxSnapshot,
  LiveClsReport,
  PageGeometrySnapshot,
  PseudoLocaleApplication,
  ReflowAuditReport,
} from "./geometry-oracle"
export { renderHtmlReport, writeHtmlReport } from "./html-report"
export type { HtmlReportInput, HtmlReportScreenshot } from "./html-report"
export { BLOOD_BROWSER_GAP_REGISTRY, findBloodBrowserBinary, findChromiumBinary, getRoutingGaps, launchBrowser, probeCapabilities } from "./launcher"
export type {
  BrowserCapabilities,
  BrowserCapabilityGap,
  BrowserEngineMode,
  BrowserSession,
  LaunchBrowserOptions,
  LaunchBrowserResult,
  LaunchedEngineKind,
  SkippedNeedsChromiumResult,
} from "./launcher"
export { auditPageJank } from "../verify/deep/jank/live-jank-oracle"
export type { JankOracleOptions, JankOracleReport } from "../verify/deep/jank/live-jank-oracle"

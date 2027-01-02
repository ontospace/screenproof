// Live DOM focus, CLS, route-header, pseudo-locale, and reflow probes for the CDP browser oracle.
import { verifyHeaderPolicies, type HeaderReport, type RouteHeaderPolicy } from "../check/headers/index"
import { checkClsZero, type ClsBoxPair } from "../check/layout/reflow"
import type { BrowserPageLike } from "./geometry-oracle"
import { hasHorizontalOverflow } from "./geometry-rules"

/** Result of live Focus-Not-Obscured check on scroll. */
export interface FocusObstructionReport {
  readonly ok: boolean
  readonly checkedCount: number
  readonly obscuredSelectors: readonly string[]
}

/** Result of live Focus-Cliff check across modal open/close transitions. */
export interface FocusCliffReport {
  readonly ok: boolean
  readonly beforeOpenSelector: string | null
  readonly insideModalSelector: string | null
  readonly afterCloseSelector: string | null
  readonly cliffDetected: boolean
  readonly returnedToExpected: boolean
  readonly message: string
}

/** Measured element box returned for paired-state CLS checks. */
export interface LayoutBoxSnapshot {
  readonly id: string
  readonly x: number
  readonly y: number
  readonly width: number
  readonly height: number
}

/** Result of live paired-state CLS check combining layout boxes and `layout-shift` entries. */
export interface LiveClsReport {
  readonly ok: boolean
  readonly cumulativeLayoutShift: number
  readonly pairs: readonly ClsBoxPair[]
  readonly shiftedIds: readonly string[]
  readonly observerSupported: boolean
}

/** Test-only pseudo-locale application receipt (never intended for production runtime). */
export interface PseudoLocaleApplication {
  readonly testOnly: true
  readonly mode: "en-XA" | "ar-XB"
  readonly updatedNodes: number
}

/** Result of multi-width responsive reflow audit. */
export interface ReflowAuditReport {
  readonly ok: boolean
  readonly results: readonly { readonly width: number; readonly scrollWidth: number; readonly clientWidth: number; readonly ok: boolean }[]
}

const DEFAULT_CLS_TOLERANCE_PX = 0.5
const LIVE_CLS_EPSILON = 0.001
const DEFAULT_REFLOW_WIDTHS: readonly number[] = [320, 390, 1280]
const DEFAULT_REFLOW_HEIGHT = 800

const ACTIVE_ELEMENT_SELECTOR_SCRIPT = `(() => {
  const el = document.activeElement;
  if (!el || el === document.body || el === document.documentElement) return null;
  const style = getComputedStyle(el);
  if (style.display === "none" || style.visibility === "hidden" || el.getClientRects().length === 0) return null;
  if (el.getAttribute("data-action")) return '[data-action="' + el.getAttribute("data-action") + '"]';
  if (el.id) return "#" + el.id;
  return el.tagName.toLowerCase();
})()`

const WAIT_FRAMES_SCRIPT = `new Promise((resolve) => {
  if (typeof requestAnimationFrame !== "function") { Promise.resolve().then(resolve); return; }
  requestAnimationFrame(() => { requestAnimationFrame(() => { Promise.resolve().then(resolve); }); });
})`

const waitTwoFrames = async (page: BrowserPageLike): Promise<void> => {
  await page.evaluate<void>(WAIT_FRAMES_SCRIPT)
}

/** Live Focus-Not-Obscured check (WCAG 2.4.11): measures focused interactive elements in place, scrolling minimally only if fully off-viewport. */
export const auditFocusNotObscured = async (page: BrowserPageLike): Promise<FocusObstructionReport> =>
  page.evaluate<FocusObstructionReport>(
    `(() => {
      const obscured = [];
      let checked = 0;
      const savedX = window.scrollX;
      const savedY = window.scrollY;
      const els = document.querySelectorAll('button, a[href], input, select, textarea, [tabindex]:not([tabindex="-1"]), [role="button"]');
      els.forEach((el, idx) => {
        const style = getComputedStyle(el);
        if (style.display === "none" || style.visibility === "hidden" || el.disabled) return;
        const r0 = el.getBoundingClientRect();
        if (r0.width <= 0 || r0.height <= 0) return;
        checked += 1;
        if (typeof el.focus === "function") el.focus();
        let rect = el.getBoundingClientRect();
        const offViewport = rect.bottom <= 0 || rect.top >= window.innerHeight || rect.right <= 0 || rect.left >= window.innerWidth;
        if (offViewport && typeof el.scrollIntoView === "function") {
          el.scrollIntoView({ block: "nearest", inline: "nearest", behavior: "instant" });
          rect = el.getBoundingClientRect();
        }
        const cx = rect.left + rect.width / 2;
        const cy = rect.top + rect.height / 2;
        const hit = document.elementFromPoint(cx, cy);
        if (hit && hit !== el && !el.contains(hit) && !hit.contains(el)) {
          obscured.push(el.getAttribute("data-action") || el.id || (el.tagName.toLowerCase() + "[" + idx + "]"));
        }
      });
      if (typeof window.scrollTo === "function") window.scrollTo({ left: savedX, top: savedY, behavior: "instant" });
      return { ok: obscured.length === 0, checkedCount: checked, obscuredSelectors: obscured };
    })()`
  )

/** Live Focus-Cliff check across modal mount and unmount transitions. */
export const auditFocusCliff = async (
  page: BrowserPageLike,
  options: { readonly openSelector: string; readonly closeSelector: string; readonly expectedReturnSelector?: string }
): Promise<FocusCliffReport> => {
  await page.evaluate<void>(`(() => { const el = document.querySelector(${JSON.stringify(options.openSelector)}); if (el && typeof el.focus === "function") el.focus(); })()`)
  const beforeOpen = await page.evaluate<string | null>(ACTIVE_ELEMENT_SELECTOR_SCRIPT)
  if (page.click === undefined) {
    throw new Error("auditFocusCliff requires page.click() support.")
  }
  await page.click(options.openSelector)
  await waitTwoFrames(page)
  const insideModal = await page.evaluate<string | null>(ACTIVE_ELEMENT_SELECTOR_SCRIPT)
  await page.click(options.closeSelector)
  await waitTwoFrames(page)
  const afterClose = await page.evaluate<string | null>(ACTIVE_ELEMENT_SELECTOR_SCRIPT)
  const cliffDetected = afterClose === null
  const returnedToExpected = options.expectedReturnSelector !== undefined ? afterClose === options.expectedReturnSelector : !cliffDetected
  const ok = !cliffDetected && returnedToExpected
  const message = cliffDetected
    ? "Focus cliff detected: document.activeElement fell back to body after modal close."
    : returnedToExpected
      ? `Focus restored cleanly to ${afterClose}.`
      : `Focus returned to ${afterClose}, expected ${options.expectedReturnSelector}.`
  return { ok, beforeOpenSelector: beforeOpen, insideModalSelector: insideModal, afterCloseSelector: afterClose, cliffDetected, returnedToExpected, message }
}

/** Capture concrete bounding boxes for the given CSS selectors. */
export const captureLayoutBoxes = async (page: BrowserPageLike, selectors: readonly string[]): Promise<LayoutBoxSnapshot[]> =>
  page.evaluate<LayoutBoxSnapshot[]>(
    `(() => {
      const selectors = ${JSON.stringify(selectors)};
      return selectors.flatMap((sel) => {
        const el = document.querySelector(sel);
        if (!el) return [];
        const r = el.getBoundingClientRect();
        return [{ id: sel, x: r.left, y: r.top, width: r.width, height: r.height }];
      });
    })()`
  )

/** Run a live paired-state CLS check around an asynchronous DOM transition trigger. */
export const auditClsPairedState = async (
  page: BrowserPageLike,
  trigger: () => Promise<void>,
  selectors: readonly string[],
  tolerancePx = DEFAULT_CLS_TOLERANCE_PX
): Promise<LiveClsReport> => {
  const observerSupported = await page.evaluate<boolean>(
    `(() => {
      window.__spClsValue = 0;
      const supported = typeof PerformanceObserver === "function" && Array.isArray(PerformanceObserver.supportedEntryTypes) && PerformanceObserver.supportedEntryTypes.includes("layout-shift");
      if (!supported) return false;
      try {
        window.__spClsObserver?.disconnect();
        const obs = new PerformanceObserver((list) => {
          for (const entry of list.getEntries()) {
            if (!entry.hadRecentInput) window.__spClsValue += entry.value || 0;
          }
        });
        obs.observe({ type: "layout-shift", buffered: false });
        window.__spClsObserver = obs;
        return true;
      } catch {
        return false;
      }
    })()`
  )
  const before = await captureLayoutBoxes(page, selectors)
  await trigger()
  await waitTwoFrames(page)
  const after = await captureLayoutBoxes(page, selectors)
  const cumulativeLayoutShift = await page.evaluate<number>(
    `(() => {
      const obs = window.__spClsObserver;
      if (obs) {
        try {
          if (typeof obs.takeRecords === "function") {
            for (const entry of obs.takeRecords()) {
              if (!entry.hadRecentInput) window.__spClsValue += entry.value || 0;
            }
          }
          obs.disconnect();
        } catch {
          // Observer may already be disconnected during navigation or teardown.
        }
      }
      return Number(window.__spClsValue || 0);
    })()`
  )
  const afterMap = new Map(after.map((b) => [b.id, b]))
  const pairs: ClsBoxPair[] = []
  for (const b of before) {
    const a = afterMap.get(b.id)
    if (a === undefined) continue
    pairs.push({ id: b.id, before: b, after: a })
  }
  const clsCheck = checkClsZero(pairs, tolerancePx)
  const shiftedIds = clsCheck.diagnostics.map((d) => d.location)
  return {
    ok: clsCheck.ok && cumulativeLayoutShift <= LIVE_CLS_EPSILON,
    cumulativeLayoutShift,
    pairs,
    shiftedIds,
    observerSupported,
  }
}

/** Fetch live HTTP response headers across routes and verify them with P22 `verifyHeaderPolicies`. */
export const auditLiveRouteHeaders = async (
  baseUrl: string,
  routes: readonly { readonly route: string; readonly sensitive: boolean; readonly contentType?: RouteHeaderPolicy["contentType"] }[],
  fetchImpl: typeof fetch = fetch
): Promise<{ readonly policies: readonly RouteHeaderPolicy[]; readonly report: HeaderReport }> => {
  const policies: RouteHeaderPolicy[] = []
  for (const entry of routes) {
    const url = new URL(entry.route, baseUrl).toString()
    const res = await fetchImpl(url, { redirect: "manual" })
    const headers: Record<string, string> = {}
    res.headers.forEach((value, key) => {
      headers[key.toLowerCase()] = value
    })
    policies.push({
      route: entry.route,
      sensitive: entry.sensitive,
      ...(entry.contentType !== undefined ? { contentType: entry.contentType } : {}),
      headers,
    })
  }
  return { policies, report: verifyHeaderPolicies(policies) }
}

/** Expand text into a deterministic pseudo-locale (`en-XA` long text or `ar-XB` RTL marker) for layout stress testing. */
export const toPseudoLocaleText = (text: string, mode: "en-XA" | "ar-XB"): string => {
  if (mode === "ar-XB") return `\u202E${text}\u202C`
  const expanded = text.replaceAll("a", "åå").replaceAll("e", "éé").replaceAll("i", "îî").replaceAll("o", "öö").replaceAll("u", "üü")
  return `[${expanded}]`
}

/** Test-only helper that applies `en-XA` or `ar-XB` pseudo-locale text directly to visible DOM text nodes. */
export const applyPseudoLocale = async (page: BrowserPageLike, mode: "en-XA" | "ar-XB"): Promise<PseudoLocaleApplication> => {
  const updatedNodes = await page.evaluate<number>(
    `(() => {
      const mode = ${JSON.stringify(mode)};
      const expand = (text) => mode === "ar-XB"
        ? "\\u202E" + text + "\\u202C"
        : "[" + text.replaceAll("a", "åå").replaceAll("e", "éé").replaceAll("i", "îî").replaceAll("o", "öö").replaceAll("u", "üü") + "]";
      if (mode === "ar-XB") document.documentElement.setAttribute("dir", "rtl");
      const walker = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
      let count = 0;
      let node;
      while ((node = walker.nextNode())) {
        const parent = node.parentElement;
        if (!parent || parent.tagName === "SCRIPT" || parent.tagName === "STYLE") continue;
        const raw = node.nodeValue || "";
        if (raw.trim().length === 0) continue;
        node.nodeValue = expand(raw);
        count += 1;
      }
      return count;
    })()`
  )
  return { testOnly: true, mode, updatedNodes }
}

/** Check horizontal reflow across multiple viewport widths when `page.setViewport` is available. */
export const auditReflow = async (page: BrowserPageLike, widths: readonly number[] = DEFAULT_REFLOW_WIDTHS, height = DEFAULT_REFLOW_HEIGHT): Promise<ReflowAuditReport> => {
  const results: { readonly width: number; readonly scrollWidth: number; readonly clientWidth: number; readonly ok: boolean }[] = []
  let originalViewport: { readonly width: number; readonly height: number; readonly deviceScaleFactor: number } | undefined
  if (page.setViewport !== undefined) {
    originalViewport = await page.evaluate<{ width: number; height: number; deviceScaleFactor: number }>(
      `({ width: window.innerWidth, height: window.innerHeight, deviceScaleFactor: window.devicePixelRatio || 1 })`
    )
  }
  try {
    for (const width of widths) {
      if (page.setViewport !== undefined) {
        await page.setViewport(width, height, 1)
        await waitTwoFrames(page)
      }
      const metrics = await page.evaluate<{ scrollWidth: number; clientWidth: number }>(
        `({ scrollWidth: document.documentElement.scrollWidth, clientWidth: document.documentElement.clientWidth })`
      )
      results.push({ width, scrollWidth: metrics.scrollWidth, clientWidth: metrics.clientWidth, ok: !hasHorizontalOverflow(metrics.scrollWidth, metrics.clientWidth) })
    }
  } finally {
    if (page.setViewport !== undefined && originalViewport !== undefined && originalViewport.width > 0 && originalViewport.height > 0) {
      await page.setViewport(originalViewport.width, originalViewport.height, originalViewport.deviceScaleFactor)
    }
  }
  return { ok: results.every((r) => r.ok), results }
}

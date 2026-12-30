// lemmascript-exempt(io-adapter): Live DOM geometry oracle using integer-hundredths rules, 1x1 canvas color parsing, and scroll-into-view occlusion checks.
import { boxesOverlap, contrastRatioOk, hasHorizontalOverflow, meetsTouchTarget } from "./geometry-rules"

/** Structural browser page interface compatible with pure CDP, Playwright, and `@e2e-dev/web`. */
export interface BrowserPageLike {
  readonly evaluate: <T>(fn: string | ((...args: never[]) => T | Promise<T>), arg?: unknown) => Promise<T>
  readonly click?: (selector: string) => Promise<void>
  readonly waitForTimeout?: (ms: number) => Promise<void>
  readonly url?: () => string
  readonly setViewport?: (width: number, height: number, deviceScaleFactor?: number) => Promise<void>
}

/** Measured box and style data for one visible interactive control. */
export interface ControlSnapshot {
  readonly selector: string
  readonly label: string
  readonly x: number
  readonly y: number
  readonly width: number
  readonly height: number
  readonly occluded: boolean
  readonly contrastRatio: number
  readonly isLargeText: boolean
  readonly contrastRatioHundredths?: number
  readonly foregroundCss?: string
  readonly backgroundCss?: string
}

/** Full DOM geometry snapshot returned from `page.evaluate`. */
export interface PageGeometrySnapshot {
  readonly viewportWidth: number
  readonly scrollWidth: number
  readonly clientWidth: number
  readonly controls: readonly ControlSnapshot[]
}

/** Issue reported by `auditPageGeometry`. */
export interface GeometryIssue {
  readonly code: "occluded-control" | "small-touch-target" | "low-contrast" | "overlapping-controls" | "horizontal-overflow"
  readonly selector: string
  readonly message: string
}

/** Result of running the universal DOM geometry, contrast, and overflow oracle. */
export interface GeometryReport {
  readonly ok: boolean
  readonly controlCount: number
  readonly issues: readonly GeometryIssue[]
}

/** Options controlling `auditPageGeometry`. */
export interface GeometryAuditOptions {
  /** Override mobile threshold width (default `480`). */
  readonly mobileMaxWidth?: number
  /** Pre-collected snapshot for headless unit tests. */
  readonly snapshot?: PageGeometrySnapshot
  /** Scroll each control into view before `elementFromPoint` occlusion hit-testing (default `true`). */
  readonly scrollIntoViewForOcclusion?: boolean
}

const buildCollectSnapshotScript = (scrollIntoView: boolean): string => `(() => {
  const canvas = document.createElement("canvas");
  canvas.width = 1;
  canvas.height = 1;
  const ctx = canvas.getContext("2d", { willReadFrequently: true });
  const fallbackRgb = (raw) => {
    const m = /rgba?\\(([\\d.]+)[,\\s]+([\\d.]+)[,\\s]+([\\d.]+)(?:[,/\\s]+([\\d.]+))?\\)/.exec(raw || "");
    if (!m) return null;
    return [Number(m[1]), Number(m[2]), Number(m[3]), m[4] === undefined ? 1 : Number(m[4])];
  };
  const parseCssColor = (raw) => {
    if (!raw || raw === "transparent" || raw === "inherit" || raw === "initial") return null;
    if (!ctx) return fallbackRgb(raw);
    try {
      ctx.clearRect(0, 0, 1, 1);
      ctx.fillStyle = "#000000";
      ctx.fillStyle = raw;
      ctx.fillRect(0, 0, 1, 1);
      const data = ctx.getImageData(0, 0, 1, 1).data;
      return [data[0], data[1], data[2], data[3] / 255];
    } catch {
      return fallbackRgb(raw);
    }
  };
  const compositeOver = (fg, bg) => {
    const fa = fg[3], ba = bg[3], outA = fa + ba * (1 - fa);
    if (outA <= 0.001) return [255, 255, 255, 1];
    return [
      (fg[0] * fa + bg[0] * ba * (1 - fa)) / outA,
      (fg[1] * fa + bg[1] * ba * (1 - fa)) / outA,
      (fg[2] * fa + bg[2] * ba * (1 - fa)) / outA,
      outA,
    ];
  };
  const lum = (rgb) => {
    const ch = (v) => {
      const s = Math.max(0, Math.min(1, v / 255));
      return s <= 0.04045 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4);
    };
    return 0.2126 * ch(rgb[0]) + 0.7152 * ch(rgb[1]) + 0.0722 * ch(rgb[2]);
  };
  const effectiveBg = (el) => {
    const layers = [];
    let cur = el;
    while (cur) {
      const bg = parseCssColor(getComputedStyle(cur).backgroundColor);
      if (bg && bg[3] > 0.01) {
        layers.push(bg);
        if (bg[3] >= 0.99) break;
      }
      cur = cur.parentElement;
    }
    let acc = [255, 255, 255, 1];
    for (let i = layers.length - 1; i >= 0; i -= 1) acc = compositeOver(layers[i], acc);
    return acc;
  };
  const ratio = (fg, bg) => {
    const a = lum(fg), b = lum(bg);
    return (Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05);
  };
  const savedX = window.scrollX, savedY = window.scrollY;
  const controls = [];
  const els = document.querySelectorAll('button, a[href], input, select, textarea, [role="button"]');
  els.forEach((el, idx) => {
    const style = getComputedStyle(el);
    if (style.display === "none" || style.visibility === "hidden" || Number(style.opacity) === 0) return;
    const initialRect = el.getBoundingClientRect();
    if (initialRect.width <= 0 || initialRect.height <= 0) return;
    if (${scrollIntoView ? "true" : "false"} && typeof el.scrollIntoView === "function") {
      el.scrollIntoView({ block: "center", inline: "center" });
    }
    const rect = el.getBoundingClientRect();
    const cx = rect.left + rect.width / 2, cy = rect.top + rect.height / 2;
    const inViewport = cx >= 0 && cy >= 0 && cx <= window.innerWidth && cy <= window.innerHeight;
    const hit = inViewport ? document.elementFromPoint(cx, cy) : null;
    const occluded = Boolean(hit && hit !== el && !el.contains(hit) && !hit.contains(el));
    const bg = effectiveBg(el);
    const rawFg = parseCssColor(style.color) || [0, 0, 0, 1];
    const fg = rawFg[3] < 0.99 ? compositeOver(rawFg, bg) : rawFg;
    const fontSize = parseFloat(style.fontSize) || 14;
    const weight = parseInt(style.fontWeight, 10) || 400;
    const isLargeText = fontSize >= 24 || (fontSize >= 18.66 && weight >= 700);
    const hundredths = Math.floor(ratio(fg, bg) * 100);
    const id = el.getAttribute("data-onto-action") || el.getAttribute("data-action") || el.id || (el.tagName.toLowerCase() + "[" + idx + "]");
    controls.push({
      selector: id,
      label: (el.getAttribute("aria-label") || el.textContent || "").trim().slice(0, 60),
      x: Math.round(initialRect.left * 100) / 100,
      y: Math.round(initialRect.top * 100) / 100,
      width: Math.round(initialRect.width * 100) / 100,
      height: Math.round(initialRect.height * 100) / 100,
      occluded,
      contrastRatio: hundredths / 100,
      contrastRatioHundredths: hundredths,
      isLargeText,
      foregroundCss: style.color,
      backgroundCss: style.backgroundColor,
    });
  });
  if (${scrollIntoView ? "true" : "false"} && typeof window.scrollTo === "function") window.scrollTo(savedX, savedY);
  return {
    viewportWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    clientWidth: document.documentElement.clientWidth,
    controls,
  };
})()`

const quantizeHundredths = (ratio: number): number => Math.floor(Math.max(0, ratio) * 100)

/** Evaluate a `PageGeometrySnapshot` against integer-hundredths WCAG AA contrast, touch-target, occlusion, overlap, and overflow rules. */
export const evaluateGeometrySnapshot = (snapshot: PageGeometrySnapshot, mobileMaxWidth = 480): GeometryReport => {
  const issues: GeometryIssue[] = []
  const effectiveWidth = snapshot.clientWidth > 0 ? Math.min(snapshot.viewportWidth, snapshot.clientWidth) : snapshot.viewportWidth
  const isMobile = effectiveWidth <= mobileMaxWidth

  if (hasHorizontalOverflow(snapshot.scrollWidth, snapshot.clientWidth)) {
    issues.push({
      code: "horizontal-overflow",
      selector: "document",
      message: `Horizontal overflow: scrollWidth ${snapshot.scrollWidth}px exceeds clientWidth ${snapshot.clientWidth}px.`,
    })
  }

  for (const ctrl of snapshot.controls) {
    if (ctrl.occluded) {
      issues.push({ code: "occluded-control", selector: ctrl.selector, message: `Control "${ctrl.selector}" is occluded at its center point.` })
    }
    if (!meetsTouchTarget(ctrl.width, ctrl.height, isMobile)) {
      issues.push({ code: "small-touch-target", selector: ctrl.selector, message: `Control "${ctrl.selector}" (${ctrl.width}x${ctrl.height}px) is below minimum target size.` })
    }
    const hundredths = ctrl.contrastRatioHundredths ?? quantizeHundredths(ctrl.contrastRatio)
    const quantizedRatio = hundredths / 100
    if (!contrastRatioOk(quantizedRatio, ctrl.isLargeText)) {
      issues.push({ code: "low-contrast", selector: ctrl.selector, message: `Control "${ctrl.selector}" contrast ratio ${quantizedRatio.toFixed(2)} fails WCAG AA.` })
    }
  }

  for (let i = 0; i < snapshot.controls.length; i += 1) {
    const a = snapshot.controls[i]
    if (a === undefined) continue
    for (let j = i + 1; j < snapshot.controls.length; j += 1) {
      const b = snapshot.controls[j]
      if (b === undefined) continue
      if (boxesOverlap(a.x, a.y, a.x + a.width, a.y + a.height, b.x, b.y, b.x + b.width, b.y + b.height)) {
        issues.push({ code: "overlapping-controls", selector: `${a.selector},${b.selector}`, message: `Controls "${a.selector}" and "${b.selector}" overlap.` })
      }
    }
  }

  return { ok: issues.length === 0, controlCount: snapshot.controls.length, issues }
}

/** Audit live DOM geometry, occlusion, touch targets, contrast, and overflow on a browser page. */
export const auditPageGeometry = async (page: BrowserPageLike, options: GeometryAuditOptions = {}): Promise<GeometryReport> => {
  const snapshot = options.snapshot ?? (await page.evaluate<PageGeometrySnapshot>(buildCollectSnapshotScript(options.scrollIntoViewForOcclusion !== false)))
  return evaluateGeometrySnapshot(snapshot, options.mobileMaxWidth ?? 480)
}

export {
  applyPseudoLocale,
  auditClsPairedState,
  auditFocusCliff,
  auditFocusNotObscured,
  auditLiveRouteHeaders,
  auditReflow,
  captureLayoutBoxes,
  toPseudoLocaleText,
} from "./live-probes"
export type { FocusCliffReport, FocusObstructionReport, LayoutBoxSnapshot, LiveClsReport, PseudoLocaleApplication, ReflowAuditReport } from "./live-probes"

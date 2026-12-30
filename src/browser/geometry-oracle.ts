// lemmascript-exempt(io-adapter): Prototype module kept or replaced in Waves 2-5.
import { boxesOverlap, contrastRatioOk, hasHorizontalOverflow, meetsTouchTarget } from "./geometry-rules"

/** Structural browser page interface compatible with Playwright and `@e2e-dev/web`. */
export interface BrowserPageLike {
  readonly evaluate: <T>(fn: string | ((...args: never[]) => T | Promise<T>), arg?: unknown) => Promise<T>
  readonly click?: (selector: string) => Promise<void>
  readonly waitForTimeout?: (ms: number) => Promise<void>
  readonly url?: () => string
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
}

const COLLECT_SNAPSHOT_SCRIPT = `(() => {
  const parseRgb = (raw) => {
    const m = /rgba?\\((\\d+),\\s*(\\d+),\\s*(\\d+)(?:,\\s*([\\d.]+))?\\)/.exec(raw || "");
    if (!m) return null;
    return [Number(m[1]), Number(m[2]), Number(m[3]), m[4] === undefined ? 1 : Number(m[4])];
  };
  const lum = (rgb) => {
    const ch = (v) => {
      const s = v / 255;
      return s <= 0.03928 ? s / 12.92 : Math.pow((s + 0.055) / 1.055, 2.4);
    };
    return 0.2126 * ch(rgb[0]) + 0.7152 * ch(rgb[1]) + 0.0722 * ch(rgb[2]);
  };
  const effectiveBg = (el) => {
    let cur = el;
    while (cur) {
      const bg = parseRgb(getComputedStyle(cur).backgroundColor);
      if (bg && bg[3] > 0.05) return bg;
      cur = cur.parentElement;
    }
    return [255, 255, 255, 1];
  };
  const ratio = (fg, bg) => {
    const a = lum(fg), b = lum(bg);
    return (Math.max(a, b) + 0.05) / (Math.min(a, b) + 0.05);
  };
  const controls = [];
  const els = document.querySelectorAll('button, a[href], input, select, textarea, [role="button"]');
  els.forEach((el, idx) => {
    const style = getComputedStyle(el);
    if (style.display === "none" || style.visibility === "hidden" || Number(style.opacity) === 0) return;
    const rect = el.getBoundingClientRect();
    if (rect.width <= 0 || rect.height <= 0) return;
    const cx = rect.left + rect.width / 2;
    const cy = rect.top + rect.height / 2;
    const hit = document.elementFromPoint(cx, cy);
    const occluded = Boolean(hit && hit !== el && !el.contains(hit) && !hit.contains(el));
    const fg = parseRgb(style.color) || [0, 0, 0, 1];
    const bg = effectiveBg(el);
    const fontSize = parseFloat(style.fontSize) || 14;
    const weight = parseInt(style.fontWeight, 10) || 400;
    const isLargeText = fontSize >= 24 || (fontSize >= 18.66 && weight >= 700);
    const id = el.getAttribute("data-onto-action") || el.getAttribute("data-action") || el.id || (el.tagName.toLowerCase() + "[" + idx + "]");
    controls.push({
      selector: id,
      label: (el.getAttribute("aria-label") || el.textContent || "").trim().slice(0, 60),
      x: rect.left,
      y: rect.top,
      width: rect.width,
      height: rect.height,
      occluded,
      contrastRatio: Math.round(ratio(fg, bg) * 100) / 100,
      isLargeText,
    });
  });
  return {
    viewportWidth: window.innerWidth,
    scrollWidth: document.documentElement.scrollWidth,
    clientWidth: document.documentElement.clientWidth,
    controls,
  };
})()`

/** Evaluate a `PageGeometrySnapshot` against WCAG AA contrast, touch-target, occlusion, overlap, and overflow rules. */
export const evaluateGeometrySnapshot = (snapshot: PageGeometrySnapshot, mobileMaxWidth = 480): GeometryReport => {
  const issues: GeometryIssue[] = []
  const isMobile = snapshot.viewportWidth <= mobileMaxWidth

  if (hasHorizontalOverflow(snapshot.scrollWidth, snapshot.clientWidth)) {
    issues.push({
      code: "horizontal-overflow",
      selector: "document",
      message: `Horizontal overflow: scrollWidth ${snapshot.scrollWidth}px exceeds clientWidth ${snapshot.clientWidth}px.`,
    })
  }

  for (const ctrl of snapshot.controls) {
    if (ctrl.occluded) {
      issues.push({
        code: "occluded-control",
        selector: ctrl.selector,
        message: `Control "${ctrl.selector}" is occluded at its center point.`,
      })
    }
    if (!meetsTouchTarget(ctrl.width, ctrl.height, isMobile)) {
      issues.push({
        code: "small-touch-target",
        selector: ctrl.selector,
        message: `Control "${ctrl.selector}" (${ctrl.width}x${ctrl.height}px) is below minimum target size.`,
      })
    }
    if (!contrastRatioOk(ctrl.contrastRatio, ctrl.isLargeText)) {
      issues.push({
        code: "low-contrast",
        selector: ctrl.selector,
        message: `Control "${ctrl.selector}" contrast ratio ${ctrl.contrastRatio} fails WCAG AA.`,
      })
    }
  }

  for (let i = 0; i < snapshot.controls.length; i++) {
    const a = snapshot.controls[i]!
    for (let j = i + 1; j < snapshot.controls.length; j++) {
      const b = snapshot.controls[j]!
      if (boxesOverlap(a.x, a.y, a.x + a.width, a.y + a.height, b.x, b.y, b.x + b.width, b.y + b.height)) {
        issues.push({
          code: "overlapping-controls",
          selector: `${a.selector},${b.selector}`,
          message: `Controls "${a.selector}" and "${b.selector}" overlap.`,
        })
      }
    }
  }

  return { ok: issues.length === 0, controlCount: snapshot.controls.length, issues }
}

/** Audit live DOM geometry, occlusion, touch targets, contrast, and overflow on a browser page. */
export const auditPageGeometry = async (
  page: BrowserPageLike,
  options: GeometryAuditOptions = {}
): Promise<GeometryReport> => {
  const snapshot = options.snapshot ?? (await page.evaluate<PageGeometrySnapshot>(COLLECT_SNAPSHOT_SCRIPT))
  return evaluateGeometrySnapshot(snapshot, options.mobileMaxWidth ?? 480)
}

/** Expand text into a deterministic pseudo-locale (`en-XA` long text or `ar-XB` RTL marker) for layout stress testing. */
export const toPseudoLocaleText = (text: string, mode: "en-XA" | "ar-XB"): string => {
  if (mode === "ar-XB") {
    return `\u202E${text}\u202C`
  }
  const expanded = text
    .replaceAll("a", "åå")
    .replaceAll("e", "éé")
    .replaceAll("i", "îî")
    .replaceAll("o", "öö")
    .replaceAll("u", "üü")
  return `[${expanded}]`
}

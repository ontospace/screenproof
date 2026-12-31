// lemmascript-exempt(io-adapter): Browser-grounded CEGAR witness confirmer over pure CDP and BrowserPageLike.
import type { CdpPage } from "../../browser/cdp-client"
import type { BrowserPageLike } from "../../browser/geometry-oracle"
import { computeDigest, mintEngineReceipt, type EngineReceipt } from "../../receipt"

/** Viewport dimensions and optional root font scaling for occlusion reproduction. */
export interface CegarViewport {
  readonly width: number
  readonly height: number
  readonly fontScale?: number
}

/** Discriminated union of static/model-checker counterexample witnesses to verify in a live browser. */
export type CegarWitness =
  | { readonly kind: "css-occlusion"; readonly url: string; readonly viewport?: CegarViewport; readonly selector: string; readonly expectedOccludedBy?: string }
  | { readonly kind: "event-race"; readonly url: string; readonly actions: readonly string[]; readonly targetSelector?: string }
  | { readonly kind: "focus-cliff"; readonly url: string; readonly actions: readonly string[] }
  | { readonly kind: "jank"; readonly url: string; readonly sampleMs?: number; readonly targetFps?: 60 | 120; readonly maxFrameMs?: number }

export type CegarStatus = "confirmed" | "spurious-refined" | "inconclusive"
export type CegarMeasurements = Record<string, number | string | boolean>

/** Receipt-backed verdict returned by `confirmWitnessInBrowser`. */
export interface CegarVerdict {
  readonly witness: CegarWitness
  readonly status: CegarStatus
  readonly detail: string
  readonly measurements: CegarMeasurements
  readonly receipt: EngineReceipt
}

export interface CegarConfirmOptions {
  readonly navigate?: boolean
  readonly navigateTimeoutMs?: number
  readonly settleMs?: number
  readonly actionDelayMs?: number
}

export interface CegarBatchOptions extends CegarConfirmOptions {
  readonly maxWitnesses?: number
}

export interface CegarBatchResult {
  readonly verdicts: readonly CegarVerdict[]
  readonly confirmed: readonly CegarVerdict[]
  readonly spurious: readonly CegarVerdict[]
  readonly inconclusive: readonly CegarVerdict[]
  readonly truncated: boolean
}

type CegarPage = CdpPage | BrowserPageLike

interface OcclusionProbe {
  readonly found: boolean
  readonly invalidSelector?: boolean
  readonly zeroSize?: boolean
  readonly offscreen?: boolean
  readonly occluded?: boolean
  readonly occludedByMatches?: boolean
  readonly hitSelector?: string
  readonly width?: number
  readonly height?: number
  readonly viewportWidth?: number
  readonly viewportHeight?: number
  readonly fontScaleApplied?: number
}

interface RaceProbe {
  readonly errorCount: number
  readonly rejectionCount: number
  readonly targetFound: boolean
  readonly targetText: string
  readonly targetDisabled: boolean
  readonly targetErrorAttr: boolean
  readonly stalledLoading: boolean
}

interface FocusProbe {
  readonly activeSelector: string | null
  readonly connected: boolean
  readonly visible: boolean
}

interface JankProbe {
  readonly supported: boolean
  readonly frameCount: number
  readonly avgFrameMs: number
  readonly p95FrameMs: number
  readonly maxFrameDeltaMs: number
  readonly droppedFrames: number
}

const DEFAULT_MAX_WITNESSES = 50
const DEFAULT_SAMPLE_MS = 500
const MAX_RAF_FRAMES = 600
const RAW_SELECTOR_PREFIX = /^[#.[]/

/** Return the receipt rule ID associated with a CEGAR witness kind. */
export const cegarRuleId = (kind: CegarWitness["kind"]): string => `cegar/${kind}`

/** Escape a string for safe inclusion inside a double-quoted CSS attribute selector. */
export const escapeCssAttrValue = (value: string): string => {
  let out = ""
  for (let i = 0; i < value.length; i += 1) {
    const code = value.charCodeAt(i)
    const ch = value[i] ?? ""
    if (code === 0) out += "\\fffd "
    else if (code <= 0x1f || code === 0x7f) out += `\\${code.toString(16)} `
    else if (ch === "\\" || ch === '"') out += `\\${ch}`
    else out += ch
  }
  return out
}

/** Build a CSS selector for an action key or pass through a raw CSS selector prefix. */
export const buildActionSelector = (action: string): string => {
  if (RAW_SELECTOR_PREFIX.test(action)) return action
  const escaped = escapeCssAttrValue(action)
  return `[data-action="${escaped}"], [data-onto-action="${escaped}"]`
}

const hasNavigate = (page: CegarPage): page is CdpPage => "navigate" in page && typeof page.navigate === "function"
const toErrorMessage = (error: unknown): string => (error instanceof Error ? error.message : String(error))

const makeVerdict = (witness: CegarWitness, status: CegarStatus, detail: string, measurements: CegarMeasurements, assertionCount = 1): CegarVerdict => ({
  witness,
  status,
  detail,
  measurements,
  receipt: mintEngineReceipt({
    ruleId: cegarRuleId(witness.kind),
    engine: "browser",
    status: status === "inconclusive" ? "inconclusive" : "checked",
    queryDigest: computeDigest(JSON.stringify({ witness, status, measurements })),
    assertionCount: Math.max(1, assertionCount),
  }),
})

const maybeNavigate = async (page: CegarPage, url: string, opts: CegarConfirmOptions): Promise<void> => {
  if (opts.navigate !== false && url.length > 0 && hasNavigate(page)) {
    await page.navigate(url, opts.navigateTimeoutMs ?? 15_000)
  }
}

const maybeWait = async (page: CegarPage, ms: number): Promise<void> => {
  if (ms > 0 && page.waitForTimeout !== undefined) await page.waitForTimeout(ms)
}

const clickAction = async (page: CegarPage, action: string): Promise<void> => {
  const selector = buildActionSelector(action)
  if (page.click !== undefined) {
    await page.click(selector)
    return
  }
  const ok = await page.evaluate<boolean>(
    `(() => { try { const el = document.querySelector(${JSON.stringify(selector)}); if (!el) return false; if (typeof el.scrollIntoView === "function") el.scrollIntoView({ block: "center", inline: "center" }); if (typeof el.click === "function") el.click(); return true; } catch { return false; } })()`
  )
  if (!ok) throw new Error(`Action selector not found: ${selector}`)
}

const replayActions = async (page: CegarPage, actions: readonly string[], opts: CegarConfirmOptions): Promise<string | null> => {
  const delayMs = opts.actionDelayMs ?? 0
  for (const action of actions) {
    try {
      await clickAction(page, action)
    } catch (error) {
      return `${action}: ${toErrorMessage(error)}`
    }
    await maybeWait(page, delayMs)
  }
  return null
}

const buildOcclusionScript = (selector: string, expectedOccludedBy: string | undefined): string => `(() => {
  const describe = (el) => {
    if (!el || !el.tagName) return "none";
    const action = typeof el.getAttribute === "function" ? el.getAttribute("data-action") : null;
    return action ? '[data-action="' + action + '"]' : el.id ? "#" + el.id : String(el.tagName).toLowerCase();
  };
  let target = null;
  try { target = document.querySelector(${JSON.stringify(selector)}); } catch { return { found: false, invalidSelector: true }; }
  if (!target) return { found: false };
  const savedX = window.scrollX || 0, savedY = window.scrollY || 0;
  const r0 = target.getBoundingClientRect();
  if (r0.width <= 0 || r0.height <= 0) return { found: true, zeroSize: true, width: r0.width, height: r0.height };
  const inView = r0.top >= 0 && r0.left >= 0 && r0.bottom <= window.innerHeight && r0.right <= window.innerWidth;
  if (!inView && typeof target.scrollIntoView === "function") target.scrollIntoView({ block: "center", inline: "center" });
  const r = target.getBoundingClientRect();
  const cx = r.left + r.width / 2, cy = r.top + r.height / 2;
  const offscreen = cx < 0 || cy < 0 || cx >= window.innerWidth || cy >= window.innerHeight;
  const hit = offscreen ? null : document.elementFromPoint(cx, cy);
  const occluded = Boolean(hit && hit !== target && !target.contains(hit) && !hit.contains(target));
  let occludedByMatches = false;
  const expectedSel = ${JSON.stringify(expectedOccludedBy ?? null)};
  if (occluded && expectedSel !== null && hit) {
    try { const b = document.querySelector(expectedSel); occludedByMatches = Boolean(b && (hit === b || b.contains(hit) || hit.contains(b))); } catch { occludedByMatches = false; }
  }
  if (!inView && typeof window.scrollTo === "function") window.scrollTo(savedX, savedY);
  const rawFont = parseFloat(document.documentElement.style.fontSize || "");
  return {
    found: true, zeroSize: false, offscreen, occluded, occludedByMatches,
    hitSelector: describe(hit),
    width: Math.round(r.width * 100) / 100, height: Math.round(r.height * 100) / 100,
    viewportWidth: window.innerWidth || 0, viewportHeight: window.innerHeight || 0,
    fontScaleApplied: Number.isFinite(rawFont) && rawFont > 0 ? rawFont / 100 : 1,
  };
})()`

const buildRaceProbeScript = (targetSelector: string | undefined): string => `(() => {
  const errStore = window.__spCegarErrors;
  const errorCount = errStore && typeof errStore.errors === "number" ? errStore.errors : 0;
  const rejectionCount = errStore && typeof errStore.rejections === "number" ? errStore.rejections : 0;
  const sel = ${JSON.stringify(targetSelector ?? null)};
  if (sel === null) return { errorCount, rejectionCount, targetFound: true, targetText: "", targetDisabled: false, targetErrorAttr: false, stalledLoading: false };
  let el = null;
  try { el = document.querySelector(sel); } catch { el = null; }
  if (!el) return { errorCount, rejectionCount, targetFound: false, targetText: "", targetDisabled: false, targetErrorAttr: false, stalledLoading: false };
  const ga = (k) => (typeof el.getAttribute === "function" ? el.getAttribute(k) : null);
  const dataError = ga("data-error");
  return {
    errorCount, rejectionCount, targetFound: true,
    targetText: String(el.textContent || "").trim().slice(0, 120),
    targetDisabled: Boolean(el.disabled),
    targetErrorAttr: ga("aria-invalid") === "true" || (dataError !== null && dataError !== "" && dataError !== "false"),
    stalledLoading: ga("aria-busy") === "true",
  };
})()`

const INSTALL_RACE_WATCH_SCRIPT = `(() => {
  if (window.__spCegarErrors) return true;
  const store = { errors: 0, rejections: 0 };
  window.__spCegarErrors = store;
  if (typeof window.addEventListener === "function") {
    window.addEventListener("error", () => { store.errors += 1; });
    window.addEventListener("unhandledrejection", () => { store.rejections += 1; });
  }
  return true;
})()`

const FOCUS_PROBE_SCRIPT = `(() => {
  const el = document.activeElement;
  if (!el || el === document.body || el === document.documentElement) return { activeSelector: null, connected: true, visible: false };
  const style = getComputedStyle(el), rect = el.getBoundingClientRect();
  const visible = style.display !== "none" && style.visibility !== "hidden" && rect.width > 0 && rect.height > 0;
  const action = typeof el.getAttribute === "function" ? el.getAttribute("data-action") : null;
  const sel = action ? '[data-action="' + action + '"]' : el.id ? "#" + el.id : String(el.tagName || "unknown").toLowerCase();
  return { activeSelector: sel, connected: el.isConnected !== false, visible };
})()`

const buildJankScript = (sampleMs: number, budgetMs: number): string => `new Promise((resolve) => {
  if (typeof requestAnimationFrame !== "function" || typeof performance !== "object") {
    resolve({ supported: false, frameCount: 0, avgFrameMs: 0, p95FrameMs: 0, maxFrameDeltaMs: 0, droppedFrames: 0 });
    return;
  }
  const deltas = [];
  const start = performance.now();
  let last = start;
  const step = (now) => {
    const dt = now - last;
    last = now;
    if (deltas.length > 0 || dt > 0) deltas.push(Math.round(dt * 100) / 100);
    if (now - start >= ${sampleMs} || deltas.length >= ${MAX_RAF_FRAMES}) {
      const sorted = deltas.slice().sort((a, b) => a - b);
      const sum = deltas.reduce((acc, v) => acc + v, 0);
      const p95Idx = sorted.length === 0 ? 0 : Math.min(sorted.length - 1, Math.floor(sorted.length * 0.95));
      resolve({
        supported: true, frameCount: deltas.length,
        avgFrameMs: deltas.length === 0 ? 0 : Math.round((sum / deltas.length) * 100) / 100,
        p95FrameMs: sorted.length === 0 ? 0 : sorted[p95Idx],
        maxFrameDeltaMs: sorted.length === 0 ? 0 : sorted[sorted.length - 1],
        droppedFrames: deltas.filter((d) => d > ${budgetMs}).length,
      });
      return;
    }
    requestAnimationFrame(step);
  };
  requestAnimationFrame(step);
})`

const confirmCssOcclusion = async (page: CegarPage, witness: Extract<CegarWitness, { readonly kind: "css-occlusion" }>, opts: CegarConfirmOptions): Promise<CegarVerdict> => {
  if (witness.viewport !== undefined && page.setViewport !== undefined) {
    await page.setViewport(witness.viewport.width, witness.viewport.height, 1)
  }
  await maybeNavigate(page, witness.url, opts)
  if (witness.viewport?.fontScale !== undefined) {
    const pct = Math.max(25, Math.round(witness.viewport.fontScale * 100))
    await page.evaluate<void>(`(() => { document.documentElement.style.fontSize = "${pct}%"; })()`)
  }
  await maybeWait(page, opts.settleMs ?? 0)
  const probe = await page.evaluate<OcclusionProbe>(buildOcclusionScript(witness.selector, witness.expectedOccludedBy))
  const measurements: CegarMeasurements = {
    found: probe.found,
    occluded: probe.occluded ?? false,
    width: probe.width ?? 0,
    height: probe.height ?? 0,
    viewportWidth: probe.viewportWidth ?? witness.viewport?.width ?? 0,
    viewportHeight: probe.viewportHeight ?? witness.viewport?.height ?? 0,
    fontScale: probe.fontScaleApplied ?? witness.viewport?.fontScale ?? 1,
    hitSelector: probe.hitSelector ?? "none",
  }
  if (probe.invalidSelector === true) return makeVerdict(witness, "inconclusive", `Invalid CSS selector "${witness.selector}".`, measurements)
  if (!probe.found) return makeVerdict(witness, "inconclusive", `Selector "${witness.selector}" not found in DOM.`, measurements)
  if (probe.zeroSize === true) return makeVerdict(witness, "inconclusive", `Selector "${witness.selector}" rendered with zero size.`, measurements)
  if (probe.offscreen === true) return makeVerdict(witness, "inconclusive", `Selector "${witness.selector}" remained offscreen after scrollIntoView.`, measurements)
  if (probe.occluded === true) {
    if (witness.expectedOccludedBy !== undefined) {
      measurements.occludedByMatches = probe.occludedByMatches ?? false
      if (probe.occludedByMatches !== true) {
        return makeVerdict(witness, "spurious-refined", `Element "${witness.selector}" hit "${probe.hitSelector}", not "${witness.expectedOccludedBy}".`, measurements, 2)
      }
    }
    return makeVerdict(witness, "confirmed", `Confirmed occlusion of "${witness.selector}" by "${probe.hitSelector}".`, measurements, 2)
  }
  return makeVerdict(witness, "spurious-refined", `Element "${witness.selector}" is not occluded at ${measurements.viewportWidth}x${measurements.viewportHeight}.`, measurements, 2)
}

const confirmEventRace = async (page: CegarPage, witness: Extract<CegarWitness, { readonly kind: "event-race" }>, opts: CegarConfirmOptions): Promise<CegarVerdict> => {
  await maybeNavigate(page, witness.url, opts)
  if (witness.actions.length === 0) return makeVerdict(witness, "inconclusive", "event-race witness has no actions to replay.", { actionCount: 0 })
  await page.evaluate<boolean>(INSTALL_RACE_WATCH_SCRIPT)
  const before = await page.evaluate<RaceProbe>(buildRaceProbeScript(witness.targetSelector))
  const failure = await replayActions(page, witness.actions, opts)
  if (failure !== null) return makeVerdict(witness, "inconclusive", `Action failed during replay (${failure}).`, { actionCount: witness.actions.length, failedAction: failure })
  await maybeWait(page, opts.settleMs ?? 50)
  const after = await page.evaluate<RaceProbe>(buildRaceProbeScript(witness.targetSelector))
  const newErrors = Math.max(0, after.errorCount - before.errorCount)
  const newRejections = Math.max(0, after.rejectionCount - before.rejectionCount)
  const targetVanished = witness.targetSelector !== undefined && before.targetFound && !after.targetFound
  const measurements: CegarMeasurements = {
    actionCount: witness.actions.length,
    newErrors,
    newRejections,
    targetFound: after.targetFound,
    targetVanished,
    targetErrorAttr: after.targetErrorAttr,
    stalledLoading: after.stalledLoading,
    targetDisabled: after.targetDisabled,
  }
  if (witness.targetSelector !== undefined && !before.targetFound && !after.targetFound) {
    return makeVerdict(witness, "inconclusive", `Target "${witness.targetSelector}" was absent before and after replay.`, measurements)
  }
  if (newErrors > 0 || newRejections > 0 || targetVanished || after.targetErrorAttr || after.stalledLoading) {
    const reason =
      newErrors > 0
        ? `${newErrors} runtime error(s)`
        : newRejections > 0
          ? `${newRejections} unhandled rejection(s)`
          : targetVanished
            ? "target disappeared"
            : after.targetErrorAttr
              ? "target error state"
              : "stalled aria-busy"
    return makeVerdict(witness, "confirmed", `Confirmed event race after ${witness.actions.length} action(s): ${reason}.`, measurements, witness.actions.length + 1)
  }
  return makeVerdict(witness, "spurious-refined", `Replayed ${witness.actions.length} action(s) with zero errors or stalled state.`, measurements, witness.actions.length + 1)
}

const confirmFocusCliff = async (page: CegarPage, witness: Extract<CegarWitness, { readonly kind: "focus-cliff" }>, opts: CegarConfirmOptions): Promise<CegarVerdict> => {
  await maybeNavigate(page, witness.url, opts)
  if (witness.actions.length === 0) return makeVerdict(witness, "inconclusive", "focus-cliff witness has no actions to replay.", { actionCount: 0 })
  const before = await page.evaluate<FocusProbe>(FOCUS_PROBE_SCRIPT)
  const failure = await replayActions(page, witness.actions, opts)
  if (failure !== null)
    return makeVerdict(witness, "inconclusive", `Action failed during focus-cliff replay (${failure}).`, { actionCount: witness.actions.length, failedAction: failure })
  await maybeWait(page, opts.settleMs ?? 0)
  const after = await page.evaluate<FocusProbe>(FOCUS_PROBE_SCRIPT)
  const cliff = after.activeSelector === null || !after.connected || !after.visible
  const measurements: CegarMeasurements = {
    actionCount: witness.actions.length,
    beforeActive: before.activeSelector ?? "body",
    afterActive: after.activeSelector ?? "body",
    afterConnected: after.connected,
    afterVisible: after.visible,
    cliffDetected: cliff,
  }
  if (cliff) return makeVerdict(witness, "confirmed", `Confirmed focus cliff: activeElement moved to "${measurements.afterActive}".`, measurements, 2)
  return makeVerdict(witness, "spurious-refined", `No focus cliff: focus remained on "${after.activeSelector}".`, measurements, 2)
}

const confirmJank = async (page: CegarPage, witness: Extract<CegarWitness, { readonly kind: "jank" }>, opts: CegarConfirmOptions): Promise<CegarVerdict> => {
  await maybeNavigate(page, witness.url, opts)
  const targetFps = witness.targetFps ?? 60
  const sampleMs = Math.min(5_000, Math.max(50, witness.sampleMs ?? DEFAULT_SAMPLE_MS))
  const budgetMs = witness.maxFrameMs ?? Math.round((1000 / targetFps) * 1.5 * 100) / 100
  const probe = await page.evaluate<JankProbe>(buildJankScript(sampleMs, budgetMs))
  const measurements: CegarMeasurements = {
    supported: probe.supported,
    sampleMs,
    targetFps,
    budgetMs,
    frameCount: probe.frameCount,
    avgFrameMs: probe.avgFrameMs,
    p95FrameMs: probe.p95FrameMs,
    maxFrameDeltaMs: probe.maxFrameDeltaMs,
    droppedFrames: probe.droppedFrames,
  }
  if (!probe.supported || probe.frameCount < 2) return makeVerdict(witness, "inconclusive", `Insufficient frames (${probe.frameCount}) or rAF unavailable.`, measurements)
  if (probe.maxFrameDeltaMs > budgetMs || probe.p95FrameMs > budgetMs) {
    return makeVerdict(witness, "confirmed", `Confirmed jank at ${targetFps}fps: max=${probe.maxFrameDeltaMs}ms, p95=${probe.p95FrameMs}ms.`, measurements, probe.frameCount)
  }
  return makeVerdict(
    witness,
    "spurious-refined",
    `Frame pacing met ${targetFps}fps budget: max=${probe.maxFrameDeltaMs}ms, p95=${probe.p95FrameMs}ms.`,
    measurements,
    probe.frameCount
  )
}

/** Ground one static/model-checker witness in a live browser page and return a receipt-backed verdict. */
export const confirmWitnessInBrowser = async (page: CegarPage, witness: CegarWitness, opts: CegarConfirmOptions = {}): Promise<CegarVerdict> => {
  switch (witness.kind) {
    case "css-occlusion":
      return confirmCssOcclusion(page, witness, opts)
    case "event-race":
      return confirmEventRace(page, witness, opts)
    case "focus-cliff":
      return confirmFocusCliff(page, witness, opts)
    case "jank":
      return confirmJank(page, witness, opts)
  }
}

/** Sequentially validate a bounded batch of CEGAR witnesses and partition confirmed, spurious, and inconclusive verdicts. */
export const refineFindingsWithBrowser = async (page: CegarPage, witnesses: readonly CegarWitness[], opts: CegarBatchOptions = {}): Promise<CegarBatchResult> => {
  const maxWitnesses = Math.max(0, opts.maxWitnesses ?? DEFAULT_MAX_WITNESSES)
  const verdicts: CegarVerdict[] = []
  const confirmed: CegarVerdict[] = []
  const spurious: CegarVerdict[] = []
  const inconclusive: CegarVerdict[] = []
  for (const witness of witnesses.slice(0, maxWitnesses)) {
    let verdict: CegarVerdict
    try {
      verdict = await confirmWitnessInBrowser(page, witness, opts)
    } catch (error) {
      verdict = makeVerdict(witness, "inconclusive", `Browser check threw: ${toErrorMessage(error)}`, { error: true })
    }
    verdicts.push(verdict)
    if (verdict.status === "confirmed") confirmed.push(verdict)
    else if (verdict.status === "spurious-refined") spurious.push(verdict)
    else inconclusive.push(verdict)
  }
  return { verdicts, confirmed, spurious, inconclusive, truncated: witnesses.length > maxWitnesses }
}

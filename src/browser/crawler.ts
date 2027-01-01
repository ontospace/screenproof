// Active DOM statechart crawler supporting Blood.checkpoint/restore with backend reset hook and Chromium reload fallback.
import type { Statechart } from "../check/statechart/types"
import { auditPageGeometry, type BrowserPageLike, type GeometryIssue } from "./geometry-oracle"

/** Rollback mechanism used during statechart exploration. */
export type CrawlRollbackMode = "blood-checkpoint" | "reload" | "none"

/** Options for `crawlStatechart`. */
export interface CrawlerOptions {
  /** Convert an `actionKey` into a DOM selector. Defaults to `[data-screenproof-action]`, `[data-action]`, `[data-testid]`, `button:not(:disabled)`, `[role="button"]`, `a[href]`, and `[data-onto-action]`. */
  readonly selectorForAction?: (actionKey: string) => string
  /** Query which action keys are currently visible and enabled on the page. */
  readonly listPresentActions?: (page: BrowserPageLike, actionKeys: readonly string[]) => Promise<readonly string[]>
  /** Maximum number of clicks performed during exploration (default `100`). */
  readonly maxClicks?: number
  /** Run `auditPageGeometry` after each transition (default `true`). */
  readonly auditGeometry?: boolean
  /** Mobile threshold width forwarded to `auditPageGeometry`. */
  readonly mobileMaxWidth?: number
  /** Optional wait after each click in milliseconds (default `0`). */
  readonly settleMs?: number
  /** Snapshot DOM state (e.g., `Blood.checkpoint`). Auto-detected on `CdpPage` when omitted. */
  readonly checkpoint?: () => Promise<void>
  /** Restore DOM state (e.g., `Blood.restore`). Auto-detected on `CdpPage` when omitted. */
  readonly restore?: () => Promise<void>
  /** Optional reload fallback used when checkpoint/restore is unavailable (e.g., Chromium). */
  readonly reload?: () => Promise<void>
  /** Optional hook to reset server/backend state whenever a mutating action is rolled back. */
  readonly resetBackend?: () => Promise<void>
  /** Action keys that mutate backend state. When omitted and `resetBackend` is set, every rollback resets the backend. */
  readonly mutatingActions?: readonly string[]
  /** Roll back to the initial checkpoint after each action fails or to explore sibling actions independently. */
  readonly rollbackBetweenActions?: boolean
  /** Disable automatic `Blood.checkpoint` / `Blood.restore` usage even when present on `page`. */
  readonly useCheckpoint?: boolean
}

/** Failure entry reported by the model-guided active DOM crawler. */
export interface CrawlFailure {
  readonly actionKey: string
  readonly reason: "click-error" | "geometry-issue" | "unreachable-dom-action"
  readonly replayTrace: readonly string[]
  readonly message: string
  readonly geometryIssues?: readonly GeometryIssue[]
}

/** Result returned by `crawlStatechart`. */
export interface CrawlReport {
  readonly ok: boolean
  readonly visitedActions: readonly string[]
  readonly missingDomActions: readonly string[]
  readonly clickCount: number
  readonly failures: readonly CrawlFailure[]
  readonly rollbackMode?: CrawlRollbackMode
  readonly checkpointCount?: number
  readonly restoreCount?: number
  readonly backendResetCount?: number
}

interface RollbackAdapter {
  readonly mode: CrawlRollbackMode
  readonly checkpoint: (() => Promise<void>) | undefined
  readonly restore: (() => Promise<void>) | undefined
  readonly reload: (() => Promise<void>) | undefined
}

const RAW_SELECTOR_PREFIX = /^[#.[]/
const DEFAULT_MAX_CLICKS = 100
const DEFAULT_MOBILE_MAX_WIDTH = 480
const MAX_RESTORE_ATTEMPTS = 4
const RESTORE_RETRY_STEP_MS = 25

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

const buildActionSelectorList = (escaped: string): string =>
  [
    `[data-screenproof-action="${escaped}"]`,
    `[data-action="${escaped}"]`,
    `[data-testid="${escaped}"]`,
    `button[name="${escaped}"]:not(:disabled)`,
    `button[aria-label="${escaped}"]:not(:disabled)`,
    `[role="button"][aria-label="${escaped}"]`,
    `a[href][aria-label="${escaped}"]`,
    `[data-onto-action="${escaped}"]`,
  ].join(", ")

/** Build a CSS selector for an action key or pass through a raw CSS selector prefix. */
export const buildActionSelector = (action: string): string => {
  if (RAW_SELECTOR_PREFIX.test(action)) return action
  return buildActionSelectorList(escapeCssAttrValue(action))
}

const STATE_HASH_SCRIPT = `(() => {
  const parts = [];
  if (typeof location === "object" && location !== null && typeof location.href === "string") parts.push("url:" + location.href);
  if (typeof document === "object" && document !== null) {
    if (typeof document.title === "string" && document.title.length > 0) parts.push("title:" + document.title);
    if (typeof document.querySelectorAll === "function") {
      const nodes = document.querySelectorAll('[data-screenproof-action],[data-action],[data-onto-action],[data-testid],button,[role="button"],[role="dialog"],a[href],[aria-expanded],[aria-selected],[aria-checked],[aria-current]');
      for (const el of nodes) {
        const style = typeof getComputedStyle === "function" ? getComputedStyle(el) : null;
        if (style && (style.display === "none" || style.visibility === "hidden")) continue;
        if (typeof el.getClientRects === "function" && el.getClientRects().length === 0) continue;
        const ga = (k) => (typeof el.getAttribute === "function" ? el.getAttribute(k) || "" : "");
        parts.push([
          el.tagName || "",
          el.id || "",
          ga("data-screenproof-action") || ga("data-action") || ga("data-onto-action") || ga("data-testid"),
          el.disabled ? "d" : "e",
          ga("aria-expanded"),
          ga("aria-selected"),
          ga("aria-checked"),
          ga("aria-current"),
          ga("aria-hidden"),
          String(el.textContent || "").trim().slice(0, 32),
        ].join(":"));
      }
    }
    if (document.body && typeof document.body.textContent === "string") {
      parts.push("body:" + document.body.textContent.trim().slice(0, 512));
    }
  }
  const input = parts.join("|");
  let hash = 2166136261;
  for (let i = 0; i < input.length; i += 1) {
    hash ^= input.charCodeAt(i);
    hash = Math.imul(hash, 16777619);
  }
  return (hash >>> 0).toString(16).padStart(8, "0");
})()`

const captureStateHash = async (page: BrowserPageLike): Promise<string> => {
  const hash = await page.evaluate<unknown>(STATE_HASH_SCRIPT)
  return typeof hash === "string" && hash.length > 0 ? hash : "00000000"
}

const defaultListPresentActions = async (page: BrowserPageLike, actionKeys: readonly string[]): Promise<readonly string[]> =>
  page.evaluate<string[]>(
    `(() => {
      const keys = ${JSON.stringify(actionKeys)};
      const escapeAttr = (value) => {
        let out = "";
        for (let i = 0; i < value.length; i += 1) {
          const code = value.charCodeAt(i);
          const ch = value[i];
          if (code === 0) out += "\\\\fffd ";
          else if (code <= 0x1f || code === 0x7f) out += "\\\\" + code.toString(16) + " ";
          else if (ch === "\\\\" || ch === '"') out += "\\\\" + ch;
          else out += ch;
        }
        return out;
      };
      const selectorFor = (escaped) =>
        '[data-screenproof-action="' + escaped + '"], ' +
        '[data-action="' + escaped + '"], ' +
        '[data-testid="' + escaped + '"], ' +
        'button[name="' + escaped + '"]:not(:disabled), ' +
        'button[aria-label="' + escaped + '"]:not(:disabled), ' +
        '[role="button"][aria-label="' + escaped + '"], ' +
        'a[href][aria-label="' + escaped + '"], ' +
        '[data-onto-action="' + escaped + '"]';
      return keys.filter((k) => {
        const el = document.querySelector(selectorFor(escapeAttr(k)));
        if (!el) return false;
        const style = getComputedStyle(el);
        if (style.display === "none" || style.visibility === "hidden" || el.disabled) return false;
        if (typeof el.getClientRects === "function" && el.getClientRects().length === 0) return false;
        return true;
      });
    })()`
  )

const collectExpectedActions = (chart: Statechart): string[] => {
  const seen = new Set<string>(chart.expectedActions ?? [])
  for (const tx of chart.transitions) {
    if (tx.actionKey !== undefined) seen.add(tx.actionKey)
  }
  return [...seen].sort()
}

const resolveRollbackAdapter = (page: BrowserPageLike, options: CrawlerOptions): RollbackAdapter => {
  const candidate = page as { checkpoint?: () => Promise<void>; restore?: () => Promise<void>; reload?: () => Promise<void> }
  const reloadFn = options.reload ?? (typeof candidate.reload === "function" ? () => candidate.reload!() : undefined)
  if (options.useCheckpoint !== false && options.checkpoint !== undefined && options.restore !== undefined) {
    return { mode: "blood-checkpoint", checkpoint: options.checkpoint, restore: options.restore, reload: reloadFn }
  }
  if (options.useCheckpoint !== false && typeof candidate.checkpoint === "function" && typeof candidate.restore === "function") {
    return {
      mode: "blood-checkpoint",
      checkpoint: () => candidate.checkpoint!(),
      restore: () => candidate.restore!(),
      reload: reloadFn,
    }
  }
  if (reloadFn !== undefined) {
    return { mode: "reload", checkpoint: undefined, restore: undefined, reload: reloadFn }
  }
  return { mode: "none", checkpoint: undefined, restore: undefined, reload: undefined }
}

/**
 * Crawl a live DOM page using a `Statechart` as the exploration oracle.
 * Uses `Blood.checkpoint`/`Blood.restore` when available (paired with `resetBackend()`
 * for mutating actions) and falls back cleanly to page reload on Chromium.
 */
export const crawlStatechart = async (page: BrowserPageLike, chart: Statechart, options: CrawlerOptions = {}): Promise<CrawlReport> => {
  const maxClicks = options.maxClicks ?? DEFAULT_MAX_CLICKS
  const selectorFor = options.selectorForAction ?? ((actionKey: string): string => buildActionSelectorList(escapeCssAttrValue(actionKey)))
  const listPresent = options.listPresentActions ?? defaultListPresentActions
  const checkGeo = options.auditGeometry !== false
  const expected = collectExpectedActions(chart)
  const mutatingSet = options.mutatingActions !== undefined ? new Set(options.mutatingActions) : undefined
  const rollbackBetween = options.rollbackBetweenActions === true
  const rollback = resolveRollbackAdapter(page, options)
  let activeRollbackMode: CrawlRollbackMode = rollback.mode

  const visitedPairs = new Set<string>()
  const visitedActions = new Set<string>()
  const failures: CrawlFailure[] = []
  const trace: string[] = []
  let clickCount = 0
  let checkpointCount = 0
  let restoreCount = 0
  let backendResetCount = 0

  const shouldResetBackend = (actionKey: string): boolean => {
    if (options.resetBackend === undefined) return false
    if (mutatingSet === undefined) return true
    return mutatingSet.has(actionKey)
  }

  const doRollback = async (actionKey: string): Promise<void> => {
    if (activeRollbackMode === "blood-checkpoint" && rollback.restore !== undefined) {
      let restored = false
      let lastError: unknown
      for (let attempt = 0; attempt < MAX_RESTORE_ATTEMPTS; attempt += 1) {
        try {
          await rollback.restore()
          restoreCount += 1
          restored = true
          break
        } catch (error) {
          lastError = error
          const msg = error instanceof Error ? error.message : String(error)
          if (attempt < MAX_RESTORE_ATTEMPTS - 1 && /in flight|pending work|idle document/i.test(msg)) {
            await new Promise<void>((resolve) => {
              setTimeout(resolve, RESTORE_RETRY_STEP_MS * (attempt + 1))
            })
            continue
          }
          break
        }
      }
      if (!restored) {
        if (rollback.reload === undefined) throw lastError
        activeRollbackMode = "reload"
        await rollback.reload()
        restoreCount += 1
      }
    } else if (activeRollbackMode === "reload" && rollback.reload !== undefined) {
      await rollback.reload()
      restoreCount += 1
    }
    if (shouldResetBackend(actionKey) && options.resetBackend !== undefined) {
      await options.resetBackend()
      backendResetCount += 1
    }
  }

  if (rollback.checkpoint !== undefined) {
    try {
      await rollback.checkpoint()
      checkpointCount += 1
    } catch {
      activeRollbackMode = rollback.reload !== undefined ? "reload" : "none"
    }
  }

  if (checkGeo) {
    const initialGeo = await auditPageGeometry(page, { mobileMaxWidth: options.mobileMaxWidth ?? DEFAULT_MOBILE_MAX_WIDTH })
    if (!initialGeo.ok) {
      failures.push({
        actionKey: "__initial__",
        reason: "geometry-issue",
        replayTrace: [],
        message: `Initial page failed geometry audit (${initialGeo.issues.length} issue(s)).`,
        geometryIssues: initialGeo.issues,
      })
    }
  }

  while (clickCount < maxClicks) {
    const stateHash = await captureStateHash(page)
    const present = await listPresent(page, expected)
    const nextAction = present.find((action) => !visitedPairs.has(`${stateHash}::${action}`))
    if (nextAction === undefined) break
    visitedPairs.add(`${stateHash}::${nextAction}`)
    visitedActions.add(nextAction)
    trace.push(nextAction)
    clickCount += 1

    if (!page.click) {
      failures.push({
        actionKey: nextAction,
        reason: "click-error",
        replayTrace: [...trace],
        message: `BrowserPageLike does not implement click() for action "${nextAction}".`,
      })
      continue
    }

    let actionFailed = false
    try {
      await page.click(selectorFor(nextAction))
      if (options.settleMs !== undefined && options.settleMs > 0 && page.waitForTimeout !== undefined) {
        await page.waitForTimeout(options.settleMs)
      }
      if (checkGeo) {
        const geo = await auditPageGeometry(page, { mobileMaxWidth: options.mobileMaxWidth ?? DEFAULT_MOBILE_MAX_WIDTH })
        if (!geo.ok) {
          actionFailed = true
          failures.push({
            actionKey: nextAction,
            reason: "geometry-issue",
            replayTrace: [...trace],
            message: `Action "${nextAction}" led to ${geo.issues.length} geometry issue(s).`,
            geometryIssues: geo.issues,
          })
        }
      }
    } catch (error) {
      actionFailed = true
      failures.push({
        actionKey: nextAction,
        reason: "click-error",
        replayTrace: [...trace],
        message: error instanceof Error ? error.message : String(error),
      })
    }

    if (rollbackBetween || actionFailed) {
      if (rollback.mode !== "none" || shouldResetBackend(nextAction)) {
        try {
          await doRollback(nextAction)
          trace.length = 0
        } catch (error) {
          failures.push({
            actionKey: nextAction,
            reason: "click-error",
            replayTrace: [...trace],
            message: `Rollback failed after "${nextAction}": ${error instanceof Error ? error.message : String(error)}`,
          })
        }
      }
    }
  }

  const missingDomActions = expected.filter((action) => !visitedActions.has(action))
  for (const missing of missingDomActions) {
    failures.push({
      actionKey: missing,
      reason: "unreachable-dom-action",
      replayTrace: [...trace],
      message: `Expected action "${missing}" was never reachable in the live DOM.`,
    })
  }

  return {
    ok: failures.length === 0,
    visitedActions: [...visitedActions].sort(),
    missingDomActions,
    clickCount,
    failures,
    rollbackMode: activeRollbackMode,
    checkpointCount,
    restoreCount,
    backendResetCount,
  }
}

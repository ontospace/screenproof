// lemmascript-exempt(io-adapter): Active DOM statechart crawler supporting Blood.checkpoint/restore with backend reset hook and Chromium reload fallback.
import type { Statechart } from "../statechart/types"
import { auditPageGeometry, type BrowserPageLike, type GeometryIssue } from "./geometry-oracle"

/** Rollback mechanism used during statechart exploration. */
export type CrawlRollbackMode = "blood-checkpoint" | "reload" | "none"

/** Options for `crawlStatechart`. */
export interface CrawlerOptions {
  /** Convert an `actionKey` into a DOM selector. Defaults to `[data-action="<k>"], [data-onto-action="<k>"]`. */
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

const escapeCssAttrValue = (value: string): string => {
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

const defaultSelectorForAction = (actionKey: string): string => {
  const escaped = escapeCssAttrValue(actionKey)
  return `[data-action="${escaped}"], [data-onto-action="${escaped}"]`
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
      return keys.filter((k) => {
        const escaped = escapeAttr(k);
        const el = document.querySelector('[data-action="' + escaped + '"], [data-onto-action="' + escaped + '"]');
        if (!el) return false;
        const style = getComputedStyle(el);
        return style.display !== "none" && style.visibility !== "hidden" && !el.disabled;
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
  const maxClicks = options.maxClicks ?? 100
  const selectorFor = options.selectorForAction ?? defaultSelectorForAction
  const listPresent = options.listPresentActions ?? defaultListPresentActions
  const checkGeo = options.auditGeometry !== false
  const expected = collectExpectedActions(chart)
  const mutatingSet = options.mutatingActions !== undefined ? new Set(options.mutatingActions) : undefined
  const rollbackBetween = options.rollbackBetweenActions === true
  const rollback = resolveRollbackAdapter(page, options)
  let activeRollbackMode: CrawlRollbackMode = rollback.mode

  const visited = new Set<string>()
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
      for (let attempt = 0; attempt < 4; attempt += 1) {
        try {
          await rollback.restore()
          restoreCount += 1
          restored = true
          break
        } catch (error) {
          lastError = error
          const msg = error instanceof Error ? error.message : String(error)
          if (attempt < 3 && /in flight|pending work|idle document/i.test(msg)) {
            await new Promise<void>((resolve) => {
              setTimeout(resolve, 25 * (attempt + 1))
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
    const initialGeo = await auditPageGeometry(page, { mobileMaxWidth: options.mobileMaxWidth ?? 480 })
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
    const present = await listPresent(page, expected)
    const nextAction = present.find((action) => !visited.has(action))
    if (nextAction === undefined) break
    visited.add(nextAction)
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
        const geo = await auditPageGeometry(page, { mobileMaxWidth: options.mobileMaxWidth ?? 480 })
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

  const missingDomActions = expected.filter((action) => !visited.has(action))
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
    visitedActions: [...visited].sort(),
    missingDomActions,
    clickCount,
    failures,
    rollbackMode: activeRollbackMode,
    checkpointCount,
    restoreCount,
    backendResetCount,
  }
}

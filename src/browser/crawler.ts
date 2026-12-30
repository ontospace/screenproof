// lemmascript-exempt(io-adapter): Prototype module kept or replaced in Waves 2-5.
import type { Statechart } from "../statechart/types"
import { auditPageGeometry, type BrowserPageLike, type GeometryIssue } from "./geometry-oracle"

/** Options for `crawlStatechart`. */
export interface CrawlerOptions {
  /** Convert an `actionKey` into a DOM selector. Defaults to `[data-action="<k>"], [data-onto-action="<k>"]`. */
  readonly selectorForAction?: (actionKey: string) => string
  /** Query which selectors are currently visible and enabled on the page. */
  readonly listPresentActions?: (page: BrowserPageLike, actionKeys: readonly string[]) => Promise<readonly string[]>
  /** Maximum number of clicks performed during exploration (default `100`). */
  readonly maxClicks?: number
  /** Run `auditPageGeometry` after each transition (default `true`). */
  readonly auditGeometry?: boolean
  /** Mobile threshold width forwarded to `auditPageGeometry`. */
  readonly mobileMaxWidth?: number
  /** Optional wait after each click in milliseconds (default `0`). */
  readonly settleMs?: number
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
}

const defaultSelectorForAction = (actionKey: string): string => `[data-action="${actionKey}"], [data-onto-action="${actionKey}"]`

const defaultListPresentActions = async (page: BrowserPageLike, actionKeys: readonly string[]): Promise<readonly string[]> => {
  return page.evaluate<string[]>(
    `(() => {
      const keys = ${JSON.stringify(actionKeys)};
      return keys.filter((k) => {
        const el = document.querySelector('[data-action="' + k + '"], [data-onto-action="' + k + '"]');
        if (!el) return false;
        const style = getComputedStyle(el);
        return style.display !== "none" && style.visibility !== "hidden" && !el.disabled;
      });
    })()`
  )
}

const collectExpectedActions = (chart: Statechart): string[] => {
  const seen = new Set<string>(chart.expectedActions ?? [])
  for (const tx of chart.transitions) {
    if (tx.actionKey !== undefined) seen.add(tx.actionKey)
  }
  return [...seen].sort()
}

/**
 * Crawl a live DOM page using a `Statechart` as the exploration oracle.
 * Clicks reachable action controls, checks geometry at each step, and reports
 * unreachable DOM actions with minimal replay traces.
 */
export const crawlStatechart = async (
  page: BrowserPageLike,
  chart: Statechart,
  options: CrawlerOptions = {}
): Promise<CrawlReport> => {
  const maxClicks = options.maxClicks ?? 100
  const selectorFor = options.selectorForAction ?? defaultSelectorForAction
  const listPresent = options.listPresentActions ?? defaultListPresentActions
  const checkGeo = options.auditGeometry !== false
  const expected = collectExpectedActions(chart)
  const visited = new Set<string>()
  const failures: CrawlFailure[] = []
  const trace: string[] = []
  let clickCount = 0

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

    try {
      await page.click(selectorFor(nextAction))
      if (options.settleMs && options.settleMs > 0 && page.waitForTimeout) {
        await page.waitForTimeout(options.settleMs)
      }
      if (checkGeo) {
        const geo = await auditPageGeometry(page, { mobileMaxWidth: options.mobileMaxWidth ?? 480 })
        if (!geo.ok) {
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
      failures.push({
        actionKey: nextAction,
        reason: "click-error",
        replayTrace: [...trace],
        message: error instanceof Error ? error.message : String(error),
      })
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
  }
}

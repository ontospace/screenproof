# Browser oracle

Run live geometry, focus, reflow, CLS, security header, jank, and optional statechart checks against a running URL using the CLI:

```sh
bunx screenproof crawl http://127.0.0.1:4173 --engine auto --html screenproof-report.html
```

Or use `@ontoapp/screenproof/browser` directly from Node or Bun:

```ts
import { auditPageGeometry, auditPageJank, launchBrowser, writeHtmlReport } from "@ontoapp/screenproof/browser"

const session = await launchBrowser({ engine: "auto", strictLayout: false })
if (session.status !== "ready") {
  throw new Error(`${session.reason} (${session.hint})`)
}

try {
  await session.page.navigate("http://127.0.0.1:4173")
  const report = await auditPageGeometry(session.page)
  const jank = await auditPageJank(session.page, { sampleMs: 400 })
  if (!report.ok || !jank.ok) {
    writeHtmlReport("screenproof-report.html", {
      title: "Browser oracle failure",
      targetUrl: "http://127.0.0.1:4173",
      engine: session.engine,
      geometry: report,
    })
    process.exitCode = 1
  }
} finally {
  await session.close()
}
```

## Probes run by `screenproof crawl`

`screenproof crawl <url>` runs these probes in sequence (with non-fatal probe errors recorded in `receipt.trustBoundary`):

1. **Geometry oracle (`auditPageGeometry`)** — occlusion, touch targets, WCAG AA contrast, overlap, and horizontal overflow (`browser/*`).
2. **Focus not obscured (`auditFocusNotObscured`)** — verifies focused controls are not covered by sticky or fixed chrome (`browser/focus-obscured`).
3. **Focus cliff (`auditFocusCliff`)** — when a dialog opener/close pair is present (`[aria-haspopup=dialog], [data-dialog-open]` and `[data-dialog-close], [aria-label=Close]`), verifies closing restores focus (`browser/focus-cliff`).
4. **Reflow (`auditReflow`)** — checks horizontal overflow across `320px`, `390px`, and `1280px` viewports (`browser/reflow-overflow`).
5. **Paired-state CLS (`auditClsPairedState`)** — checks layout shift across scroll/state transitions (`browser/cls-shift`).
6. **Live route headers (`auditLiveRouteHeaders`)** — inspects HTTP security response headers on the target route (`browser/missing-security-header`, reported as `warning`).
7. **Live jank oracle (`auditPageJank`)** — samples `requestAnimationFrame` deltas (`sampleMs: 400`) and buffered `PerformanceObserver` entries (`longtask`, `long-animation-frame`, `layout-shift`, `event`) (`browser/jank-*`).
8. **Statechart crawl (`crawlStatechart`, optional)** — when `--statechart <file>` is passed, exercises reachable transitions and records failures under `crawl/*`.

## Engine selection

`launchBrowser` speaks Chrome DevTools Protocol (CDP) with a temporary profile directory, an ephemeral port, and automatic cleanup on `close()`.

| `engine`     | Behavior                                                                                                        |
| ------------ | --------------------------------------------------------------------------------------------------------------- |
| `"auto"`     | Uses `blood-browser` when installed and no requested check needs Chromium. Routes unsupported checks to Chrome. |
| `"blood"`    | Requires `blood-browser`. Throws if missing or if `host` is not loopback unless `allowRemoteBlood: true`.       |
| `"chromium"` | Finds Chromium via `CHROME_PATH`, local browser cache directories, or system Chrome installations.              |

If Chromium is required but missing, `launchBrowser` does not pass silently. It returns `{ status: "skipped-needs-chromium", engine: "none", reason, hint: "Set CHROME_PATH or install Chromium / blood-browser", exitCodeHint: 2 }`.

## Automatic routing to Chromium

`BLOOD_BROWSER_GAP_REGISTRY` lists seven browser features that route from `blood-browser` to Chromium:

| Gap key                  | Issue           | CDP / API method                        |
| ------------------------ | --------------- | --------------------------------------- |
| `page-scale-factor`      | `#1085`         | `Emulation.setPageScaleFactor`          |
| `layout-shift`           | `#1086`         | `PerformanceObserver(layout-shift)`     |
| `vision-deficiency`      | `#1087`         | `Emulation.setEmulatedVisionDeficiency` |
| `dom-snapshot`           | `#1088`         | `DOMSnapshot.captureSnapshot`           |
| `scrolled-node-location` | `#1077`         | `DOM.getNodeForLocation`                |
| `cross-tab-broadcast`    | `#965`          | `BroadcastChannel`                      |
| `strict-layout`          | `strict-layout` | `--strict-layout`                       |

## Additional exports

- `toPseudoLocaleText` / `applyPseudoLocale` — expands text with `en-XA` and mirrors direction with `ar-XB` to expose clipping and overflow.
- `renderHtmlReport` / `writeHtmlReport` — writes a self-contained HTML replay report with optional screenshots.
- `findBloodBrowserBinary` / `findChromiumBinary` — locate installed browser binaries (also reported by `screenproof doctor`).

For live witness confirmation (`confirmWitnessInBrowser`, `refineFindingsWithBrowser`), see [Deep verification](./deep-verification.md). See also [Proof levels](./proof-levels.md) and [CLI reference](./cli-reference.md).

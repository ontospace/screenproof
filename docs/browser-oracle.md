# Browser oracle

`@ontoapp/screenproof/browser` provides a pure-CDP dual-engine browser launcher, geometry and accessibility audits, statechart crawling, pseudo-locale testing, and HTML replay reports.

## Dual-engine launcher (`blood-browser` and Chromium)

`launchBrowser` speaks pure Chrome DevTools Protocol (CDP) with an ephemeral profile directory, ephemeral port, capability probing, and guaranteed teardown.

Engine selection modes (`engine`):

- `"auto"` (default): selects `blood-browser` when available and no requested capability hits a registered gap. Falls back to Chromium when a gap requires Blink parity.
- `"blood"`: requires `blood-browser` (throws if missing or if `host` is non-loopback without `allowRemoteBlood: true`).
- `"chromium"`: selects Chromium from `CHROME_PATH`, `@e2e-dev/web` cache dirs, or system Chrome paths.

If Chromium is required but unavailable, `launchBrowser` never silently passes. It returns `{ status: "skipped-needs-chromium", engine: "none", gaps, hint, exitCodeHint: 2 }`.

## `blood-browser` gap registry

`BLOOD_BROWSER_GAP_REGISTRY` tracks seven capabilities that route automatically to Chromium:

| Gap key                  | Issue           | CDP / API method                        |
| ------------------------ | --------------- | --------------------------------------- |
| `page-scale-factor`      | `#1085`         | `Emulation.setPageScaleFactor`          |
| `layout-shift`           | `#1086`         | `PerformanceObserver(layout-shift)`     |
| `vision-deficiency`      | `#1087`         | `Emulation.setEmulatedVisionDeficiency` |
| `dom-snapshot`           | `#1088`         | `DOMSnapshot.captureSnapshot`           |
| `scrolled-node-location` | `#1077`         | `DOM.getNodeForLocation`                |
| `cross-tab-broadcast`    | `#965`          | `BroadcastChannel`                      |
| `strict-layout`          | `strict-layout` | `--strict-layout`                       |

## Launch and audit a live page

```ts
import { auditPageGeometry, launchBrowser, writeHtmlReport } from "@ontoapp/screenproof/browser"

const session = await launchBrowser({ engine: "auto", strictLayout: false })
if (session.status !== "ready") {
  throw new Error(`${session.reason} (${session.hint})`)
}

try {
  await session.page.goto("http://127.0.0.1:4173")
  const report = await auditPageGeometry(session.page)
  if (!report.ok) {
    await writeHtmlReport("screenproof-report.html", {
      title: "Geometry failure",
      findings: report.issues,
    })
    process.exitCode = 1
  }
} finally {
  await session.close()
}
```

## Available oracle checks

- `auditPageGeometry` / `evaluateGeometrySnapshot` — Occlusion, touch targets, WCAG AA contrast, overlap, and horizontal overflow.
- `auditReflow` — Responsive reflow checks across viewports.
- `auditFocusCliff` — Detects focus loss or unexpected jumps on dynamic updates.
- `auditFocusNotObscured` — Checks sticky/fixed overlays against focused controls.
- `auditClsPairedState` — Compares layout shift across paired UI states (routes to Chromium for `layout-shift`).
- `auditLiveRouteHeaders` — Audits live HTTP security response headers captured via CDP.
- `toPseudoLocaleText` / `applyPseudoLocale` — Expands text with `en-XA` and mirrors direction with `ar-XB` to expose clipping and overflow.
- `crawlStatechart` — Drives real UI interactions across reachable statechart transitions.
- `renderHtmlReport` / `writeHtmlReport` — Generates self-contained HTML replay reports with optional screenshots.

See [Proof levels](./proof-levels.md) and [CLI reference](./cli-reference.md).

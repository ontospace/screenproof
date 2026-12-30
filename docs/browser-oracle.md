# Browser oracle

Run live geometry, occlusion, contrast, focus, reflow, and header checks against a running URL using the CLI:

```sh
bunx screenproof crawl http://127.0.0.1:4173 --engine auto --html screenproof-report.html
```

Or use `@ontoapp/screenproof/browser` directly from Node or Bun:

```ts
import { auditPageGeometry, launchBrowser, writeHtmlReport } from "@ontoapp/screenproof/browser"

const session = await launchBrowser({ engine: "auto", strictLayout: false })
if (session.status !== "ready") {
  throw new Error(`${session.reason} (${session.hint})`)
}

try {
  await session.page.navigate("http://127.0.0.1:4173")
  const report = await auditPageGeometry(session.page)
  if (!report.ok) {
    writeHtmlReport("screenproof-report.html", {
      title: "Geometry failure",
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

## Engine selection

`launchBrowser` speaks Chrome DevTools Protocol (CDP) with a temporary profile directory, an ephemeral port, and automatic cleanup on `close()`.

| `engine`     | Behavior                                                                                                        |
| ------------ | --------------------------------------------------------------------------------------------------------------- |
| `"auto"`     | Uses `blood-browser` when installed and no requested check needs Chromium. Routes unsupported checks to Chrome. |
| `"blood"`    | Requires `blood-browser`. Throws if missing or if `host` isn't loopback unless `allowRemoteBlood: true`.        |
| `"chromium"` | Finds Chromium via `CHROME_PATH`, `@e2e-dev/web` cache dirs, or system Chrome paths.                            |

If Chromium is required but missing, `launchBrowser` doesn't pass silently. It returns `{ status: "skipped-needs-chromium", engine: "none", gaps, hint, exitCodeHint: 2 }`.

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

## Available checks

- `auditPageGeometry` / `evaluateGeometrySnapshot` — Occlusion, touch targets, WCAG AA contrast, overlap, and horizontal overflow.
- `auditReflow` — Responsive reflow checks across viewports.
- `auditFocusCliff` — Detects focus loss or unexpected jumps after dynamic updates.
- `auditFocusNotObscured` — Checks sticky and fixed overlays against focused controls.
- `auditClsPairedState` — Compares layout shift across paired UI states (routes to Chromium for `layout-shift`).
- `auditLiveRouteHeaders` — Audits live HTTP security response headers captured via CDP.
- `toPseudoLocaleText` / `applyPseudoLocale` — Expands text with `en-XA` and mirrors direction with `ar-XB` to expose clipping and overflow.
- `crawlStatechart` — Drives real UI interactions across reachable statechart transitions.
- `renderHtmlReport` / `writeHtmlReport` — Writes a self-contained HTML replay report with optional screenshots.

See [Proof levels](./proof-levels.md) and [CLI reference](./cli-reference.md).

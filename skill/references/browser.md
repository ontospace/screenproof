# Dual-Engine Browser Oracle Reference

Use `screenproof crawl <url>` or `@ontoapp/screenproof/browser`.
Never guess localhost ports and never download browser binaries silently.

## Engine selection

| Flag                | Behavior                                                                                               |
| ------------------- | ------------------------------------------------------------------------------------------------------ |
| `--engine auto`     | Prefers `blood-browser` when installed; routes listed capability gaps to Chromium.                     |
| `--engine blood`    | Forces `blood-browser` over loopback CDP (pass `--allow-remote-blood` only for explicit remote hosts). |
| `--engine chromium` | Forces Chromium (sets `CHROME_PATH` or `@e2e-dev/web` cache lookup).                                   |
| `--strict-layout`   | Forces Chromium Blink layout parity check.                                                             |

## `blood-browser` gap registry

Screenproof routes these gaps to Chromium instead of claiming false parity:

- `page-scale-factor` (`#1085`): `Emulation.setPageScaleFactor`
- `layout-shift` (`#1086`): `PerformanceObserver(layout-shift)`
- `vision-deficiency` (`#1087`): `Emulation.setEmulatedVisionDeficiency`
- `dom-snapshot` (`#1088`): `DOMSnapshot.captureSnapshot`
- `scrolled-node-location` (`#1077`): `DOM.getNodeForLocation` while scrolled
- `cross-tab-broadcast` (`#965`): `BroadcastChannel`
- `strict-layout`: explicit `--strict-layout` request

When Chromium is required and missing, Screenproof returns `skipped-needs-chromium` with hint `Set CHROME_PATH or run bun run e2e:install`. Under `--strict`, `--strict-layout`, or `--engine chromium`, the CLI exits `2`.

## Crawler rollback and HTML reports

- `crawlStatechart` auto-detects `Blood.checkpoint`/`Blood.restore` on `blood-browser`, falls back to reload on Chromium, and invokes `resetBackend` when mutating actions roll back.
- Pass `--html report.html` to emit a zero-dependency, self-contained HTML replay report containing geometry findings, crawl traces, and optional base64 screenshots.
- `auditPageGeometry` checks occlusion (with scroll-into-view), touch targets, WCAG AA contrast, overlap, and horizontal overflow.

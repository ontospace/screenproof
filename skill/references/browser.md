# Dual-Engine Browser Oracle Reference

Use `screenproof crawl <url>` or `@ontoapp/screenproof/browser`.
Never guess localhost ports and never download browser binaries silently.

## Engine selection

| Flag                | Behavior                                                                                               |
| ------------------- | ------------------------------------------------------------------------------------------------------ |
| `--engine auto`     | Prefers `blood-browser` when installed; routes unsupported features to Chromium.                       |
| `--engine blood`    | Forces `blood-browser` over loopback CDP (pass `--allow-remote-blood` only for explicit remote hosts). |
| `--engine chromium` | Forces Chromium via `CHROME_PATH`, local browser cache dirs, or system Chrome installations.           |
| `--strict-layout`   | Forces Chromium Blink layout parity check.                                                             |

## Probes run by `screenproof crawl`

1. `auditPageGeometry` — occlusion (with scroll-into-view), touch targets, WCAG AA contrast, overlap, and horizontal overflow.
2. `auditFocusNotObscured` — sticky/fixed chrome obscuring focused controls.
3. `auditFocusCliff` — dialog open/close focus restoration when dialog opener/closer attributes are present.
4. `auditReflow` — horizontal overflow across `320px`, `390px`, and `1280px`.
5. `auditClsPairedState` — layout shift across paired scroll/state transitions.
6. `auditLiveRouteHeaders` — HTTP security response headers on the target route.
7. `auditPageJank` — `requestAnimationFrame` deltas (`sampleMs: 400`) and buffered `PerformanceObserver` entries (`longtask`, `long-animation-frame`, `layout-shift`, `event`).
8. `crawlStatechart` (optional) — when `--statechart <file>` is supplied.

## `blood-browser` gap registry

Screenproof routes these gaps to Chromium instead of claiming false parity:

- `page-scale-factor` (`#1085`): `Emulation.setPageScaleFactor`
- `layout-shift` (`#1086`): `PerformanceObserver(layout-shift)`
- `vision-deficiency` (`#1087`): `Emulation.setEmulatedVisionDeficiency`
- `dom-snapshot` (`#1088`): `DOMSnapshot.captureSnapshot`
- `scrolled-node-location` (`#1077`): `DOM.getNodeForLocation` while scrolled
- `cross-tab-broadcast` (`#965`): `BroadcastChannel`
- `strict-layout`: explicit `--strict-layout` request

When Chromium is required and missing, Screenproof returns `skipped-needs-chromium` with hint `Set CHROME_PATH or install Chromium / blood-browser`. Under `--strict`, `--strict-layout`, or `--engine chromium`, the CLI exits `2`.

## CEGAR, crawler rollback, and HTML reports

- `confirmWitnessInBrowser` and `refineFindingsWithBrowser` (`@ontoapp/screenproof/verify`) replay static `css-occlusion`, `event-race`, `focus-cliff`, and `jank` witnesses over live CDP.
- `crawlStatechart` auto-detects `Blood.checkpoint`/`Blood.restore` on `blood-browser`, falls back to reload on Chromium, and invokes `resetBackend` when mutating actions roll back.
- Pass `--html report.html` to write a self-contained HTML replay report containing geometry findings, crawl traces, and optional base64 screenshots.

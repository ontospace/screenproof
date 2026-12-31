// lemmascript-exempt(test-harness): Dual-engine pure-CDP integration suite covering blood-browser and Chromium.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs"
import { createServer, type Server } from "node:http"
import { tmpdir } from "node:os"
import { join } from "node:path"
import {
  applyPseudoLocale,
  auditClsPairedState,
  auditFocusCliff,
  auditFocusNotObscured,
  auditLiveRouteHeaders,
  auditPageGeometry,
  crawlStatechart,
  findBloodBrowserBinary,
  findChromiumBinary,
  getRoutingGaps,
  launchBrowser,
  renderHtmlReport,
  writeHtmlReport,
  type BrowserSession,
} from "../src/browser"
import type { Statechart } from "../src/statechart"

let server: Server
let baseUrl = ""
let backendCounter = 0

const BUGGY_HTML = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>Planted Bug Fixture</title>
<style>
  body { margin: 0; font-family: sans-serif; background: #ffffff; color: #111111; }
  .wrap { position: relative; padding: 16px; width: 640px; }
  #low-oklch { color: oklch(0.82 0.04 250); background: #ffffff; font-size: 14px; border: 1px solid #ccc; width: 120px; height: 36px; }
  #good-srgb { color: color(srgb 0.05 0.05 0.05); background: color-mix(in srgb, white 92%, blue 8%); font-size: 14px; width: 120px; height: 36px; }
  #tiny-btn { box-sizing: border-box; padding: 0; border: 0; width: 14px; height: 14px; overflow: hidden; color: #000000; background: #ffffff; font-size: 10px; }
  #occluded-btn { position: relative; width: 120px; height: 36px; color: #000000; background: #ffffff; }
  #blocker { position: absolute; left: 0; top: 0; width: 120px; height: 36px; background: rgba(200, 0, 0, 0.25); z-index: 10; }
  .row { position: relative; margin: 12px 0; min-height: 40px; }
  #cls-target { width: 160px; height: 30px; background: #eef; }
</style>
</head>
<body>
  <div class="wrap">
    <button id="low-oklch" type="button">Low OKLCH</button>
    <button id="good-srgb" type="button">Good sRGB</button>
    <button id="tiny-btn" type="button">x</button>
    <div class="row">
      <button id="occluded-btn" type="button">Covered</button>
      <div id="blocker"></div>
    </div>
    <button id="open-modal" type="button" data-action="open-modal">Open Modal</button>
    <div id="modal" style="display:none">
      <button id="close-modal" type="button" data-action="close-modal">Close Modal</button>
    </div>
    <div id="cls-target">Stable box</div>
  </div>
  <script>
    const openBtn = document.getElementById("open-modal");
    const closeBtn = document.getElementById("close-modal");
    const modal = document.getElementById("modal");
    openBtn.addEventListener("click", () => {
      modal.style.display = "block";
      closeBtn.focus();
    });
    closeBtn.addEventListener("click", () => {
      modal.style.display = "none";
      // Intentional focus cliff: modal unmounts without restoring focus to openBtn.
    });
  </script>
</body>
</html>`

const STATEFUL_HTML = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<title>Stateful Fixture</title>
<style>
  body { margin: 0; font-family: sans-serif; background: #ffffff; color: #111111; }
  button { color: #111111; background: #f3f4f6; border: 1px solid #374151; min-width: 80px; min-height: 36px; margin: 8px; }
</style>
</head>
<body>
  <div id="count">0</div>
  <button id="inc" data-action="increment" type="button">Increment</button>
  <button id="read" data-action="inspect" type="button">Inspect</button>
  <script>
    let count = 0;
    document.getElementById("inc").addEventListener("click", () => {
      count += 1;
      document.getElementById("count").textContent = String(count);
      fetch("/api/increment", { method: "POST" }).catch(() => {});
    });
    document.getElementById("read").addEventListener("click", () => {
      document.getElementById("count").setAttribute("data-inspected", "yes");
    });
  </script>
</body>
</html>`

const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0)
    return true
  } catch {
    return false
  }
}

beforeAll(async () => {
  server = createServer((req, res) => {
    const url = req.url ?? "/"
    if (url === "/stateful") {
      res.writeHead(200, { "content-type": "text/html; charset=utf-8" })
      res.end(STATEFUL_HTML)
      return
    }
    if (url === "/api/increment" && req.method === "POST") {
      backendCounter += 1
      res.writeHead(200, { "content-type": "application/json" })
      res.end(JSON.stringify({ count: backendCounter }))
      return
    }
    if (url === "/secret") {
      // Intentionally omits CORP, COOP, XFO, nosniff for live header oracle test.
      res.writeHead(200, { "content-type": "application/json" })
      res.end(JSON.stringify({ token: "fixture-secret" }))
      return
    }
    if (url === "/safe") {
      res.writeHead(200, {
        "content-type": "application/json",
        "cross-origin-resource-policy": "same-origin",
        "cross-origin-opener-policy": "same-origin",
        "x-frame-options": "DENY",
        "x-content-type-options": "nosniff",
      })
      res.end(JSON.stringify({ ok: true }))
      return
    }
    res.writeHead(200, { "content-type": "text/html; charset=utf-8" })
    res.end(BUGGY_HTML)
  })
  await new Promise<void>((resolve) => {
    server.listen(0, "127.0.0.1", () => resolve())
  })
  const addr = server.address()
  if (addr === null || typeof addr === "string") throw new Error("Failed to bind local test server.")
  baseUrl = `http://127.0.0.1:${addr.port}`
})

afterAll(async () => {
  await new Promise<void>((resolve) => {
    server.close(() => resolve())
  })
})

const testChart: Statechart = {
  id: "stateful-fixture",
  initial: "idle",
  nodes: [
    { id: "idle", kind: "atomic" },
    { id: "done", kind: "atomic", isTerminal: true },
  ],
  transitions: [
    { id: "t1", from: "idle", to: "done", event: "INC", kind: "normal", actionKey: "increment" },
    { id: "t2", from: "idle", to: "done", event: "READ", kind: "normal", actionKey: "inspect" },
    { id: "t3", from: "idle", to: "done", event: "GHOST", kind: "normal", actionKey: "ghost" },
  ],
}

const expectReady = (result: Awaited<ReturnType<typeof launchBrowser>>): BrowserSession => {
  if (result.status !== "ready") {
    throw new Error(`Expected browser ready, got ${result.status}: ${result.reason}`)
  }
  return result
}

describe("dual-engine pure-CDP browser oracle", () => {
  test("missing Chromium returns skipped-needs-chromium contract and never silently passes", async () => {
    const emptyDir = mkdtempSync(join(tmpdir(), "sp-empty-chrome-"))
    try {
      const res = await launchBrowser({
        engine: "chromium",
        chromiumSearchDirs: [emptyDir],
        skipSystemChrome: true,
      })
      expect(res.status).toBe("skipped-needs-chromium")
      if (res.status === "skipped-needs-chromium") {
        expect(res.engine).toBe("none")
        expect(res.exitCodeHint).toBe(2)
        expect(res.hint).toBe("Set CHROME_PATH or install Chromium / blood-browser")
      }

      const gapRes = await launchBrowser({
        engine: "auto",
        strictLayout: true,
        requiredGaps: ["page-scale-factor", "dom-snapshot"],
        chromiumSearchDirs: [emptyDir],
        skipSystemChrome: true,
      })
      expect(gapRes.status).toBe("skipped-needs-chromium")
      if (gapRes.status === "skipped-needs-chromium") {
        expect(gapRes.gaps).toContain("strict-layout")
        expect(gapRes.gaps).toContain("page-scale-factor")
        expect(gapRes.gaps).toContain("dom-snapshot")
      }
      expect(getRoutingGaps({ strictLayout: true, requiredGaps: ["vision-deficiency"] })).toEqual(["vision-deficiency", "strict-layout"])
    } finally {
      rmSync(emptyDir, { recursive: true, force: true })
    }
  })

  test("refuses non-loopback blood-browser host unless allowRemoteBlood is true", async () => {
    await expect(launchBrowser({ engine: "blood", host: "0.0.0.0" })).rejects.toThrow("allowRemoteBlood")
  })

  const hasBlood = findBloodBrowserBinary() !== undefined
  const hasChromium = findChromiumBinary() !== undefined

  test("finds installed blood-browser and Chromium binaries", () => {
    if (process.env.CI !== "true") {
      expect(findBloodBrowserBinary()).toBeDefined()
      expect(findChromiumBinary()).toBeDefined()
    }
  })

  test.skipIf(!hasBlood)(
    "blood-browser: ephemeral port, oklch contrast, occlusion, focus cliff, checkpoint/restore + resetBackend, and clean teardown",
    async () => {
      const session = expectReady(await launchBrowser({ engine: "blood" }))
      const pid = session.pid
      const userDataDir = session.userDataDir
      try {
        expect(session.engine).toBe("blood-browser")
        expect(session.host).toBe("127.0.0.1")
        expect(session.port).toBeGreaterThan(0)
        expect(session.capabilities.computedStyleForNode).toBe(true)
        expect(session.capabilities.bloodCheckpoint).toBe(true)
        expect(session.capabilities.domSnapshot).toBe(false)
        expect(session.capabilities.pageScaleFactor).toBe(false)
        expect(session.capabilities.visionDeficiency).toBe(false)

        await session.page.setViewport(390, 844, 1)
        await session.page.navigate(`${baseUrl}/`)

        const geo = await auditPageGeometry(session.page)
        expect(geo.ok).toBe(false)
        expect(geo.issues.some((i) => i.code === "low-contrast" && i.selector === "low-oklch")).toBe(true)
        expect(geo.issues.some((i) => i.code === "low-contrast" && i.selector === "good-srgb")).toBe(false)
        expect(geo.issues.some((i) => i.code === "occluded-control" && i.selector === "occluded-btn")).toBe(true)
        expect(geo.issues.some((i) => i.code === "small-touch-target" && i.selector === "tiny-btn")).toBe(true)
        expect(geo.issues.some((i) => i.code === "horizontal-overflow")).toBe(true)

        const focusObscured = await auditFocusNotObscured(session.page)
        expect(focusObscured.checkedCount).toBeGreaterThan(0)

        const cliff = await auditFocusCliff(session.page, {
          openSelector: "#open-modal",
          closeSelector: "#close-modal",
          expectedReturnSelector: '[data-action="open-modal"]',
        })
        expect(cliff.cliffDetected).toBe(true)
        expect(cliff.ok).toBe(false)

        const cls = await auditClsPairedState(
          session.page,
          async () => {
            await session.page.evaluate<void>(`document.getElementById("cls-target").style.height = "110px"`)
          },
          ["#cls-target"]
        )
        expect(cls.ok).toBe(false)
        expect(cls.shiftedIds).toContain("#cls-target")

        const pseudo = await applyPseudoLocale(session.page, "en-XA")
        expect(pseudo.testOnly).toBe(true)
        expect(pseudo.updatedNodes).toBeGreaterThan(0)
      } finally {
        await session.close()
      }
      expect(existsSync(userDataDir)).toBe(false)
      if (pid !== undefined) {
        expect(isPidAlive(pid)).toBe(false)
      }
    },
    30_000
  )

  test.skipIf(!hasBlood)(
    "blood-browser: Blood.checkpoint/restore + resetBackend() restores DOM and resets backend state",
    async () => {
      const session = expectReady(await launchBrowser({ engine: "blood" }))
      const pid = session.pid
      const userDataDir = session.userDataDir
      try {
        expect(session.capabilities.bloodCheckpoint).toBe(true)
        backendCounter = 0
        let backendResets = 0
        await session.page.navigate(`${baseUrl}/stateful`)
        const crawl = await crawlStatechart(session.page, testChart, {
          useCheckpoint: session.capabilities.bloodCheckpoint,
          rollbackBetweenActions: true,
          mutatingActions: ["increment"],
          auditGeometry: false,
          resetBackend: async () => {
            backendResets += 1
            backendCounter = 0
          },
        })
        expect(crawl.rollbackMode).toBe("blood-checkpoint")
        expect(crawl.checkpointCount).toBe(1)
        expect(crawl.restoreCount).toBe(2)
        expect(crawl.backendResetCount).toBe(1)
        expect(backendResets).toBe(1)
        expect(crawl.visitedActions).toEqual(["increment", "inspect"])
        expect(crawl.missingDomActions).toEqual(["ghost"])
        const restoredCount = await session.page.evaluate<string>(`document.getElementById("count").textContent`)
        expect(restoredCount).toBe("0")
      } finally {
        await session.close()
      }
      expect(existsSync(userDataDir)).toBe(false)
      if (pid !== undefined) {
        expect(isPidAlive(pid)).toBe(false)
      }
    },
    30_000
  )

  test.skipIf(!hasChromium)(
    "chromium: gap routing, oklch contrast, reload fallback, headers, HTML report, and clean teardown",
    async () => {
      const session = expectReady(
        await launchBrowser({
          engine: "auto",
          strictLayout: true,
          requiredGaps: ["page-scale-factor", "vision-deficiency", "dom-snapshot"],
        })
      )
      const pid = session.pid
      const userDataDir = session.userDataDir
      const reportDir = mkdtempSync(join(tmpdir(), "sp-html-report-"))
      try {
        expect(session.engine).toBe("chromium")
        expect(session.host).toBe("127.0.0.1")
        expect(session.port).toBeGreaterThan(0)
        expect(session.capabilities.domSnapshot).toBe(true)
        expect(session.capabilities.pageScaleFactor).toBe(true)
        expect(session.capabilities.visionDeficiency).toBe(true)
        expect(session.capabilities.computedStyleForNode).toBe(true)
        expect(session.capabilities.layoutShift).toBe(true)
        expect(session.capabilities.bloodCheckpoint).toBe(false)

        await session.page.setViewport(390, 844, 1)
        await session.page.navigate(`${baseUrl}/`)
        const geo = await auditPageGeometry(session.page)
        expect(geo.ok).toBe(false)
        expect(geo.issues.some((i) => i.code === "low-contrast" && i.selector === "low-oklch")).toBe(true)
        expect(geo.issues.some((i) => i.code === "low-contrast" && i.selector === "good-srgb")).toBe(false)
        expect(geo.issues.some((i) => i.code === "occluded-control" && i.selector === "occluded-btn")).toBe(true)
        expect(geo.issues.some((i) => i.code === "small-touch-target" && i.selector === "tiny-btn")).toBe(true)
        expect(geo.issues.some((i) => i.code === "horizontal-overflow")).toBe(true)

        const screenshot = await session.page.screenshotPngBase64()
        expect(screenshot.length).toBeGreaterThan(100)

        await session.page.navigate(`${baseUrl}/stateful`)
        let resets = 0
        const crawl = await crawlStatechart(session.page, testChart, {
          rollbackBetweenActions: true,
          mutatingActions: ["increment"],
          auditGeometry: false,
          resetBackend: async () => {
            resets += 1
          },
        })
        expect(crawl.rollbackMode).toBe("reload")
        expect(crawl.restoreCount).toBe(2)
        expect(crawl.backendResetCount).toBe(1)
        expect(resets).toBe(1)
        expect(crawl.missingDomActions).toEqual(["ghost"])

        const headerAudit = await auditLiveRouteHeaders(baseUrl, [
          { route: "/secret", sensitive: true, contentType: "json" },
          { route: "/safe", sensitive: true, contentType: "json" },
        ])
        expect(headerAudit.report.ok).toBe(false)
        expect(headerAudit.report.exposedOracles["/secret"]?.length).toBeGreaterThan(0)
        expect(headerAudit.report.exposedOracles["/safe"]?.length).toBe(0)

        const customSvg = `<svg viewBox="0 0 10 10" data-slot="custom"><circle cx="5" cy="5" r="4"/></svg>`
        const reportPath = join(reportDir, "replay.html")
        const written = writeHtmlReport(reportPath, {
          title: "Dual-Engine <Audit>",
          targetUrl: `${baseUrl}/`,
          engine: session.engine,
          geometry: geo,
          crawl,
          capabilityGaps: ["page-scale-factor", "dom-snapshot"],
          screenshots: [{ label: "Initial failure", pngBase64: screenshot }],
          svgMark: customSvg,
        })
        const html = readFileSync(written, "utf8")
        expect(html).toContain("Dual-Engine &lt;Audit&gt;")
        expect(html).toContain(`data-slot="custom"`)
        expect(html).toContain("data:image/png;base64,")
        expect(html).toContain("unreachable-dom-action")
        expect(renderHtmlReport({ title: "Clean" })).toContain("PASS")
      } finally {
        await session.close()
        rmSync(reportDir, { recursive: true, force: true })
      }
      expect(existsSync(userDataDir)).toBe(false)
      if (pid !== undefined) {
        expect(isPidAlive(pid)).toBe(false)
      }
    },
    30_000
  )
})

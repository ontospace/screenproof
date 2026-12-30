// lemmascript-exempt(test-harness): Real blood-browser vs chromium-headless-shell parity test and skipped-needs-chromium contract test.
import { afterAll, beforeAll, describe, expect, test } from "bun:test"
import { existsSync } from "node:fs"
import { createServer, type Server } from "node:http"
import { homedir } from "node:os"
import { join } from "node:path"
import { auditPageGeometry, findBloodBrowserBinary, findChromiumBinary, launchBrowser, type BrowserSession } from "../../src/browser/index"

const BLOOD_BINARY = join(homedir(), ".local", "bin", "blood-browser")
const CHROMIUM_SHELL_BINARY = join(
  homedir(),
  "Library",
  "Caches",
  "e2e",
  "browsers",
  "chromium-headless-shell-161.0.8219.4",
  "chrome-headless-shell-mac-arm64",
  "chrome-headless-shell"
)

const PARITY_HTML = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>Dual Engine Parity Fixture</title>
<style>
  body { margin: 0; padding: 24px; font-family: sans-serif; background: #ffffff; color: #111111; }
  .toolbar { display: flex; gap: 16px; align-items: center; }
  #primary-btn { min-width: 120px; min-height: 44px; padding: 8px 16px; color: #ffffff; background: #1d4ed8; border: 1px solid #1e40af; font-size: 16px; }
  #low-contrast-btn { min-width: 120px; min-height: 44px; padding: 8px 16px; color: #d1d5db; background: #ffffff; border: 1px solid #e5e7eb; font-size: 14px; }
  #tiny-btn { box-sizing: border-box; width: 14px; height: 14px; padding: 0; border: 0; overflow: hidden; color: #111111; background: #f3f4f6; font-size: 10px; }
</style>
</head>
<body>
  <main>
    <h1>Parity Check</h1>
    <div class="toolbar">
      <button id="primary-btn" type="button">Save Changes</button>
      <button id="low-contrast-btn" type="button">Subtle Action</button>
      <button id="tiny-btn" type="button">x</button>
    </div>
  </main>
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

let server: Server | undefined
let baseUrl = ""

beforeAll(async () => {
  server = createServer((_req, res) => {
    res.writeHead(200, { "content-type": "text/html; charset=utf-8" })
    res.end(PARITY_HTML)
  })
  await new Promise<void>((resolve, reject) => {
    server?.once("error", reject)
    server?.listen(0, "127.0.0.1", () => resolve())
  })
  const addr = server.address()
  if (addr === null || typeof addr === "string") {
    throw new Error("Expected ephemeral TCP address on 127.0.0.1")
  }
  baseUrl = `http://127.0.0.1:${addr.port}`
})

afterAll(async () => {
  const s = server
  server = undefined
  if (s === undefined) return
  await new Promise<void>((resolve) => {
    s.close(() => resolve())
  })
})

describe("stress: dual-engine browser parity and chromium routing contract", () => {
  test("blood-browser and chromium-headless-shell agree on core geometry oracle findings", async () => {
    const bloodPath = existsSync(BLOOD_BINARY) ? BLOOD_BINARY : findBloodBrowserBinary()
    const chromiumPath = existsSync(CHROMIUM_SHELL_BINARY) ? CHROMIUM_SHELL_BINARY : findChromiumBinary({ skipSystemChrome: true })

    if (bloodPath === undefined) {
      console.warn(`[skip] blood-browser binary not found (checked ${BLOOD_BINARY} and PATH); skipping parity test.`)
      return
    }
    if (chromiumPath === undefined) {
      console.warn(`[skip] chromium-headless-shell binary not found (checked ${CHROMIUM_SHELL_BINARY} and caches); skipping parity test.`)
      return
    }

    let bloodSession: BrowserSession | undefined
    let chromiumSession: BrowserSession | undefined
    let bloodPid: number | undefined
    let chromiumPid: number | undefined

    try {
      const bloodRes = await launchBrowser({ engine: "blood", bloodBinary: bloodPath })
      expect(bloodRes.status).toBe("ready")
      if (bloodRes.status !== "ready") return
      bloodSession = bloodRes
      bloodPid = bloodRes.pid

      const chromiumRes = await launchBrowser({ engine: "chromium", chromiumPath, chromiumSearchDirs: [], skipSystemChrome: true })
      expect(chromiumRes.status).toBe("ready")
      if (chromiumRes.status !== "ready") return
      chromiumSession = chromiumRes
      chromiumPid = chromiumRes.pid

      await bloodSession.page.navigate(`${baseUrl}/parity`)
      await chromiumSession.page.navigate(`${baseUrl}/parity`)

      const bloodReport = await auditPageGeometry(bloodSession.page)
      const chromiumReport = await auditPageGeometry(chromiumSession.page)

      expect(bloodSession.engine).toBe("blood-browser")
      expect(chromiumSession.engine).toBe("chromium")
      expect(chromiumSession.capabilities.domSnapshot).toBe(true)
      expect(chromiumSession.capabilities.pageScaleFactor).toBe(true)
      expect(chromiumSession.capabilities.visionDeficiency).toBe(true)

      expect(bloodReport.controlCount).toBe(3)
      expect(chromiumReport.controlCount).toBe(3)

      const bloodIssues = new Set(bloodReport.issues.map((i) => `${i.code}:${i.selector}`))
      const chromiumIssues = new Set(chromiumReport.issues.map((i) => `${i.code}:${i.selector}`))
      expect(bloodIssues.size).toBeGreaterThan(0)
      expect([...bloodIssues].sort()).toEqual([...chromiumIssues].sort())
    } finally {
      await Promise.all([bloodSession?.close(), chromiumSession?.close()])
      if (bloodPid !== undefined) expect(isPidAlive(bloodPid)).toBe(false)
      if (chromiumPid !== undefined) expect(isPidAlive(chromiumPid)).toBe(false)
    }
  }, 30_000)

  test("returns skipped-needs-chromium with exitCodeHint 2 when Chromium is forced unavailable", async () => {
    const missingOpts = {
      chromiumPath: "/nonexistent/screenproof-missing-chrome",
      chromiumSearchDirs: [] as const,
      skipSystemChrome: true,
    }

    const explicit = await launchBrowser({ engine: "chromium", ...missingOpts })
    expect(explicit.status).toBe("skipped-needs-chromium")
    if (explicit.status === "skipped-needs-chromium") {
      expect(explicit.engine).toBe("none")
      expect(explicit.exitCodeHint).toBe(2)
      expect(explicit.hint).toContain("CHROME_PATH")
    }

    const strictLayout = await launchBrowser({ engine: "auto", strictLayout: true, ...missingOpts })
    expect(strictLayout.status).toBe("skipped-needs-chromium")
    if (strictLayout.status === "skipped-needs-chromium") {
      expect(strictLayout.engine).toBe("none")
      expect(strictLayout.exitCodeHint).toBe(2)
      expect(strictLayout.gaps).toContain("strict-layout")
    }
  })
})

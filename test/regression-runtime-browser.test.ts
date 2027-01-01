// Runtime regression tests: CDP client, HTML report, React adapter, crawler, and launcher.
import { describe, expect, test } from "bun:test"
import { chmodSync, existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { CdpClient, createCdpPage, type CdpPage } from "../src/browser/cdp-client"
import { buildActionSelector, crawlStatechart } from "../src/browser/crawler"
import { type BrowserPageLike } from "../src/browser/geometry-oracle"
import { renderHtmlReport } from "../src/browser/html-report"
import { launchBrowser, probeCapabilities } from "../src/browser/launcher"
import { bindUiMachine, type UiMachineModule } from "../src/machine"
import { useScreenproofMachine, type ReactHooksLike } from "../src/react/index"
import type { Statechart } from "../src/statechart/types"

describe("P1-6 cdp-client waiter cancellation, ring buffer, and listener cleanup", () => {
  test("rejects active waitForEvent waiters on close, cancels navigate loadPromise cleanly, and caps capturedResponses at 500", async () => {
    let serverSocket: { send: (data: string) => void } | undefined
    const server = Bun.serve({
      port: 0,
      fetch(req, srv) {
        if (srv.upgrade(req)) return undefined
        return new Response("upgrade required", { status: 426 })
      },
      websocket: {
        open(ws) {
          serverSocket = ws
        },
        message(ws, raw) {
          const msg = JSON.parse(String(raw)) as { id?: number; method?: string }
          if (msg.method === "Page.navigate") {
            ws.send(JSON.stringify({ id: msg.id, result: { errorText: "net::ERR_ABORTED" } }))
          } else if (msg.method === "Page.reload") {
            ws.send(JSON.stringify({ id: msg.id, error: { code: -32000, message: "reload-failed" } }))
          }
        },
      },
    })

    try {
      const client = await CdpClient.connect(`ws://127.0.0.1:${server.port}/`, { timeoutMs: 2_000 })
      const page = createCdpPage(client, "sess-1")

      // Early error in navigate and reload must reject cleanly without leaving hanging/unhandled loadPromise.
      await expect(page.navigate("https://example.invalid/", 1_000)).rejects.toThrow("net::ERR_ABORTED")
      await expect(page.reload(1_000)).rejects.toThrow("reload-failed")

      // Ring buffer caps capturedResponses at 500, preserving newest entries in order.
      for (let i = 1; i <= 550; i += 1) {
        serverSocket?.send(
          JSON.stringify({
            method: "Network.responseReceived",
            sessionId: "sess-1",
            params: { response: { url: `https://example.test/${i}`, status: 200, headers: { "X-Idx": String(i) } } },
          })
        )
      }
      await new Promise((r) => setTimeout(r, 30))
      const captured = page.getCapturedResponses()
      expect(captured.length).toBe(500)
      expect(captured[0]?.url).toBe("https://example.test/51")
      expect(captured[499]?.url).toBe("https://example.test/550")

      // Active waitForEvent rejects promptly when client.close() is called.
      let closeHookCalled = 0
      client.onClose(() => {
        closeHookCalled += 1
      })
      const waiterErr = client.waitForEvent("Never.Fires", undefined, 10_000).then(
        () => undefined,
        (err: unknown) => err
      )
      await client.close()
      expect(String(await waiterErr)).toContain("closed")
      expect(closeHookCalled).toBe(1)
    } finally {
      await server.stop(true)
    }
  })
})

describe("P1-7 html-report svgMark sanitization", () => {
  test("preserves built-in prism mark and safe custom SVG while rejecting XSS payloads", () => {
    const defaultHtml = renderHtmlReport({ title: "Default" })
    expect(defaultHtml).toContain("#2DD4BF")

    const enumHtml = renderHtmlReport({ title: "Enum", svgMark: "prism" })
    expect(enumHtml).toContain("#2DD4BF")

    const safeCustom = renderHtmlReport({
      title: "Safe",
      svgMark: `<svg viewBox="0 0 10 10" data-slot="ok"><circle cx="5" cy="5" r="4"/></svg>`,
    })
    expect(safeCustom).toContain(`data-slot="ok"`)

    const xssPayloads = [
      `<svg><script>alert(1)</script></svg>`,
      `<svg onload="alert(1)"><circle cx="5" cy="5" r="4"/></svg>`,
      `<svg><foreignObject><body onload="alert(1)"></body></foreignObject></svg>`,
      `<svg><a href="javascript:alert(1)"><rect width="10" height="10"/></a></svg>`,
      `<svg><rect fill="url(javascript:alert(1))" width="10" height="10"/></svg>`,
      `<svg data-x="&#x6a;avascript:alert(1)"></svg>`,
      `<img src="x" onerror="alert(1)" />`,
    ]
    for (const payload of xssPayloads) {
      const html = renderHtmlReport({ title: "XSS", svgMark: payload })
      expect(html).not.toContain("<script>")
      expect(html).not.toContain("alert(1)")
      expect(html).not.toContain("foreignObject")
      expect(html).not.toContain("onerror=")
      expect(html).not.toContain("onload=")
      expect(html).toContain("#2DD4BF")
    }
  })
})

describe("P1-10 react adapter hook order and fresh selector/isEqual refs", () => {
  const makeHookRunner = () => {
    const refs: { current: unknown }[] = []
    let idx = 0
    const begin = () => {
      idx = 0
    }
    const hooks: ReactHooksLike = {
      useRef: <T>(init: T) => {
        if (idx >= refs.length) refs.push({ current: init })
        const slot = refs[idx] as { current: T }
        idx += 1
        return slot
      },
      useSyncExternalStore: (_sub, getSnapshot) => getSnapshot(),
    }
    return { hooks, begin, count: () => idx }
  }

  test("calls useRef unconditionally even when input alternates between module and bound machine", () => {
    const mod: UiMachineModule<{ count: number }, { type: "inc" }> = {
      init: () => ({ count: 1 }),
      update: (s) => ({ state: { count: s.count + 1 } }),
    }
    const bound = bindUiMachine(mod)
    const runner = makeHookRunner()

    runner.begin()
    useScreenproofMachine(mod, { hooks: runner.hooks })
    const countWithModule = runner.count()

    runner.begin()
    useScreenproofMachine(bound, { hooks: runner.hooks })
    const countWithBound = runner.count()

    expect(countWithBound).toBe(countWithModule)
  })

  test("reads latest selector and isEqual from ref so prop-closing selectors never freeze stale data", () => {
    const mod: UiMachineModule<{ count: number }, { type: "inc" }> = {
      init: () => ({ count: 5 }),
      update: (s) => ({ state: { count: s.count + 1 } }),
    }
    const bound = bindUiMachine(mod)
    const runner = makeHookRunner()

    runner.begin()
    const r1 = useScreenproofMachine(bound, {
      hooks: runner.hooks,
      selector: (s) => s.count * 2,
    })
    expect(r1.state).toBe(10)

    // Re-render with updated selector closing over new multiplier while machine state is unchanged.
    runner.begin()
    const r2 = useScreenproofMachine(bound, {
      hooks: runner.hooks,
      selector: (s) => s.count * 10,
    })
    expect(r2.state).toBe(50)

    // Re-render with custom isEqual returning true keeps cached value until it returns false.
    runner.begin()
    const r3 = useScreenproofMachine(bound, {
      hooks: runner.hooks,
      selector: (s) => s.count * 100,
      isEqual: () => true,
    })
    expect(r3.state).toBe(50)

    runner.begin()
    const r4 = useScreenproofMachine(bound, {
      hooks: runner.hooks,
      selector: (s) => s.count * 100,
      isEqual: (a, b) => a === b,
    })
    expect(r4.state).toBe(500)
  })
})

describe("P2-9 crawler CSS attribute escaping", () => {
  test("escapes quotes, backslashes, and control characters in action selectors", async () => {
    const trickyKey = 'a"b\\c\nd\x00e'
    const clicked: string[] = []
    let seenSelector = ""
    const page: BrowserPageLike = {
      evaluate: async <T>(fn: string | ((...args: never[]) => T | Promise<T>)) => {
        const script = typeof fn === "string" ? fn : fn.toString()
        const runner = new Function("document", "getComputedStyle", `return ${script}`)
        const fakeDoc = {
          querySelector: (sel: string) => {
            seenSelector = sel
            return { disabled: false }
          },
        }
        return runner(fakeDoc, () => ({ display: "block", visibility: "visible" })) as T
      },
      click: async (selector) => {
        clicked.push(selector)
      },
    }
    const chart: Statechart = {
      id: "escape-test",
      initial: "idle",
      nodes: [{ id: "idle", kind: "atomic", isTerminal: true }],
      transitions: [{ id: "t1", from: "idle", to: "idle", event: "GO", kind: "normal", actionKey: trickyKey }],
    }

    const report = await crawlStatechart(page, chart, { auditGeometry: false })
    expect(report.visitedActions).toEqual([trickyKey])
    const expected = buildActionSelector(trickyKey)
    expect(seenSelector).toBe(expected)
    expect(clicked).toEqual([expected])
  })
})

describe("P2-10 launcher listener cleanup, signal handling, and parallel probeCapabilities", () => {
  test("probeCapabilities runs independent CDP probes concurrently", async () => {
    let inFlight = 0
    let readOnlyMaxInFlight = 0
    let mutatingMaxInFlight = 0
    const mutatingMethods = new Set(["Emulation.setPageScaleFactor", "Emulation.setEmulatedVisionDeficiency", "Blood.checkpoint", "Blood.restore"])
    const delay = async (ms: number, kind: "read" | "mutate") => {
      inFlight += 1
      if (kind === "read") readOnlyMaxInFlight = Math.max(readOnlyMaxInFlight, inFlight)
      else mutatingMaxInFlight = Math.max(mutatingMaxInFlight, inFlight)
      await new Promise((r) => setTimeout(r, ms))
      inFlight -= 1
    }
    const fakePage = {
      send: async (method: string) => {
        await delay(25, mutatingMethods.has(method) ? "mutate" : "read")
        if (method === "DOM.getDocument") return { root: { nodeId: 1 } }
        if (method === "DOM.querySelector") return { nodeId: 2 }
        return {}
      },
      evaluate: async <T>() => {
        await delay(25, "read")
        return true as T
      },
    } as unknown as CdpPage

    const caps = await probeCapabilities(fakePage, "blood-browser")
    expect(caps.domSnapshot).toBe(true)
    expect(caps.bloodCheckpoint).toBe(true)
    expect(caps.layoutShift).toBe(true)
    expect(readOnlyMaxInFlight).toBeGreaterThanOrEqual(2)
    expect(mutatingMaxInFlight).toBe(1)
  })

  test("launchBrowser cleans up signal listeners and ephemeral profile directory on early exit", async () => {
    const dir = mkdtempSync(join(tmpdir(), "sp-fake-chrome-"))
    const fakeBin = join(dir, "fake-chrome.sh")
    writeFileSync(fakeBin, "#!/bin/sh\necho 'boom'\nexit 1\n", "utf8")
    chmodSync(fakeBin, 0o755)
    const sigintBefore = process.listenerCount("SIGINT")
    const sigtermBefore = process.listenerCount("SIGTERM")
    try {
      await expect(launchBrowser({ engine: "chromium", chromiumPath: fakeBin, startupTimeoutMs: 2_000 })).rejects.toThrow("exited early")
      expect(process.listenerCount("SIGINT")).toBe(sigintBefore)
      expect(process.listenerCount("SIGTERM")).toBe(sigtermBefore)
      expect(existsSync(fakeBin)).toBe(true)
    } finally {
      rmSync(dir, { recursive: true, force: true })
    }
  })
})

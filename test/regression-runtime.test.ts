// lemmascript-exempt(test-harness): Targeted regression tests for Phase 1 runtime/browser/React bugs and Phase 3 perf/memory fixes.
import { describe, expect, test } from "bun:test"
import { chmodSync, existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { CdpClient, createCdpPage, type CdpPage } from "../src/browser/cdp-client"
import { crawlStatechart } from "../src/browser/crawler"
import { auditPageGeometry, type BrowserPageLike, type PageGeometrySnapshot } from "../src/browser/geometry-oracle"
import { renderHtmlReport } from "../src/browser/html-report"
import { launchBrowser, probeCapabilities } from "../src/browser/launcher"
import { bindUiMachine, type UiMachineModule } from "../src/machine"
import { useScreenproofMachine, type ReactHooksLike } from "../src/react/index"
import type { Statechart } from "../src/statechart/types"
import { DroppedReplyError, InjectedStatusError, StorageQuotaError, createFaultTransport } from "../src/testing/fault-transport"
import { exploreRaces, type RaceOperation } from "../src/testing/race-explorer"

describe("P0-15 race-explorer opsDependent and precomputed matrices", () => {
  test("treats pair as dependent when only one operation declares reads/writes", () => {
    type S = { x: number; broken: boolean }
    const report = exploreRaces<S>({
      init: () => ({ x: 0, broken: false }),
      operations: [
        {
          id: "annotated",
          channel: "http",
          writes: ["x"],
          apply: (s) => ({ ...s, x: 1 }),
        },
        {
          id: "unannotated",
          channel: "timer",
          apply: (s) => ({ ...s, broken: s.x === 1 }),
        },
      ],
      invariant: (s) => !s.broken,
      maxDepth: 4,
      maxInterleavings: 20,
      maxConcurrency: 4,
      seed: 1,
    })

    expect(report.status).toBe("violated")
    expect(report.trace?.map((t) => t.id)).toEqual(["annotated", "unannotated"])
  })

  test("precomputes conflict matrix once before DFS instead of calling conflictsWith per step", () => {
    let conflictCalls = 0
    const ops: RaceOperation<{ n: number }>[] = [
      {
        id: "a",
        channel: "http",
        writes: ["a"],
        conflictsWith: (other) => {
          conflictCalls += 1
          return other.id === "b"
        },
        apply: (s) => ({ n: s.n + 1 }),
      },
      { id: "b", channel: "ws", writes: ["b"], apply: (s) => ({ n: s.n + 2 }) },
      { id: "c", channel: "timer", writes: ["c"], apply: (s) => ({ n: s.n + 4 }) },
      { id: "d", channel: "tab", writes: ["d"], apply: (s) => ({ n: s.n + 8 }) },
    ]
    const report = exploreRaces({
      init: () => ({ n: 0 }),
      operations: ops,
      invariant: () => true,
      maxDepth: 6,
      maxInterleavings: 50,
      maxConcurrency: 4,
      seed: 3,
    })
    expect(report.status).toBe("ok")
    // Matrix evaluates conflictsWith only for unique unordered pairs (at most 3 calls for op "a" with 3 peers).
    expect(conflictCalls).toBeLessThanOrEqual(3)
  })
})

describe("P1-5 fault-transport reorderResponses and duplicate fault kinds", () => {
  test("reorderResponses awaits slow firstCall inner.send and resolves with real value (never undefined)", async () => {
    let resolveFirst!: (v: string) => void
    let call = 0
    const transport = createFaultTransport<string, string>(
      {
        send: (req) => {
          call += 1
          if (call === 1) {
            return new Promise<string>((resolve) => {
              resolveFirst = resolve
            })
          }
          return Promise.resolve(`fast:${req}`)
        },
      },
      [{ kind: "reorderResponses", firstCall: 1, secondCall: 2 }]
    )

    const order: string[] = []
    const p1 = transport.send("one").then((v) => {
      order.push(`first:${v}`)
      return v
    })
    const p2 = transport.send("two").then((v) => {
      order.push(`second:${v}`)
      return v
    })

    expect(await p2).toBe("fast:two")
    // First call must still be pending until inner.send(1) resolves.
    let firstDone = false
    void p1.then(() => {
      firstDone = true
    })
    await Promise.resolve()
    expect(firstDone).toBe(false)

    resolveFirst("slow:one")
    expect(await p1).toBe("slow:one")
    expect(order).toEqual(["second:fast:two", "first:slow:one"])
  })

  test("reorderResponses propagates rejection from firstCall after secondCall completes", async () => {
    let call = 0
    const boom = new Error("first-failed")
    const transport = createFaultTransport<string, string>(
      {
        send: (req) => {
          call += 1
          if (call === 1) return Promise.reject(boom)
          return Promise.resolve(`ok:${req}`)
        },
      },
      [{ kind: "reorderResponses", firstCall: 1, secondCall: 2 }]
    )

    const p1 = transport.send("one")
    const p2 = transport.send("two")
    expect(await p2).toBe("ok:two")
    await expect(p1).rejects.toBe(boom)
  })

  test("matches duplicate fault kinds by (kind, callIndex/writeIndex)", async () => {
    const transport = createFaultTransport<string, string>(
      {
        send: async (req) => `ok:${req}`,
        writeStorage: () => undefined,
      },
      [
        { kind: "failWithStatus", onCall: 1, status: 500 },
        { kind: "failWithStatus", onCall: 3, status: 502 },
        { kind: "dropReplyAfterCommit", onCall: 4 },
        { kind: "dropReplyAfterCommit", onCall: 6 },
        { kind: "storageQuotaError", onWrite: 1 },
        { kind: "storageQuotaError", onWrite: 3 },
      ]
    )

    await expect(transport.send("1")).rejects.toBeInstanceOf(InjectedStatusError)
    expect(await transport.send("2")).toBe("ok:2")
    await expect(transport.send("3")).rejects.toBeInstanceOf(InjectedStatusError)
    await expect(transport.send("4")).rejects.toBeInstanceOf(DroppedReplyError)
    expect(await transport.send("5")).toBe("ok:5")
    await expect(transport.send("6")).rejects.toBeInstanceOf(DroppedReplyError)

    expect(() => transport.writeStorage?.("a", "1")).toThrow(StorageQuotaError)
    expect(() => transport.writeStorage?.("b", "2")).not.toThrow()
    expect(() => transport.writeStorage?.("c", "3")).toThrow(StorageQuotaError)
  })
})

describe("P1-1 geometry-oracle two-pass collection and color/bg caching", () => {
  test("collects all document-relative rects before scrollIntoView, skips in-viewport scroll, and caches ancestor bg", async () => {
    let capturedScript = ""
    const page: BrowserPageLike = {
      evaluate: async <T>(fn: string | ((...args: never[]) => T | Promise<T>)) => {
        capturedScript = typeof fn === "string" ? fn : fn.toString()
        return { viewportWidth: 400, scrollWidth: 400, clientWidth: 400, controls: [] } as T
      },
    }
    await auditPageGeometry(page)

    const log: string[] = []
    let scrollX = 50
    let scrollY = 200
    let styleCallsParent = 0
    const parentEl = {
      tagName: "DIV",
      parentElement: null,
      _bg: "rgb(255, 255, 255)",
    }
    const makeBtn = (id: string, left: number, top: number) => ({
      tagName: "BUTTON",
      id,
      parentElement: parentEl,
      textContent: id,
      _bg: "transparent",
      _fg: "rgb(0, 0, 0)",
      getAttribute: (name: string) => (name === "id" ? id : null),
      contains: () => false,
      getBoundingClientRect: () => {
        log.push(`rect:${id}`)
        return { left: left - scrollX, top: top - scrollY, width: 100, height: 40 }
      },
      scrollIntoView: () => {
        log.push(`scroll:${id}`)
        scrollY = Math.max(0, top - 100)
      },
    })
    const btnInView = makeBtn("in-view", 100, 300) // viewport y = 100 (center 120, inside 0..600)
    const btnInView2 = makeBtn("in-view-2", 220, 300)
    const btnOffScreen = makeBtn("off-screen", 100, 1200) // viewport y = 1000 (outside 0..600)
    const els = [btnInView, btnInView2, btnOffScreen]

    const fakeDoc = {
      createElement: () => ({
        width: 0,
        height: 0,
        getContext: () => null,
      }),
      querySelectorAll: () => els,
      elementFromPoint: () => null,
      documentElement: { scrollWidth: 400, clientWidth: 400 },
    }
    const fakeWin = {
      get scrollX() {
        return scrollX
      },
      get scrollY() {
        return scrollY
      },
      innerWidth: 400,
      innerHeight: 600,
      scrollTo: (x: number, y: number) => {
        log.push(`restore:${x},${y}`)
        scrollX = x
        scrollY = y
      },
    }
    const fakeGetComputedStyle = (el: { _bg?: string; _fg?: string }) => {
      if (el === parentEl) styleCallsParent += 1
      return {
        display: "block",
        visibility: "visible",
        opacity: "1",
        backgroundColor: el._bg ?? "transparent",
        color: el._fg ?? "rgb(0, 0, 0)",
        fontSize: "14px",
        fontWeight: "400",
      }
    }

    const runner = new Function("document", "window", "getComputedStyle", `return ${capturedScript}`)
    const snap = runner(fakeDoc, fakeWin, fakeGetComputedStyle) as PageGeometrySnapshot

    // All Pass 1 rects must occur BEFORE the first scrollIntoView.
    const firstScrollIdx = log.indexOf("scroll:off-screen")
    expect(firstScrollIdx).toBeGreaterThan(-1)
    expect(log.slice(0, 3)).toEqual(["rect:in-view", "rect:in-view-2", "rect:off-screen"])
    expect(log.includes("scroll:in-view")).toBe(false)
    expect(log.includes("scroll:in-view-2")).toBe(false)
    expect(log[log.length - 1]).toBe("restore:50,200")
    expect(scrollY).toBe(200)

    // Returned coordinates must be document-relative (savedX/savedY added).
    expect(snap.controls.map((c) => ({ id: c.selector, x: c.x, y: c.y }))).toEqual([
      { id: "in-view", x: 100, y: 300 },
      { id: "in-view-2", x: 220, y: 300 },
      { id: "off-screen", x: 100, y: 1200 },
    ])

    // Shared ancestor effective background was computed and cached once.
    expect(styleCallsParent).toBe(1)
  })
})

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
    const expected = '[data-action="a\\"b\\\\c\\a d\\fffd e"], [data-onto-action="a\\"b\\\\c\\a d\\fffd e"]'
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

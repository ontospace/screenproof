// Runtime regression tests: race explorer, fault transport, and geometry oracle.
import { describe, expect, test } from "bun:test"
import { auditPageGeometry, type BrowserPageLike, type PageGeometrySnapshot } from "../src/browser/geometry-oracle"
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

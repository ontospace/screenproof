// lemmascript-exempt(test-harness): Formal engine verification tests for DPOR, statechart, CFG fixed-point, and Z3 QF_LRA upgrades.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { verifyEngineReceipt } from "../src/receipt"
import { verifyEventLoop, verifyPromiseGraph, verifySwMultitab } from "../src/verify/deep/concurrency/index"
import { analyzeCompositorAnimations } from "../src/verify/deep/jank/compositor-animation"
import { verifyResourceTypestate } from "../src/verify/deep/systems/resource-typestate"

const ROOT = resolve(import.meta.dir, "..")

describe("formal engines: promise-graph DPOR", () => {
  test("explores 2-invocation DPOR races and emits traces + sp1 replay tokens", async () => {
    const buggy = `
      const fetchInner = (q, signal) => fetch("/api?q=" + q)
      const fetchMid = (q, signal) => fetchInner(q, signal)
      const search = async (q) => {
        const ac = new AbortController()
        setLoading(true)
        try {
          const res = await fetchMid(q, ac.signal)
          setResults(res)
        } catch (err) {
          setError(err)
        } finally {
          setLoading(false)
        }
      }
    `
    const report = await verifyPromiseGraph(buggy)
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("bounded-model-checked")
    expect(report.exploredInterleavings).toBeGreaterThan(0)

    const stale = report.findings.find((f) => f.code === "stale-response-overwrite")
    const fin = report.findings.find((f) => f.code === "premature-finally-loading")
    const abortErr = report.findings.find((f) => f.code === "unhandled-abort-error")
    const sigDrop = report.findings.find((f) => f.code === "abortsignal-not-threaded")

    for (const f of [stale, fin, abortErr, sigDrop]) {
      expect(f).toBeDefined()
      expect(f?.level).toBe("bounded-model-checked")
      expect(f?.trace?.length).toBeGreaterThanOrEqual(3)
      expect(f?.replayToken).toMatch(/^sp1_/)
    }
    expect(sigDrop?.message).toContain("fetchInner")
  })

  test("mints model-checker receipt when 2-invocation DPOR finds zero races", async () => {
    const clean = `
      const fetchItems = (q, signal) => fetch("/api/items?q=" + q, { signal })
      const load = async (q) => {
        const ac = new AbortController()
        const reqId = ++reqIdRef.current
        inFlightRef.current += 1
        setLoading(true)
        try {
          const res = await fetchItems(q, ac.signal)
          if (reqId === reqIdRef.current && !ac.signal.aborted) setResults(res)
        } catch (err) {
          if (err?.name === "AbortError" || ac.signal.aborted) return
          setError(err)
        } finally {
          inFlightRef.current -= 1
          if (inFlightRef.current === 0) setLoading(false)
        }
      }
    `
    const report = await verifyPromiseGraph(clean)
    expect(report.ok).toBe(true)
    expect(report.exploredInterleavings).toBeGreaterThan(0)
    expect(report.receipts.length).toBe(1)
    expect(verifyEngineReceipt(report.receipts[0], "screenproof/promise-graph", ["model-checker"]).ok).toBe(true)
  })
})

describe("formal engines: event-loop statecharts", () => {
  test("model-checks all 6 hazards and emits real statechart counterexample paths", async () => {
    const combined = `
      class Widget extends HTMLElement {
        connectedCallback() {
          const root = this.attachShadow({ mode: "open" })
          root.addEventListener("click", (e) => {
            if (e.target.tagName === "INPUT") focus()
          })
        }
      }
      function Page() {
        const [params] = useSearchParams()
        useEffect(() => { router.push("/p?x=" + params) }, [params])
        const submit = async () => {
          setBusy(true)
          await fetch("/api/order", { method: "POST" })
        }
        return (
          <div onClick={open}>
            <input value={q} onBlur={() => setOpen(false)} onChange={(e) => setQ(e.target.value.toUpperCase())} />
            <li onClick={submit}>Go</li>
            {createPortal(<button onClick={save}>Save</button>, document.body)}
          </div>
        )
      }
    `
    const report = await verifyEventLoop(combined)
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("model-checked")
    expect(report.checkedModels).toBeGreaterThanOrEqual(6)
    const codes = new Set(report.findings.map((f) => f.code))
    expect(codes.has("blur-unmounts-click")).toBe(true)
    expect(codes.has("double-submit-before-commit")).toBe(true)
    expect(codes.has("portal-synthetic-bubble")).toBe(true)
    expect(codes.has("shadow-dom-retargeting")).toBe(true)
    expect(codes.has("ime-uncomposition-guarded-input")).toBe(true)
    expect(codes.has("url-sync-back-button-trap")).toBe(true)
    for (const f of report.findings) {
      expect(f.level).toBe("model-checked")
      expect(f.trace?.length).toBeGreaterThanOrEqual(3)
      expect(f.witness).toContain("->")
    }
  })

  test("mints model-checker receipt when guarded statechart passes", async () => {
    const clean = `
      function SearchPage() {
        const [params] = useSearchParams()
        useEffect(() => { router.replace("/search?q=" + params) }, [params])
        return <input value={code} onChange={(e) => { if (!e.nativeEvent.isComposing) setCode(e.target.value.toUpperCase()) }} />
      }
    `
    const report = await verifyEventLoop(clean)
    expect(report.ok).toBe(true)
    expect(report.checkedModels).toBeGreaterThanOrEqual(2)
    expect(report.receipts.length).toBe(1)
    expect(verifyEngineReceipt(report.receipts[0], "screenproof/event-loop", ["model-checker"]).ok).toBe(true)
  })
})

describe("formal engines: sw-multitab DPOR + statechart", () => {
  test("reports statechart trace for IDB tx auto-commit and DPOR traces/tokens for 2-tab races", async () => {
    const idbAuto = `
      async function save(db, url) {
        const tx = db.transaction("docs", "readwrite")
        const store = tx.objectStore("docs")
        const body = await fetch(url)
        store.put(body)
      }
    `
    const rAuto = await verifySwMultitab(idbAuto)
    const txF = rAuto.findings.find((f) => f.code === "idb-tx-auto-commit")
    expect(txF?.level).toBe("model-checked")
    expect(txF?.trace?.length).toBeGreaterThanOrEqual(3)

    const swAndIdb = `
      self.addEventListener("install", () => self.skipWaiting())
      self.addEventListener("activate", (e) => e.waitUntil(Promise.all([self.clients.claim(), caches.delete("v1")])))
      const req = indexedDB.open("app", 2)
      const ch = new BroadcastChannel("auth")
      ch.onmessage = (e) => { if (e.data.type === "logout") localStorage.removeItem("token") }
      async function refresh() {
        const res = await fetch("/refresh")
        localStorage.setItem("token", res.token)
      }
    `
    const rMulti = await verifySwMultitab(swAndIdb)
    for (const code of ["sw-split-brain-chunk-skew", "idb-missing-versionchange", "cross-tab-auth-resurrection"] as const) {
      const f = rMulti.findings.find((x) => x.code === code)
      expect(f).toBeDefined()
      expect(f?.level).toBe("bounded-model-checked")
      expect(f?.trace?.length).toBeGreaterThanOrEqual(2)
      expect(f?.replayToken).toMatch(/^sp1_/)
    }
  })

  test("mints model-checker receipt for safe multi-tab module", async () => {
    const clean = `
      const req = indexedDB.open("app", 2)
      req.onsuccess = () => {
        const db = req.result
        db.onversionchange = () => db.close()
      }
      let sessionEpoch = 0
      const ch = new BroadcastChannel("auth")
      ch.onmessage = (e) => { if (e.data.type === "logout") { sessionEpoch += 1; localStorage.removeItem("token") } }
      async function refresh() {
        const epoch = sessionEpoch
        const res = await fetch("/refresh")
        if (epoch !== sessionEpoch) return
        localStorage.setItem("token", res.token)
      }
    `
    const report = await verifySwMultitab(clean)
    expect(report.ok).toBe(true)
    expect(report.receipts.length).toBe(1)
    expect(verifyEngineReceipt(report.receipts[0], "screenproof/sw-multitab", ["model-checker"]).ok).toBe(true)
  })
})

describe("formal engines: resource-typestate CFG fixed-point", () => {
  test("computes shortest CFG path witness for MediaPreviewLeak.ts", async () => {
    const src = readFileSync(join(ROOT, "example-bugs/typescript/MediaPreviewLeak.ts"), "utf8")
    const report = await verifyResourceTypestate({ source: src, fileName: "MediaPreviewLeak.ts" })
    expect(report.ok).toBe(false)
    const f = report.findings.find((x) => x.code === "resource-leak-early-return")
    expect(f).toBeDefined()
    expect(f?.path?.length).toBeGreaterThanOrEqual(3)
    expect(f?.counterexample).toContain("acquire(url)")
    expect(f?.counterexample).toContain("return")
    expect(f?.counterexample).toContain("Live -> Leaked")
  })

  test("handles loops and try/catch/finally CFG edges accurately", async () => {
    const loopLeak = `
      function process(blob: Blob, items: string[]) {
        const url = URL.createObjectURL(blob)
        for (const item of items) {
          if (item === "stop") return item
        }
        URL.revokeObjectURL(url)
        return "ok"
      }
    `
    const rLeak = await verifyResourceTypestate({ source: loopLeak, fileName: "loop.ts" })
    const f = rLeak.findings.find((x) => x.code === "resource-leak-early-return")
    expect(f).toBeDefined()
    expect(f?.path?.some((step) => step.includes("loop"))).toBe(true)

    const safeFinally = `
      async function run(blob: Blob, send: (u: string) => Promise<void>) {
        const url = URL.createObjectURL(blob)
        try {
          await send(url)
        } catch (e) {
          throw e
        } finally {
          URL.revokeObjectURL(url)
        }
      }
    `
    const rSafe = await verifyResourceTypestate({ source: safeFinally, fileName: "safe.ts" })
    expect(rSafe.ok).toBe(true)
    expect(rSafe.findings).toHaveLength(0)
  })

  test("produces CFG path witness from detach to use-after-detach", async () => {
    const src = `
      export function send(worker: Worker) {
        const buf = new ArrayBuffer(32)
        worker.postMessage(buf, [buf])
        return buf.byteLength
      }
    `
    const report = await verifyResourceTypestate({ source: src, fileName: "detach.ts" })
    const f = report.findings.find((x) => x.code === "transferable-use-after-detach")
    expect(f).toBeDefined()
    expect(f?.path?.length).toBeGreaterThanOrEqual(2)
    expect(f?.counterexample).toContain("->")
  })
})

describe("formal engines: compositor-animation Z3 QF_LRA + scroll statechart", () => {
  test("solves Z3 QF_LRA budget for layout animations & will-change explosion with concrete witness", async () => {
    const css = `
      * { will-change: transform; }
      @keyframes expand { from { width: 10px; } to { width: 200px; } }
    `
    const report = await analyzeCompositorAnimations(css, "anim.css")
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("smt-proved")
    expect(report.smtQuery).toContain("(set-logic QF_LRA)")
    const f = report.findings.find((x) => x.code === "gpu-layer-explosion")
    expect(f?.level).toBe("smt-proved")
    expect(f?.witness).toContain("viewport")
    expect(f?.witness).toContain("elements=")
  })

  test("proves compositor-only animation safe via Z3 unsat receipt and model-checks scroll listener", async () => {
    const clean = `
      function mount(el: HTMLElement) {
        el.animate([{ transform: "scale(1)" }, { transform: "scale(1.05)" }], { duration: 200 })
        window.addEventListener("scroll", () => {}, { passive: true })
      }
    `
    const rClean = await analyzeCompositorAnimations(clean, "clean.ts")
    expect(rClean.ok).toBe(true)
    expect(rClean.proofLevel).toBe("smt-proved")
    expect(rClean.receipts.length).toBe(1)
    expect(verifyEngineReceipt(rClean.receipts[0], "screenproof/compositor-budget", ["smt"]).ok).toBe(true)

    const nonPassive = `
      window.addEventListener("wheel", (e) => { console.log(e.deltaY) })
    `
    const rScroll = await analyzeCompositorAnimations(nonPassive, "scroll.ts")
    const sf = rScroll.findings.find((x) => x.code === "non-passive-scroll-listener")
    expect(sf?.level).toBe("model-checked")
    expect(sf?.witness).toContain("compositor blocked")
  })
})

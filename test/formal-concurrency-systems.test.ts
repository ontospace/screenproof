// Formal engine verification tests for DPOR, statechart, CFG fixed-point, and Z3 QF_LRA upgrades.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { verifyEngineReceipt } from "../src/receipt"
import { verifyEventLoop, verifyPromiseGraph, verifySwMultitab } from "../src/verify/deep/concurrency/index"
import { analyzeCompositorAnimations } from "../src/verify/deep/jank/compositor-animation"
import { verifyResourceTypestate } from "../src/verify/deep/systems/resource-typestate"

const ROOT = resolve(import.meta.dir, "..")

describe("formal engines: promise-graph schedule exploration", () => {
  test("explores two-invocation races and emits traces and replay tokens", async () => {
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

    expect(abortErr).toBeUndefined()
    for (const f of [stale, fin, sigDrop]) {
      expect(f).toBeDefined()
      expect(f?.level).toBe("bounded-model-checked")
      expect(f?.trace?.length).toBeGreaterThan(0)
      expect(f?.replayToken).toMatch(/^sp1_/)
    }
    expect(sigDrop?.line).toBe(2)
    const aborted = buggy
      .replace('fetch("/api?q=" + q)', 'fetch("/api?q=" + q, { signal })')
      .replace("const ac = new AbortController()", "const ac = new AbortController(); ac.abort()")
    const withAbort = await verifyPromiseGraph(aborted)
    expect(withAbort.findings.find((f) => f.code === "unhandled-abort-error")?.witness).toContain("rejects with AbortError")
  })

  test("mints property-bound model-checker receipts when two-invocation exploration finds zero races", async () => {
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
    expect((await verifyPromiseGraph(clean)).incomplete[0]?.code).toBe("deep/concurrency/stale-response-overwrite")
    const scoped = "const reqIdRef = useRef(0); const inFlightRef = useRef(0);" + clean
    const report = await verifyPromiseGraph(scoped)
    expect(report.ok).toBe(true)
    expect(report.exploredInterleavings).toBeGreaterThan(0)
    expect(report.receipts.length).toBe(3)
    for (const receipt of report.receipts) expect(verifyEngineReceipt(receipt, receipt.ruleId, ["model-checker"]).ok).toBe(true)
  })
})

describe("formal engines: event-loop schedule exploration", () => {
  test("model-checks all six event hazards and emits replayable counterexample paths", async () => {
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
    const original = await verifyEventLoop(combined)
    expect(original.incomplete.some((f) => f.code === "deep/concurrency/portal-synthetic-bubble")).toBe(true)
    expect(original.findings.some((f) => f.code === "blur-unmounts-click" || f.code === "shadow-dom-retargeting")).toBe(false)
    const withEffects = combined
      .replace("root.addEventListener", "document.addEventListener")
      .replace('"/p?x=" + params', '"/p?x=" + params.get("x")')
      .replace("function Page() {", "function Page() { const [visible, setOpen] = useState(true);")
      .replace("<li onClick={submit}>Go</li>", "{visible && <li onClick={submit}>Go</li>}")
      .replace("onClick={save}", "onClick={() => console.log('save')}")
    const report = await verifyEventLoop(withEffects)
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("bounded-model-checked")
    expect(report.checkedModels).toBeGreaterThanOrEqual(6)
    const codes = new Set(report.findings.map((f) => f.code))
    expect(codes.has("blur-unmounts-click")).toBe(true)
    expect(codes.has("double-submit-before-commit")).toBe(true)
    expect(codes.has("portal-synthetic-bubble")).toBe(true)
    expect(codes.has("shadow-dom-retargeting")).toBe(true)
    expect(codes.has("ime-uncomposition-guarded-input")).toBe(true)
    expect(codes.has("url-sync-back-button-trap")).toBe(true)
    for (const f of report.findings) {
      expect(f.level).toBe("bounded-model-checked")
      expect(f.trace?.length).toBeGreaterThan(0)
      expect(f.replayToken).toMatch(/^sp1_/)
    }
  })

  test("mints model-checker receipts when guarded event schedules pass", async () => {
    const clean = `
      function SearchPage() {
        const [params] = useSearchParams()
        useEffect(() => { router.replace("/search?q=" + params) }, [params])
        return <input value={code} onChange={(e) => { if (!e.nativeEvent.isComposing) setCode(e.target.value.toUpperCase()) }} />
      }
    `
    expect((await verifyEventLoop(clean)).incomplete[0]?.code).toBe("deep/concurrency/url-sync-back-button-trap")
    const scoped = clean.replace('"/search?q=" + params', '"/search?q=" + params.get("q")')
    const report = await verifyEventLoop(scoped)
    expect(report.ok).toBe(true)
    expect(report.checkedModels).toBeGreaterThanOrEqual(2)
    expect(report.receipts.length).toBeGreaterThanOrEqual(2)
    for (const receipt of report.receipts) expect(verifyEngineReceipt(receipt, receipt.ruleId, ["model-checker"]).ok).toBe(true)
  })
})

describe("formal engines: sw-multitab schedule exploration", () => {
  test("reports IDB transaction and cross-tab replay traces", async () => {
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
    expect(txF?.level).toBe("bounded-model-checked")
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
    expect(report.receipts.length).toBe(2)
    for (const receipt of report.receipts) expect(verifyEngineReceipt(receipt, receipt.ruleId, ["model-checker"]).ok).toBe(true)
  })
})

describe("formal engines: resource-typestate CFG fixed-point", () => {
  test("computes shortest CFG path witness for MediaPreviewLeak.ts", async () => {
    const src = readFileSync(join(ROOT, "examples/typescript/MediaPreviewLeak.ts"), "utf8")
    const report = await verifyResourceTypestate({ source: src, fileName: "MediaPreviewLeak.ts" })
    expect(report.ok).toBe(false)
    const f = report.findings.find((x) => x.code === "resource-leak-early-return")
    expect(f).toBeDefined()
    expect(f?.path?.length).toBeGreaterThanOrEqual(3)
    expect(f?.counterexample).toContain("acquire(url)")
    expect(f?.counterexample).toContain("return")
    expect(f?.counterexample).toContain("Live -> Leaked")
  }, 15_000)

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
  }, 15_000)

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
    expect(f?.counterexample).toContain("→")
  })
})

describe("formal engines: compositor layer budgets and scroll dispatch", () => {
  test("checks the layer count and byte budget with an integer witness", async () => {
    const css = `
      * { will-change: transform; }
      @keyframes expand { from { width: 10px; } to { width: 200px; } }
    `
    const report = await analyzeCompositorAnimations(css, "anim.css")
    expect(report.ok).toBe(false)
    expect(report.smtQuery).toContain("(set-logic QF_LIA)")
    expect(report.receipts).toHaveLength(1)
    expect(verifyEngineReceipt(report.receipts[0], "screenproof/compositor-layer-budget", ["smt"]).ok).toBe(true)
    expect(report.receipts[0]?.status).toBe("sat")
    const f = report.findings.find((x) => x.code === "gpu-layer-explosion")
    expect(f?.level).toBe("smt-proved")
    const m = /(\d+) simultaneous 3840×2160 RGBA layers require (\d+) bytes/.exec(f?.witness ?? "")
    expect(m).not.toBeNull()
    expect(Number(m?.[1]) * 3840 * 2160 * 4).toBe(Number(m?.[2]))
    expect(Number(m?.[2])).toBeGreaterThan(256 * 1024 * 1024)
  })

  test("executes compositor-only transforms and distinguishes implicit and explicit root passive options", async () => {
    const clean = `
      function mount(el: HTMLElement) {
        el.animate([{ transform: "scale(1)" }, { transform: "scale(1.05)" }], { duration: 200 })
        window.addEventListener("scroll", () => {}, { passive: true })
      }
    `
    const rClean = await analyzeCompositorAnimations(clean, "clean.ts")
    expect(rClean.ok).toBe(true)
    expect(rClean.proofLevel).toBe("bounded-model-checked")
    expect(rClean.animTargetsChecked).toBeGreaterThan(0)
    expect(rClean.incomplete).toBeUndefined()
    expect(rClean.receipts).toHaveLength(0)

    const nonPassive = `
      window.addEventListener("wheel", (e) => { console.log(e.deltaY) })
    `
    const implicit = await analyzeCompositorAnimations(nonPassive, "scroll.ts")
    expect(implicit.findings).toHaveLength(0)
    expect(implicit.animTargetsChecked).toBeGreaterThan(0)
    const rScroll = await analyzeCompositorAnimations(nonPassive.replace(" })", " }, { passive: false })"), "scroll.ts")
    const sf = rScroll.findings.find((x) => x.code === "non-passive-scroll-listener")
    expect(sf?.level).toBe("bounded-model-checked")
    expect(sf?.witness).toContain("passive=false")
    expect(sf?.witness).toContain("waits for listener completion")
  })
})

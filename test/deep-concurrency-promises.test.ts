// Deep concurrency verification tests: promise-graph, service worker multitab, and umbrella API.
import { describe, expect, test } from "bun:test"
import { verifyConcurrencyDeep, verifyPromiseGraph, verifySwMultitab } from "../src/verify/deep/concurrency/index"

describe("deep/concurrency/promise-graph", () => {
  test("catches stale response overwrite in async event handler and passes reqId guard", async () => {
    const buggy = `
      function Search() {
        const onSearch = async (q) => {
          const res = await api.search(q)
          setResults(res)
        }
        return null
      }
    `
    const fixed = `
      function Search() {
        const reqIdRef = useRef(0)
        const onSearch = async (q) => {
          const reqId = ++reqIdRef.current
          const res = await api.search(q)
          if (reqId !== reqIdRef.current) return
          setResults(res)
        }
        return null
      }
    `
    expect((await verifyPromiseGraph(buggy)).findings.some((f) => f.code === "stale-response-overwrite")).toBe(true)
    expect((await verifyPromiseGraph(fixed)).ok).toBe(true)
  })

  test("catches premature finally setLoading(false) and passes inFlight counter guard", async () => {
    const buggy = `
      const loadPage = async () => {
        setLoading(true)
        try {
          const data = await fetch("/api/page")
          setData(data)
        } finally {
          setLoading(false)
        }
      }
    `
    const fixed = `
      const loadPage = async () => {
        const reqId = ++reqIdRef.current
        inFlightRef.current += 1
        setLoading(true)
        try {
          const data = await fetch("/api/page")
          if (reqId === reqIdRef.current) setData(data)
        } finally {
          inFlightRef.current -= 1
          if (inFlightRef.current === 0) setLoading(false)
        }
      }
    `
    expect((await verifyPromiseGraph(buggy)).findings.some((f) => f.code === "premature-finally-loading")).toBe(true)
    expect((await verifyPromiseGraph(fixed)).incomplete[0]?.code).toBe("deep/concurrency/stale-response-overwrite")
    expect((await verifyPromiseGraph("const reqIdRef = useRef(0); const inFlightRef = useRef(0);" + fixed)).ok).toBe(true)
  })

  test("catches unhandled AbortError in catch and passes AbortError check", async () => {
    const buggy = `
      const search = async (q) => {
        const ac = new AbortController()
        try {
          const res = await fetch("/api?q=" + q, { signal: ac.signal })
          setResults(res)
        } catch (err) {
          setError(err)
        }
      }
    `
    const fixed = `
      const search = async (q) => {
        const ac = new AbortController()
        try {
          const res = await fetch("/api?q=" + q, { signal: ac.signal })
          setResults(res)
        } catch (err) {
          if (err?.name === "AbortError" || ac.signal.aborted) return
          setError(err)
        }
      }
    `
    const aborts = (source: string) => source.replace("const ac = new AbortController()", "const ac = new AbortController(); ac.abort()")
    expect((await verifyPromiseGraph(buggy)).findings.some((f) => f.code === "unhandled-abort-error")).toBe(false)
    expect((await verifyPromiseGraph(aborts(buggy))).findings.some((f) => f.code === "unhandled-abort-error")).toBe(true)
    expect((await verifyPromiseGraph(aborts(fixed))).ok).toBe(true)
  })

  test("catches AbortSignal not threaded directly and through helper", async () => {
    const directBuggy = `
      const load = async () => {
        const ac = new AbortController()
        const res = await fetch("/api/items")
        setResults(res)
      }
    `
    const helperBuggy = `
      const fetchItems = (q, signal) => fetch("/api/items?q=" + q)
      const load = async (q) => {
        const ac = new AbortController()
        try {
          const res = await fetchItems(q, ac.signal)
          if (!ac.signal.aborted) setResults(res)
        } catch (err) {
          if (err.name === "AbortError") return
          setError(err)
        }
      }
    `
    const fixed = `
      const fetchItems = (q, signal) => fetch("/api/items?q=" + q, { signal })
      const load = async (q) => {
        const ac = new AbortController()
        try {
          const res = await fetchItems(q, ac.signal)
          if (!ac.signal.aborted) setResults(res)
        } catch (err) {
          if (err.name === "AbortError") return
          setError(err)
        }
      }
    `
    expect((await verifyPromiseGraph(directBuggy)).findings.some((f) => f.code === "abortsignal-not-threaded")).toBe(true)
    expect((await verifyPromiseGraph(helperBuggy)).findings.some((f) => f.code === "abortsignal-not-threaded")).toBe(true)
    const threaded = await verifyPromiseGraph(fixed)
    expect(threaded.findings.some((f) => f.code === "abortsignal-not-threaded")).toBe(false)
    expect(threaded.findings.some((f) => f.code === "stale-response-overwrite")).toBe(true)
    const ordered =
      "const sequence = useRef(0);" +
      fixed
        .replace("const ac = new AbortController()", "const ac = new AbortController(); const id = ++sequence.current")
        .replace("if (!ac.signal.aborted)", "if (id === sequence.current && !ac.signal.aborted)")
    expect((await verifyPromiseGraph(ordered)).ok).toBe(true)
  })

  test("excludes non-state setters (setTimeout, setStringAsync, setItem, setAttribute, setHeader, map.set, Date.set*) while catching real state writes", async () => {
    const nonStateCalls = `
      import { setStringAsync } from "expo-clipboard"
      function ReferralCard({ code }: { code: string }) {
        const [copied, setCopied] = useState(false)
        const handleCopy = async () => {
          await setStringAsync(code)
          setCopied(true)
          setTimeout(() => setCopied(false), 2000)
          setInterval(() => {}, 1000)
          setImmediate(() => {})
        }
        const saveMeta = async (el: HTMLElement, res: Response, map: Map<string, string>, d: Date, input: HTMLInputElement) => {
          const val = await fetch("/api/meta")
          Clipboard.setStringAsync(val)
          localStorage.setItem("k", val)
          el.setAttribute("data-v", val)
          el.style.setProperty("--v", val)
          res.setHeader("x-v", val)
          map.set("k", val)
          d.setTime(1234)
          input.setSelectionRange(0, 1)
        }
        return null
      }
    `
    const cleanRes = await verifyPromiseGraph(nonStateCalls)
    expect(cleanRes.findings.filter((f) => f.code === "stale-response-overwrite")).toHaveLength(0)

    const realStoreWrite = `
      const useItemsStore = create((set) => ({
        items: [],
        load: async (q: string) => {
          const items = await fetch("/api/items?q=" + q)
          set({ items })
        },
      }))
      async function syncStore(store: { setState: (v: unknown) => void }, dataRef: { current: unknown }) {
        const payload = await fetch("/api/payload")
        store.setState(payload)
      }
      async function syncRef(dataRef: { current: unknown }) {
        const payload = await fetch("/api/payload")
        dataRef.current = payload
      }
    `
    const buggyRes = await verifyPromiseGraph(realStoreWrite)
    expect(buggyRes.findings.filter((f) => f.code === "stale-response-overwrite")).toHaveLength(3)
  })

  test("models detached Promise chains: catches stale overwrite, nested chains, interleavings, sync order, and unhandled abort", async () => {
    const detachedBuggy = `
      import { useEffect, useState } from "react"
      export function Modal({ countMatches }: { countMatches: (p: string) => Promise<number> }) {
        const [previewCount, setPreviewCount] = useState<number | null>(null)
        const [previewLoading, setPreviewLoading] = useState(false)
        useEffect(() => {
          setPreviewLoading(true)
          const handle = setTimeout(() => {
            countMatches("q")
              .then((n) => setPreviewCount(n))
              .catch(() => setPreviewCount(null))
              .finally(() => setPreviewLoading(false))
          }, 400)
          return () => clearTimeout(handle)
        }, [countMatches])
        return <div>{previewLoading ? "..." : previewCount}</div>
      }
    `
    const bad = await verifyPromiseGraph(detachedBuggy, { fileName: "modal.tsx" })
    const hit = bad.findings.find((f) => f.code === "stale-response-overwrite" && f.severity === "error")
    expect(hit).toMatchObject({ code: "stale-response-overwrite", severity: "error", level: "bounded-model-checked" })
    expect(bad.incomplete.filter((f) => f.code === "deep/concurrency/stale-response-overwrite")).toHaveLength(0)

    const detachedSafe = `
      import { useState } from "react"
      export function SafeSearch() {
        const [data, setData] = useState<string>("")
        const reqIdRef = useRef(0)
        const run = (q: string) => {
          const reqId = ++reqIdRef.current
          fetch("/api?q=" + q).then((res) => {
            if (reqId === reqIdRef.current) setData(res)
          })
        }
        return <div>{data}</div>
      }
    `
    const safeRes = await verifyPromiseGraph(detachedSafe, { fileName: "safe-search.tsx" })
    expect(safeRes.findings.filter((f) => f.code === "stale-response-overwrite")).toHaveLength(0)
    expect(safeRes.incomplete.filter((f) => f.code === "deep/concurrency/stale-response-overwrite")).toHaveLength(0)

    const nestedDetached = `
      import { useState } from "react"
      export function Nested() {
        const [data, setData] = useState<string>("")
        const run = (q: string) => {
          fetch("/a?q=" + q).then(() => {
            fetch("/b?q=" + q).then((res) => setData(res))
          })
        }
        return <div>{data}</div>
      }
    `
    const nestedRes = await verifyPromiseGraph(nestedDetached, { fileName: "nested.tsx" })
    expect(nestedRes.findings.some((f) => f.code === "stale-response-overwrite" && f.severity === "error" && f.level === "bounded-model-checked")).toBe(true)

    const syncOrder = `
      import { useState } from "react"
      export function SyncOrder() {
        const [data, setData] = useState<string>("")
        const run = (q: string) => {
          let skipped = false
          fetch("/api?q=" + q).then((res) => {
            if (!skipped) setData(res)
          })
          skipped = true
        }
        return <div>{data}</div>
      }
    `
    const orderRes = await verifyPromiseGraph(syncOrder, { fileName: "sync-order.tsx" })
    expect(orderRes.findings.filter((f) => f.code === "stale-response-overwrite")).toHaveLength(0)

    const unhandledAbort = `
      const run = () => {
        const ac = new AbortController()
        ac.abort()
        fetch("/api", { signal: ac.signal }).then((res) => setData(res))
      }
    `
    const abortRes = await verifyPromiseGraph(unhandledAbort, { fileName: "abort.tsx" })
    expect(abortRes.findings.some((f) => f.code === "unhandled-abort-error" && f.severity === "error")).toBe(true)
  }, 30000)

  test("interleaves multiple detached Promise chains spawned in the same turn", async () => {
    const multiDetached = `
      import { useState } from "react"
      export function Multi() {
        const [data, setData] = useState<string>("")
        const run = (q: string) => {
          fetch("/first?q=" + q).then((res) => setData(res))
          fetch("/second?q=" + q).then((res) => setData(res))
        }
        return <div>{data}</div>
      }
    `
    const res = await verifyPromiseGraph(multiDetached, { fileName: "multi-detached.tsx" })
    expect(res.findings.some((f) => f.code === "stale-response-overwrite" && f.severity === "error" && f.level === "bounded-model-checked")).toBe(true)
    expect(res.incomplete.some((f) => f.message.includes("Detached Promise chain"))).toBe(false)
    for (const item of res.incomplete) expect(item.message).toContain("1800-state limit")
  }, 30000)
})

describe("deep/concurrency/sw-multitab", () => {
  test("catches IDB transaction auto-commit across non-IDB await and passes safe ordering", async () => {
    const buggy = `
      async function saveRecord(db, url) {
        const tx = db.transaction("records", "readwrite")
        const store = tx.objectStore("records")
        const payload = await fetch(url)
        store.put(payload)
      }
    `
    const buggyCrypto = `
      async function saveHash(db, bytes) {
        const tx = db.transaction("hashes", "readwrite")
        const digest = await crypto.subtle.digest("SHA-256", bytes)
        tx.objectStore("hashes").put(digest)
      }
    `
    const clean = `
      async function saveRecord(db, url) {
        const payload = await fetch(url)
        const tx = db.transaction("records", "readwrite")
        tx.objectStore("records").put(payload)
        await tx.done
      }
    `
    expect((await verifySwMultitab(buggy)).findings.some((f) => f.code === "idb-tx-auto-commit")).toBe(true)
    expect((await verifySwMultitab(buggyCrypto)).findings.some((f) => f.code === "idb-tx-auto-commit")).toBe(true)
    expect((await verifySwMultitab(clean)).ok).toBe(true)
  })

  test("catches SW skipWaiting + clients.claim + caches.delete split-brain and passes safe activate", async () => {
    const buggy = `
      self.addEventListener("install", () => self.skipWaiting())
      self.addEventListener("activate", (event) => {
        event.waitUntil(Promise.all([self.clients.claim(), caches.delete("v1-chunks")]))
      })
    `
    const clean = `
      self.addEventListener("activate", (event) => {
        event.waitUntil(caches.delete("v0-old"))
      })
    `
    expect((await verifySwMultitab(buggy)).findings.some((f) => f.code === "sw-split-brain-chunk-skew")).toBe(true)
    expect((await verifySwMultitab(clean)).ok).toBe(true)
  })

  test("catches indexedDB.open without onversionchange db.close() and passes with close handler", async () => {
    const buggy = `
      const req = indexedDB.open("mydb", 2)
      req.onsuccess = () => {
        const db = req.result
        db.onversionchange = () => console.warn("upgrade needed")
      }
    `
    const clean = `
      const req = indexedDB.open("mydb", 2)
      req.onsuccess = () => {
        const db = req.result
        db.onversionchange = () => db.close()
      }
    `
    expect((await verifySwMultitab(buggy)).findings.some((f) => f.code === "idb-missing-versionchange")).toBe(true)
    expect((await verifySwMultitab(clean)).ok).toBe(true)
  })

  test("catches cross-tab auth-refresh resurrection and passes monotonic session epoch guard", async () => {
    const buggy = `
      const ch = new BroadcastChannel("auth")
      ch.onmessage = (e) => {
        if (e.data.type === "logout") localStorage.removeItem("token")
      }
      async function refreshToken() {
        const res = await fetch("/api/refresh")
        localStorage.setItem("token", res.token)
      }
    `
    const clean = `
      let sessionEpoch = 0
      const ch = new BroadcastChannel("auth")
      ch.onmessage = (e) => {
        if (e.data.type === "logout") {
          sessionEpoch += 1
          localStorage.removeItem("token")
        }
      }
      async function refreshToken() {
        const epoch = sessionEpoch
        const res = await fetch("/api/refresh")
        if (epoch !== sessionEpoch) return
        localStorage.setItem("token", res.token)
      }
    `
    expect((await verifySwMultitab(buggy)).findings.some((f) => f.code === "cross-tab-auth-resurrection")).toBe(true)
    expect((await verifySwMultitab(clean)).ok).toBe(true)
  })
})

describe("deep/concurrency/index", () => {
  test("verifyConcurrencyDeep aggregates all 4 checks on a single AST", async () => {
    const combinedBuggy = `
      function App() {
        const q = useQuery({ queryKey: ["items", { tab: "active", page: 1 }], queryFn: fetchItems })
        const onSearch = async (term) => {
          await queryClient.cancelQueries({ queryKey: ["items", "active"] })
          const res = await api.search(term)
          setResults(res)
        }
        return (
          <div onClick={open}>
            {createPortal(<button onClick={save}>Save</button>, document.body)}
          </div>
        )
      }
      const req = indexedDB.open("app", 1)
    `
    expect((await verifyConcurrencyDeep(combinedBuggy, { fileName: "App.tsx" })).incomplete.some((f) => f.code === "deep/concurrency/portal-synthetic-bubble")).toBe(true)
    const localCallbacks = combinedBuggy.replace("onClick={save}", "onClick={() => console.log('save')}")
    const report = await verifyConcurrencyDeep(localCallbacks, { fileName: "App.tsx", useSmt: true })
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "query-prefix-key-mismatch")).toBe(true)
    expect(report.findings.some((f) => f.code === "portal-synthetic-bubble")).toBe(true)
    expect(report.findings.some((f) => f.code === "stale-response-overwrite")).toBe(true)
    expect(report.findings.some((f) => f.code === "idb-missing-versionchange")).toBe(true)
    expect(report.trustBoundary.length).toBeGreaterThanOrEqual(4)

    const clean = `
      function CleanApp() {
        const [name, setName] = useState("")
        return <input value={name} onChange={(e) => { if (!e.nativeEvent.isComposing) setName(e.target.value.toUpperCase()) }} />
      }
    `
    const cleanReport = await verifyConcurrencyDeep(clean, { fileName: "CleanApp.tsx" })
    expect(cleanReport.ok).toBe(true)
    expect(cleanReport.findings).toHaveLength(0)
    expect(cleanReport.proved.length).toBeGreaterThanOrEqual(1)
  })

  test("regression: respects current() guard, skips nested double-reporting, and ignores structured { error } returns", async () => {
    const code = `
      async function outer(client: any, current: () => boolean, setMembers: (d: any) => void) {
        const loadPeople = async () => {
          const directory = await client.people()
          if (!current()) return ""
          setMembers(directory)
          return ""
        }
        return loadPeople()
      }
      async function ask(callerSignal?: AbortSignal) {
        const ac = new AbortController()
        try {
          const res = await fetch("/api", { signal: ac.signal })
          return { allowed: true, data: await res.json() }
        } catch (err) {
          return { allowed: false, error: err instanceof Error ? err.message : String(err) }
        }
      }
    `
    const rep = await verifyPromiseGraph(code, { fileName: "guarded.ts" })
    expect(rep.findings.filter((f) => f.code === "stale-response-overwrite")).toHaveLength(0)
    expect(rep.findings.filter((f) => f.code === "unhandled-abort-error")).toHaveLength(0)
  })

  test("regression R3: rule catalog strings mentioning SW/IDB/query cues emit 0 proved claims", async () => {
    const catalog = `
      export const CATALOG = [
        ["idb-missing-versionchange", "indexedDB.open without onversionchange"],
        ["sw-split-brain", "Service worker skipWaiting and clients.claim with caches.delete"],
        ["query", "useQuery and cancelQueries prefix check with BroadcastChannel"],
      ]
    `
    const rep = await verifyConcurrencyDeep(catalog, { fileName: "catalog-extra-deep-a.ts", useSmt: true })
    expect(rep.ok).toBe(true)
    expect(rep.reports.swMultitab.sitesChecked).toBe(0)
    expect(rep.reports.queryCache.checkedSites).toBe(0)
    expect(rep.proved).toHaveLength(0)
  })
})

// Tests for bounded concurrency schedule lowering and property-bound evidence.
import { describe, expect, test } from "bun:test"
import { verifyEngineReceipt } from "../src/receipt"
import { createVcCache } from "../src/verify/cache"
import { verifyConcurrencyDeep, verifyEventLoop, verifyPromiseGraph, verifyQueryCache, verifySwMultitab } from "../src/verify/deep/concurrency/index"
import { parseSmtIntModel } from "../src/verify/deep/concurrency/interleaving-z3"

describe("concurrency Z3 QF_LIA model parser", () => {
  test("parses positive and negative integer bindings from Z3 model output", () => {
    const sample = `(
      (define-fun e1 () Int 0)
      (define-fun e2 () Int 1)
      (define-fun mismatch_idx () Int (- 1))
      (define-fun tab2 () Int
        2)
    )`
    const m = parseSmtIntModel(sample)
    expect(m.get("e1")).toBe(0)
    expect(m.get("e2")).toBe(1)
    expect(m.get("mismatch_idx")).toBe(-1)
    expect(m.get("tab2")).toBe(2)
    expect(parseSmtIntModel(undefined).size).toBe(0)
  })
})

describe("bounded concurrency: promise-graph", () => {
  test("refutes unguarded async races with concrete schedule witnesses", async () => {
    const buggy = `
      const fetchInner = (q, signal) => fetch("/api?q=" + q)
      const search = async (q) => {
        const ac = new AbortController()
        setLoading(true)
        try {
          const res = await fetchInner(q, ac.signal)
          setResults(res)
        } catch (err) {
          setError(err)
        } finally {
          setLoading(false)
        }
      }
    `
    const report = await verifyPromiseGraph(buggy, { useSmt: true })
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("bounded-model-checked")

    const stale = report.findings.find((f) => f.code === "stale-response-overwrite")
    const fin = report.findings.find((f) => f.code === "premature-finally-loading")
    const aborted = await verifyPromiseGraph(
      buggy.replace('fetch("/api?q=" + q)', 'fetch("/api?q=" + q, { signal })').replace("const ac = new AbortController()", "const ac = new AbortController(); ac.abort()"),
      { useSmt: true }
    )
    const abortErr = aborted.findings.find((f) => f.code === "unhandled-abort-error")
    expect(report.findings.some((f) => f.code === "unhandled-abort-error")).toBe(false)
    const sigDrop = report.findings.find((f) => f.code === "abortsignal-not-threaded")

    for (const f of [stale, fin, abortErr, sigDrop]) {
      expect(f).toBeDefined()
      expect(f?.level).toBe("bounded-model-checked")
    }
    expect(stale?.witness).toContain("Request #1 writes setResults after request #2")
    expect(fin?.witness).toContain("peer's in-flight request")
    expect(abortErr?.witness).toContain("rejects with AbortError")
    expect(sigDrop?.witness).toContain("does not receive the active AbortSignal")
  })

  test("proves guarded async handler safe with model-checker receipts", async () => {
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
    const initialized = "const reqIdRef = useRef(0); const inFlightRef = useRef(0);" + clean
    const report = await verifyPromiseGraph(initialized, { useSmt: true })
    expect(report.ok).toBe(true)
    expect(report.proofLevel).toBe("bounded-model-checked")
    expect(report.receipts.length).toBeGreaterThanOrEqual(3)
    expect(report.receipts.every((r) => r.engine === "model-checker" && r.status === "checked")).toBe(true)
    expect(verifyEngineReceipt(report.receipts[0], "deep/concurrency/stale-response-overwrite", ["model-checker"]).ok).toBe(true)
  })
})

describe("bounded concurrency: query-cache", () => {
  test("refutes prefix mismatch, wholesale rollback, and missing cancelQueries with explicit witnesses", async () => {
    const buggy = `
      function ItemsList() {
        const q = useQuery({ queryKey: ["items", { tab: "active", page: 1 }], queryFn: fetchItems })
        const m = useMutation({
          mutationFn: saveItem,
          onMutate: async (item) => {
            await queryClient.cancelQueries({ queryKey: ["items", "active"] })
            const prev = queryClient.getQueryData(["items"])
            queryClient.setQueryData(["items"], (old) => [...old, item])
            return { prev }
          },
          onError: (_err, _item, ctx) => {
            if (ctx?.prev) queryClient.setQueryData(["items"], ctx.prev)
          },
        })
        const mNoCancel = useMutation({
          mutationFn: saveItem,
          onMutate: async (item) => {
            queryClient.setQueryData(["items"], (old) => [...old, item])
          },
        })
        return null
      }
    `
    const report = await verifyQueryCache(buggy, { useSmt: true })
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("bounded-model-checked")

    const prefix = report.findings.find((f) => f.code === "query-prefix-key-mismatch")
    const rollback = report.findings.find((f) => f.code === "optimistic-wholesale-rollback")
    const missingCancel = report.findings.find((f) => f.code === "optimistic-missing-cancel")

    expect(prefix?.level).toBe("static-ir-proved")
    expect(prefix?.witness).toContain('["items", "active"]')
    expect(prefix?.witness).toContain("does not match")

    expect(rollback?.level).toBe("bounded-model-checked")
    expect(rollback?.witness).toContain("Mutation #1 rollback erases committed Mutation #2")

    expect(missingCancel?.level).toBe("bounded-model-checked")
    expect(missingCancel?.witness).toContain("survives the write")
  })

  test("proves prefix coverage, functional rollback, and cancelQueries safe with model-checker receipts", async () => {
    const clean = `
      function ItemsList() {
        const q = useQuery({ queryKey: ["items", { tab: "active", page: 1 }], queryFn: fetchItems })
        const m = useMutation({
          mutationFn: addItem,
          onMutate: async (item) => {
            await queryClient.cancelQueries({ queryKey: ["items", { tab: "active" }] })
            queryClient.setQueryData(["items", { tab: "active", page: 1 }], (old) => [...old, item])
          },
          onError: (_err, vars) => {
            queryClient.setQueryData(["items", { tab: "active", page: 1 }], (old) => old.filter((x) => x.id !== vars.id))
          },
        })
        return null
      }
    `
    const report = await verifyQueryCache(clean, { useSmt: true })
    expect(report.ok).toBe(true)
    expect(report.proofLevel).toBe("bounded-model-checked")
    expect(report.findings).toHaveLength(0)
    expect(report.receipts.length).toBeGreaterThanOrEqual(3)
    expect(report.receipts.every((r) => r.engine === "model-checker" && r.status === "checked")).toBe(true)
  })
})

describe("bounded concurrency: sw-multitab", () => {
  test("refutes IDB tx auto-commit, SW split-brain, missing versionchange, and auth resurrection with explicit witnesses", async () => {
    const buggy = `
      async function save(db, url) {
        const tx = db.transaction("docs", "readwrite")
        const store = tx.objectStore("docs")
        const body = await fetch(url)
        store.put(body)
      }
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
    const report = await verifySwMultitab(buggy, { useSmt: true })
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("bounded-model-checked")

    const tx = report.findings.find((f) => f.code === "idb-tx-auto-commit")
    const sw = report.findings.find((f) => f.code === "sw-split-brain-chunk-skew")
    const vc = report.findings.find((f) => f.code === "idb-missing-versionchange")
    const auth = report.findings.find((f) => f.code === "cross-tab-auth-resurrection")

    for (const f of [tx, sw, vc, auth]) {
      expect(f).toBeDefined()
      expect(f?.level).toBe("bounded-model-checked")
    }
    expect(tx?.witness).toContain("commits during an external wait")
    expect(sw?.witness).toContain("old page relies on deleted cache")
    expect(vc?.witness).toContain("blocks the upgrade requested by tab 2")
    expect(auth?.witness).toContain("recreates cleared key")
  })

  test("proves safe IDB tx, onversionchange close, and session-epoch auth refresh with model-checker receipts", async () => {
    const clean = `
      async function save(db, url) {
        const body = await fetch(url)
        const tx = db.transaction("docs", "readwrite")
        tx.objectStore("docs").put(body)
        await tx.done
      }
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
    const report = await verifySwMultitab(clean, { useSmt: true })
    expect(report.ok).toBe(true)
    expect(report.proofLevel).toBe("bounded-model-checked")
    expect(report.receipts.length).toBeGreaterThanOrEqual(3)
    expect(report.receipts.every((r) => r.engine === "model-checker" && r.status === "checked")).toBe(true)
  })
})

describe("bounded concurrency: event-loop, cache, signal, and fast bail-out", () => {
  test("refutes and proves double-submit and blur-unmounts-click with bounded exploration", async () => {
    const buggy = `
      function Form() {
        const submit = async () => {
          setBusy(true)
          await fetch("/api/order", { method: "POST" })
        }
        return (
          <div>
            <input onBlur={() => setOpen(false)} />
            <li onClick={submit}>Submit</li>
          </div>
        )
      }
    `
    expect((await verifyEventLoop(buggy)).findings.some((f) => f.code === "blur-unmounts-click")).toBe(false)
    const mounted = buggy
      .replace("function Form() {", "function Form() { const [open, setOpen] = useState(true)")
      .replace("<li onClick={submit}>Submit</li>", "{open && <li onClick={submit}>Submit</li>}")
    const rBuggy = await verifyEventLoop(mounted, { useSmt: true })
    expect(rBuggy.proofLevel).toBe("bounded-model-checked")
    expect(rBuggy.findings.find((f) => f.code === "double-submit-before-commit")?.level).toBe("bounded-model-checked")
    expect(rBuggy.findings.find((f) => f.code === "blur-unmounts-click")?.level).toBe("bounded-model-checked")

    const clean = `
      function Form() {
        const submit = async () => {
          flushSync(() => setBusy(true))
          await fetch("/api/order", { method: "POST" })
        }
        return (
          <div>
            <input onBlur={(e) => { if (!e.currentTarget.contains(e.relatedTarget)) setOpen(false) }} />
            <li onClick={submit}>Submit</li>
          </div>
        )
      }
    `
    expect((await verifyEventLoop(clean)).findings[0]?.code).toBe("double-submit-before-commit")
    const checked = clean
      .replace("function Form() {", "function Form() { const [busy, setBusy] = useState(false)")
      .replace("<li onClick={submit}>Submit</li>", "<li onClick={submit} disabled={busy}>Submit</li>")
    const rClean = await verifyEventLoop(checked, { useSmt: true })
    expect(rClean.ok).toBe(true)
    expect(rClean.proofLevel).toBe("bounded-model-checked")
    expect(rClean.receipts.length).toBe(2)
    expect(rClean.receipts.every((r) => r.engine === "model-checker" && r.status === "checked")).toBe(true)
  })

  test("accepts solver options without promoting finite checks and respects interruption", async () => {
    const trivial = `export const add = (a: number, b: number) => a + b\n`
    const rTrivial = await verifyConcurrencyDeep(trivial, { fileName: "math.ts", useSmt: true })
    expect(rTrivial.ok).toBe(true)
    expect(rTrivial.proofLevel).toBe("unverified")
    expect(rTrivial.receipts.filter((r) => r.engine === "smt")).toHaveLength(0)

    const clean = `
      async function load(q: string) {
        const reqId = ++reqIdRef.current
        const res = await fetch("/api?q=" + q)
        if (reqId !== reqIdRef.current) return
        setData(res)
      }
    `
    const cache = createVcCache()
    expect((await verifyConcurrencyDeep(clean, { fileName: "loader.ts" })).incomplete[0]?.code).toBe("deep/concurrency/stale-response-overwrite")
    const bound = "const reqIdRef = useRef(0);" + clean
    const r1 = await verifyConcurrencyDeep(bound, { fileName: "loader.ts", useSmt: true, cache })
    expect(r1.ok).toBe(true)
    expect(r1.proofLevel).toBe("bounded-model-checked")
    expect(cache.size()).toBe(0)
    const r2 = await verifyConcurrencyDeep(bound, { fileName: "loader.ts", useSmt: true, cache })
    expect(r2.proofLevel).toBe("bounded-model-checked")

    const ac = new AbortController()
    ac.abort()
    const rAborted = await verifyConcurrencyDeep(bound, { fileName: "loader.ts", useSmt: true, signal: ac.signal })
    expect(rAborted.proofLevel).toBe("unverified")
  })
})

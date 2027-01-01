// Tests verifying real symbolic 2-request / 2-tab Z3 QF_LIA concurrency lowering, receipts, caching, and abort handling.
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

describe("concurrency Z3 QF_LIA: promise-graph", () => {
  test("refutes unguarded async races with concrete English Z3 witnesses and smt-proved level", async () => {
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
    expect(report.proofLevel).toBe("smt-proved")

    const stale = report.findings.find((f) => f.code === "stale-response-overwrite")
    const fin = report.findings.find((f) => f.code === "premature-finally-loading")
    const abortErr = report.findings.find((f) => f.code === "unhandled-abort-error")
    const sigDrop = report.findings.find((f) => f.code === "abortsignal-not-threaded")

    for (const f of [stale, fin, abortErr, sigDrop]) {
      expect(f).toBeDefined()
      expect(f?.level).toBe("smt-proved")
    }
    expect(stale?.witness).toMatch(/Request #1 \(epoch \d+, started at t=\d+, aborted=\d+\) resolves at t=\d+ after Request #2/)
    expect(fin?.witness).toMatch(/enters finally at t=\d+ while Request #2.*inFlight=1/)
    expect(abortErr?.witness).toMatch(/aborted=1.*enters catch at t=\d+/)
    expect(sigDrop?.witness).toMatch(/without forwarding AbortSignal.*keeps running at t=\d+/)
  })

  test("proves guarded async handler safe with Z3 unsat EngineReceipts", async () => {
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
    const report = await verifyPromiseGraph(clean, { useSmt: true })
    expect(report.ok).toBe(true)
    expect(report.proofLevel).toBe("smt-proved")
    expect(report.receipts.length).toBeGreaterThanOrEqual(3)
    expect(report.receipts.every((r) => r.engine === "smt" && r.status === "unsat")).toBe(true)
    expect(verifyEngineReceipt(report.receipts[0], "screenproof/promise-graph/stale-overwrite", ["smt"]).ok).toBe(true)
  })
})

describe("concurrency Z3 QF_LIA: query-cache", () => {
  test("refutes prefix mismatch, wholesale rollback, and missing cancelQueries with smt-proved witnesses", async () => {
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
    expect(report.proofLevel).toBe("smt-proved")

    const prefix = report.findings.find((f) => f.code === "query-prefix-key-mismatch")
    const rollback = report.findings.find((f) => f.code === "optimistic-wholesale-rollback")
    const missingCancel = report.findings.find((f) => f.code === "optimistic-missing-cancel")

    expect(prefix?.level).toBe("smt-proved")
    expect(prefix?.witness).toContain('["items", "active"]')
    expect(prefix?.witness).toMatch(/GET \(t=\d+\) survives mutation write \(t=\d+\)/)

    expect(rollback?.level).toBe("smt-proved")
    expect(rollback?.witness).toMatch(/Mutation #1 \(epoch \d+, snapshot at t=\d+\).*wholesale rollback at t=\d+/)

    expect(missingCancel?.level).toBe("smt-proved")
    expect(missingCancel?.witness).toMatch(/without cancelQueries/)
  })

  test("proves prefix coverage, functional rollback, and cancelQueries safe with Z3 unsat receipts", async () => {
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
    expect(report.proofLevel).toBe("smt-proved")
    expect(report.findings).toHaveLength(0)
    expect(report.receipts.length).toBeGreaterThanOrEqual(3)
    expect(report.receipts.every((r) => r.engine === "smt" && r.status === "unsat")).toBe(true)
  })
})

describe("concurrency Z3 QF_LIA: sw-multitab", () => {
  test("refutes IDB tx auto-commit, SW split-brain, missing versionchange, and auth resurrection with smt-proved witnesses", async () => {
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
    expect(report.proofLevel).toBe("smt-proved")

    const tx = report.findings.find((f) => f.code === "idb-tx-auto-commit")
    const sw = report.findings.find((f) => f.code === "sw-split-brain-chunk-skew")
    const vc = report.findings.find((f) => f.code === "idb-missing-versionchange")
    const auth = report.findings.find((f) => f.code === "cross-tab-auth-resurrection")

    for (const f of [tx, sw, vc, auth]) {
      expect(f).toBeDefined()
      expect(f?.level).toBe("smt-proved")
    }
    expect(tx?.witness).toMatch(/txAutoCommitted=1/)
    expect(sw?.witness).toMatch(/Tab #\d+.*Tab #\d+ != Tab #\d+.*split-brain 404/)
    expect(vc?.witness).toMatch(/Tab #\d+.*!= Tab #\d+.*upgrade deadlock/)
    expect(auth?.witness).toMatch(/Tab #\d+ \(epoch \d+.*Tab #\d+ \(!= Tab #\d+\).*epoch \d+/)
  })

  test("proves safe IDB tx, onversionchange close, and session-epoch auth refresh via Z3 unsat", async () => {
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
    expect(report.proofLevel).toBe("smt-proved")
    expect(report.receipts.length).toBeGreaterThanOrEqual(3)
    expect(report.receipts.every((r) => r.engine === "smt" && r.status === "unsat")).toBe(true)
  })
})

describe("concurrency Z3 QF_LIA: event-loop, cache, signal, and fast bail-out", () => {
  test("refutes and proves double-submit and blur-unmounts-click via Z3 QF_LIA", async () => {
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
    const rBuggy = await verifyEventLoop(buggy, { useSmt: true })
    expect(rBuggy.proofLevel).toBe("smt-proved")
    expect(rBuggy.findings.find((f) => f.code === "double-submit-before-commit")?.level).toBe("smt-proved")
    expect(rBuggy.findings.find((f) => f.code === "blur-unmounts-click")?.level).toBe("smt-proved")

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
    const rClean = await verifyEventLoop(clean, { useSmt: true })
    expect(rClean.ok).toBe(true)
    expect(rClean.proofLevel).toBe("smt-proved")
    expect(rClean.receipts.length).toBe(2)
    expect(rClean.receipts.every((r) => r.engine === "smt" && r.status === "unsat")).toBe(true)
  })

  test("forwards cache & signal in verifyConcurrencyDeep and skips Z3 on trivial files", async () => {
    const trivial = `export const add = (a: number, b: number) => a + b\n`
    const rTrivial = await verifyConcurrencyDeep(trivial, { fileName: "math.ts", useSmt: true })
    expect(rTrivial.ok).toBe(true)
    expect(rTrivial.proofLevel).not.toBe("smt-proved")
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
    const r1 = await verifyConcurrencyDeep(clean, { fileName: "loader.ts", useSmt: true, cache })
    expect(r1.ok).toBe(true)
    expect(r1.proofLevel).toBe("smt-proved")
    expect(cache.size()).toBeGreaterThan(0)
    const r2 = await verifyConcurrencyDeep(clean, { fileName: "loader.ts", useSmt: true, cache })
    expect(r2.proofLevel).toBe("smt-proved")

    const ac = new AbortController()
    ac.abort()
    const rAborted = await verifyConcurrencyDeep(clean, { fileName: "loader.ts", useSmt: true, signal: ac.signal })
    expect(rAborted.proofLevel).not.toBe("smt-proved")
  })
})

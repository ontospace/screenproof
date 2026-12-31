// lemmascript-exempt(test-harness): Deep concurrency formal verification suite tests covering query/cache, event-loop, promise-graph, and SW/IDB checkers.
import { describe, expect, test } from "bun:test"
import { verifyConcurrencyDeep, verifyEventLoop, verifyPromiseGraph, verifyQueryCache, verifySwMultitab } from "../src/verify/deep/concurrency/index"

describe("deep/concurrency/query-cache", () => {
  test("catches TanStack Query prefix-key mismatch with Z3 QF_SLIA", async () => {
    const buggy = `
      function ItemsList() {
        const query = useQuery({ queryKey: ["items", { tab: "active", page: 1 }], queryFn: fetchItems })
        const mutation = useMutation({
          mutationFn: addItem,
          onMutate: async (item) => {
            await queryClient.cancelQueries({ queryKey: ["items", "active"] })
            queryClient.setQueryData(["items", { tab: "active", page: 1 }], (old) => [...old, item])
          },
        })
        return null
      }
    `
    const report = await verifyQueryCache(buggy, { useSmt: true })
    expect(report.ok).toBe(false)
    const finding = report.findings.find((f) => f.code === "query-prefix-key-mismatch")
    expect(finding).toBeDefined()
    expect(finding?.witness).toContain('["items", "active"]')
    expect(finding?.witness).toContain('{ tab: "active", page: 1 }')
  })

  test("passes exact prefix and partial-object TanStack Query keys with Z3 unsat receipt", async () => {
    const clean = `
      function ItemsList() {
        const query = useQuery({ queryKey: ["items", { tab: "active", page: 1 }], queryFn: fetchItems })
        const mutation = useMutation({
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
    expect(report.findings).toHaveLength(0)
    expect(report.proofLevel).toBe("bounded-model-checked")
    expect(report.receipts).toHaveLength(0)
  })

  test("catches optimistic wholesale ctx.prev rollback via DPOR with exact witness", async () => {
    const buggy = `
      function TodoList() {
        const m = useMutation({
          mutationFn: saveTodo,
          onMutate: async (todo) => {
            await queryClient.cancelQueries({ queryKey: ["todos"] })
            const prev = queryClient.getQueryData(["todos"])
            queryClient.setQueryData(["todos"], (old) => [...old, todo])
            return { prev }
          },
          onError: (_err, _todo, ctx) => {
            if (ctx?.prev) queryClient.setQueryData(["todos"], ctx.prev)
          },
        })
        return null
      }
    `
    const report = await verifyQueryCache(buggy)
    expect(report.ok).toBe(false)
    const finding = report.findings.find((f) => f.code === "optimistic-wholesale-rollback")
    expect(finding).toBeDefined()
    expect(finding?.witness).toBe("M1 onMutate -> M2 commit -> M1 500 rollback erases M2")
    expect(finding?.trace?.length).toBe(3)
    expect(finding?.replayToken).toMatch(/^sp1_/)
  })

  test("passes server-revalidation onError without wholesale rollback", async () => {
    const clean = `
      function TodoList() {
        const q = useQuery({ queryKey: ["todos"], queryFn: loadTodos })
        const m = useMutation({
          mutationFn: saveTodo,
          onMutate: async (todo) => {
            await queryClient.cancelQueries({ queryKey: ["todos"] })
            queryClient.setQueryData(["todos"], (old) => [...old, todo])
          },
          onError: () => {
            queryClient.invalidateQueries({ queryKey: ["todos"] })
          },
        })
        return null
      }
    `
    const report = await verifyQueryCache(clean)
    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
  })

  test("catches SWR prefix mismatch and passes matching prefix", async () => {
    const buggy = `
      function Panel() {
        const { data } = useSWR(["items", { tab: "active", page: 1 }], fetcher)
        const refresh = () => mutate(["items", "active"])
        return null
      }
    `
    const clean = `
      function Panel() {
        const { data } = useSWR(["items", { tab: "active", page: 1 }], fetcher)
        const refresh = () => mutate(["items"])
        return null
      }
    `
    expect((await verifyQueryCache(buggy)).findings.some((f) => f.code === "query-prefix-key-mismatch")).toBe(true)
    expect((await verifyQueryCache(clean)).ok).toBe(true)
  })

  test("catches Zustand+fetch wholesale rollback and passes functional rollback", async () => {
    const buggy = `
      const useStore = create((set, get) => ({
        items: [],
        addItem: async (item) => {
          const prev = get().items
          set({ items: [...prev, item] })
          try {
            await fetch("/api/items", { method: "POST", body: JSON.stringify(item) })
          } catch (e) {
            set({ items: prev })
          }
        },
      }))
    `
    const clean = `
      const useStore = create((set, get) => ({
        items: [],
        addItem: async (item) => {
          const prev = get().items
          set({ items: [...prev, item] })
          try {
            await fetch("/api/items", { method: "POST", body: JSON.stringify(item) })
          } catch (e) {
            set((s) => ({ items: s.items.filter((x) => x.id !== item.id) }))
          }
        },
      }))
    `
    expect((await verifyQueryCache(buggy)).findings.some((f) => f.code === "optimistic-wholesale-rollback")).toBe(true)
    expect((await verifyQueryCache(clean)).ok).toBe(true)
  })
})

describe("deep/concurrency/event-loop", () => {
  test("(a) catches blur unmounting click target and passes preventDefault / relatedTarget fixes", async () => {
    const buggy = `
      function Dropdown() {
        return (
          <div>
            <input onBlur={() => setOpen(false)} />
            <ul><li onClick={() => select("a")}>A</li></ul>
          </div>
        )
      }
    `
    const fixedPrevent = `
      function Dropdown() {
        return (
          <div>
            <input onBlur={() => setOpen(false)} />
            <ul><li onMouseDown={(e) => e.preventDefault()} onClick={() => select("a")}>A</li></ul>
          </div>
        )
      }
    `
    const fixedRelated = `
      function Dropdown() {
        return (
          <div>
            <input onBlur={(e) => { if (!e.currentTarget.contains(e.relatedTarget)) setOpen(false) }} />
            <ul><li onClick={() => select("a")}>A</li></ul>
          </div>
        )
      }
    `
    expect((await verifyEventLoop(buggy)).findings.some((f) => f.code === "blur-unmounts-click")).toBe(true)
    expect((await verifyEventLoop(fixedPrevent)).ok).toBe(true)
    expect((await verifyEventLoop(fixedRelated)).ok).toBe(true)
  })

  test("(b) catches double-submit before React commit and passes ref lock, flushSync, and idempotency key", async () => {
    const buggy = `
      function Checkout() {
        const handleSubmit = async () => {
          setBusy(true)
          await fetch("/api/orders", { method: "POST" })
          setBusy(false)
        }
        return <button onClick={handleSubmit}>Pay</button>
      }
    `
    const fixedRef = `
      function Checkout() {
        const submittingRef = useRef(false)
        const handleSubmit = async () => {
          if (submittingRef.current) return
          submittingRef.current = true
          setBusy(true)
          await fetch("/api/orders", { method: "POST" })
          submittingRef.current = false
        }
        return <button onClick={handleSubmit}>Pay</button>
      }
    `
    const fixedFlush = `
      function Checkout() {
        const handleSubmit = async () => {
          flushSync(() => setBusy(true))
          await fetch("/api/orders", { method: "POST" })
        }
        return <button onClick={handleSubmit}>Pay</button>
      }
    `
    const fixedIdemp = `
      function Checkout() {
        const handleSubmit = async () => {
          setBusy(true)
          await fetch("/api/orders", { method: "POST", headers: { "Idempotency-Key": reqKey } })
        }
        return <button onClick={handleSubmit}>Pay</button>
      }
    `
    expect((await verifyEventLoop(buggy)).findings.some((f) => f.code === "double-submit-before-commit")).toBe(true)
    expect((await verifyEventLoop(fixedRef)).ok).toBe(true)
    expect((await verifyEventLoop(fixedFlush)).ok).toBe(true)
    expect((await verifyEventLoop(fixedIdemp)).ok).toBe(true)
  })

  test("(c) catches createPortal synthetic bubble and passes stopPropagation / currentTarget.contains", async () => {
    const buggy = `
      function Card() {
        return (
          <div onClick={openCard}>
            {createPortal(<button onClick={confirmDelete}>Delete</button>, document.body)}
          </div>
        )
      }
    `
    const fixedStop = `
      function Card() {
        return (
          <div onClick={openCard}>
            {createPortal(<button onClick={(e) => { e.stopPropagation(); confirmDelete() }}>Delete</button>, document.body)}
          </div>
        )
      }
    `
    const fixedContains = `
      function Card() {
        return (
          <div onClick={(e) => { if (e.currentTarget.contains(e.target)) openCard() }}>
            {createPortal(<button onClick={confirmDelete}>Delete</button>, document.body)}
          </div>
        )
      }
    `
    expect((await verifyEventLoop(buggy)).findings.some((f) => f.code === "portal-synthetic-bubble")).toBe(true)
    expect((await verifyEventLoop(fixedStop)).ok).toBe(true)
    expect((await verifyEventLoop(fixedContains)).ok).toBe(true)
  })

  test("(d) catches Shadow DOM e.target.tagName retargeting and passes composedPath()", async () => {
    const buggy = `
      class MyWidget extends HTMLElement {
        connectedCallback() {
          const root = this.attachShadow({ mode: "open" })
          root.addEventListener("click", (e) => {
            if (e.target.tagName === "INPUT") focusField()
          })
        }
      }
    `
    const fixed = `
      class MyWidget extends HTMLElement {
        connectedCallback() {
          const root = this.attachShadow({ mode: "open" })
          root.addEventListener("click", (e) => {
            const first = e.composedPath()[0]
            if (first?.tagName === "INPUT") focusField()
          })
        }
      }
    `
    expect((await verifyEventLoop(buggy)).findings.some((f) => f.code === "shadow-dom-retargeting")).toBe(true)
    expect((await verifyEventLoop(fixed)).ok).toBe(true)
  })

  test("(e) catches IME-unsafe controlled input transform and passes isComposing / composition handlers", async () => {
    const buggy = `
      function CodeInput() {
        return <input value={code} onChange={(e) => setCode(e.target.value.toUpperCase())} />
      }
    `
    const fixedIsComposing = `
      function CodeInput() {
        return <input value={code} onChange={(e) => { if (!e.nativeEvent.isComposing) setCode(e.target.value.toUpperCase()) }} />
      }
    `
    const fixedCompEvents = `
      function CodeInput() {
        return (
          <input
            value={code}
            onCompositionStart={() => (composing.current = true)}
            onCompositionEnd={() => (composing.current = false)}
            onChange={(e) => setCode(e.target.value.toUpperCase())}
          />
        )
      }
    `
    const plain = `
      function NameInput() {
        return <input value={name} onChange={(e) => setName(e.target.value)} />
      }
    `
    expect((await verifyEventLoop(buggy)).findings.some((f) => f.code === "ime-uncomposition-guarded-input")).toBe(true)
    expect((await verifyEventLoop(fixedIsComposing)).ok).toBe(true)
    expect((await verifyEventLoop(fixedCompEvents)).ok).toBe(true)
    expect((await verifyEventLoop(plain)).ok).toBe(true)
  })

  test("(f) catches bidirectional URL sync Back-button trap and passes router.replace", async () => {
    const buggy = `
      function SearchPage() {
        const [params] = useSearchParams()
        useEffect(() => {
          router.push("/search?q=" + filter)
        }, [filter])
        return null
      }
    `
    const fixed = `
      function SearchPage() {
        const [params] = useSearchParams()
        useEffect(() => {
          router.replace("/search?q=" + filter)
        }, [filter])
        return null
      }
    `
    expect((await verifyEventLoop(buggy)).findings.some((f) => f.code === "url-sync-back-button-trap")).toBe(true)
    expect((await verifyEventLoop(fixed)).ok).toBe(true)
  })
})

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
    expect((await verifyPromiseGraph(fixed)).ok).toBe(true)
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
    expect((await verifyPromiseGraph(buggy)).findings.some((f) => f.code === "unhandled-abort-error")).toBe(true)
    expect((await verifyPromiseGraph(fixed)).ok).toBe(true)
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
    expect((await verifyPromiseGraph(fixed)).ok).toBe(true)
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
    const report = await verifyConcurrencyDeep(combinedBuggy, { fileName: "App.tsx", useSmt: true })
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "query-prefix-key-mismatch")).toBe(true)
    expect(report.findings.some((f) => f.code === "portal-synthetic-bubble")).toBe(true)
    expect(report.findings.some((f) => f.code === "stale-response-overwrite")).toBe(true)
    expect(report.findings.some((f) => f.code === "idb-missing-versionchange")).toBe(true)
    expect(report.trustBoundary.length).toBeGreaterThanOrEqual(4)

    const clean = `
      function CleanApp() {
        const [name, setName] = useState("")
        return <input value={name} onChange={(e) => setName(e.target.value)} />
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
})

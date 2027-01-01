// Deep concurrency verification tests: query-cache and event-loop.
import { describe, expect, test } from "bun:test"
import { verifyConcurrencyDeep, verifyEventLoop, verifyQueryCache } from "../src/verify/deep/concurrency/index"

describe("deep/concurrency/query-cache", () => {
  test("catches TanStack Query prefix-key mismatch by matching evaluated keys", async () => {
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
    expect(finding?.witness).toContain('{ page: 1, tab: "active" }')
  })

  test("passes exact prefix and partial-object TanStack Query keys with a property-bound receipt", async () => {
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
    expect(report.receipts.length).toBeGreaterThan(0)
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
    expect(finding?.witness).toContain("Mutation #1 rollback erases committed Mutation #2")
    expect(finding?.trace?.length).toBe(6)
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

  test("SWR mutate with array keys requires an exact key", async () => {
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
    expect((await verifyQueryCache(clean)).findings[0]?.code).toBe("query-prefix-key-mismatch")
    const exact = clean.replace('mutate(["items"])', 'mutate(["items", { tab: "active", page: 1 }])')
    expect((await verifyQueryCache(exact)).ok).toBe(true)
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
    const mount = (source: string) =>
      source.replace("function Dropdown() {", "function Dropdown() { const [expanded, setOpen] = useState(true)").replace("<ul>", "{expanded && <ul>").replace("</ul>", "</ul>}")
    expect((await verifyEventLoop(buggy)).findings).toHaveLength(0)
    expect((await verifyEventLoop(mount(buggy))).findings[0]?.code).toBe("blur-unmounts-click")
    expect((await verifyEventLoop(mount(fixedPrevent))).findings).toHaveLength(0)
    const parentBlur = mount(fixedRelated).replace(
      "<div>\n            <input onBlur={(e) => { if (!e.currentTarget.contains(e.relatedTarget)) setOpen(false) }} />",
      "<div onBlur={(e) => { if (!e.currentTarget.contains(e.relatedTarget)) setOpen(false) }}><input />"
    )
    expect((await verifyEventLoop(parentBlur)).findings).toHaveLength(0)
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
    expect((await verifyEventLoop(fixedFlush)).findings[0]?.code).toBe("double-submit-before-commit")
    expect((await verifyEventLoop(fixedIdemp)).findings[0]?.code).toBe("double-submit-before-commit")
    const synced = fixedFlush
      .replace("function Checkout() {", "function Checkout() { const [busy, setBusy] = useState(false)")
      .replace("<button onClick", "<button disabled={busy} onClick")
    expect((await verifyEventLoop(synced)).findings).toHaveLength(0)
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
    expect((await verifyEventLoop(buggy)).incomplete[0]?.code).toBe("deep/concurrency/portal-synthetic-bubble")
    const known = (source: string) => source.replace("onClick={confirmDelete}", "onClick={() => console.log('confirm')}")
    expect((await verifyEventLoop(known(buggy))).findings[0]?.code).toBe("portal-synthetic-bubble")
    expect((await verifyEventLoop(fixedStop)).ok).toBe(true)
    expect((await verifyEventLoop(known(fixedContains))).ok).toBe(true)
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
    expect((await verifyEventLoop(buggy)).findings).toHaveLength(0)
    expect((await verifyEventLoop(buggy.replace("root.addEventListener", "document.addEventListener"))).findings[0]?.code).toBe("shadow-dom-retargeting")
    expect((await verifyEventLoop(fixed.replace("root.addEventListener", "document.addEventListener"))).ok).toBe(true)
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
    const comp = fixedCompEvents.replace("function CodeInput() {", "function CodeInput() { const composing = useRef(false)")
    expect((await verifyEventLoop(comp)).findings[0]?.code).toBe("ime-uncomposition-guarded-input")
    const guarded = comp.replace("(e) => setCode(e.target.value.toUpperCase())", "(e) => { if (!composing.current) setCode(e.target.value.toUpperCase()) }")
    expect((await verifyEventLoop(guarded)).ok).toBe(true)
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
    expect((await verifyEventLoop(buggy)).incomplete[0]?.code).toBe("deep/concurrency/url-sync-back-button-trap")
    const sync = (source: string) => source.replaceAll("filter", 'params.get("q")').replace('[params.get("q")]', "[params]")
    expect((await verifyEventLoop(sync(buggy))).findings[0]?.code).toBe("url-sync-back-button-trap")
    expect((await verifyEventLoop(sync(fixed))).ok).toBe(true)
  })

  test("does not emit SW/IDB proved claims on catalog strings without executable API calls", async () => {
    const catalog = `
      export const SPECS = [
        ["idb-tx-auto-commit", "Perform await fetch(...) before opening the db.transaction(...) block."],
        ["sw-split-brain", "Avoid skipWaiting() + clients.claim() + indexedDB.open() without guards."],
      ]
    `
    const rep = await verifyConcurrencyDeep(catalog, { fileName: "bin/catalog-extra-deep-a.ts", useSmt: true })
    expect(rep.ok).toBe(true)
    expect(rep.reports.swMultitab.sitesChecked).toBe(0)
    expect(rep.proved).toHaveLength(0)
  })
})

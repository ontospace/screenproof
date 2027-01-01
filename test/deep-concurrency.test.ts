// Deep concurrency verification tests: query-cache and event-loop.
import { describe, expect, test } from "bun:test"
import { verifyEventLoop, verifyQueryCache } from "../src/verify/deep/concurrency/index"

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
    expect(report.proofLevel).toBe("smt-proved")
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

import { describe, expect, test } from "bun:test"
import { verifyConcurrencyDeep, verifyEventLoop, verifyPromiseGraph, verifyQueryCache, verifySwMultitab } from "../src/verify/deep/concurrency/index"

describe("concurrency obligations execute the relevant path", () => {
  test("request comparisons use the captured value and its actual mutable source", async () => {
    const program = (guard: string, value = "generation") => `
      const ${value} = { current: 0 }
      async function load() {
        const saved = ++${value}.current
        const payload = await fetch("/sample")
        ${guard}
        setResults(payload)
      }
    `
    const stale = "stale-response-overwrite"
    const good = await verifyPromiseGraph(program("if (saved !== epoch.current) return", "epoch"))
    expect(good.incomplete).toEqual([])
    expect(good.proved.find((claim) => claim.property.endsWith(stale))?.level).toBe("bounded-model-checked")
    const bad = await verifyPromiseGraph(program("if (saved !== generation.current) console.log(saved)"))
    const refutation = bad.findings.find((f) => f.code === stale)
    expect(refutation?.level).toBe("bounded-model-checked")
    expect(refutation?.trace?.map((step) => step.id)).toEqual(["0:start", "1:start", "1:0", "0:0"])
    expect(refutation?.replayToken).toMatch(/^sp1_/)
    let generation = 0
    let displayed = 0
    const load = async (completion: Promise<number>) => {
      const saved = ++generation
      const payload = await completion
      if (saved !== generation) void saved
      displayed = payload
    }
    const old = Promise.withResolvers<number>()
    const fresh = Promise.withResolvers<number>()
    const oldCall = load(old.promise)
    const freshCall = load(fresh.promise)
    fresh.resolve(2)
    await freshCall
    old.resolve(1)
    await oldCall
    expect(displayed).toBe(1)
  })

  test("a reachable lock and actual AbortSignal argument determine outcomes across aliases", async () => {
    const input = (forwarded: string, errorGuard: string) => `
      const request = fetch
      const launch = (cancel) => request("/sample", { signal: ${forwarded} })
      async function load(cancel: AbortSignal) {
        const alternate = new AbortController()
        try { return await launch(cancel) }
        catch (err) { ${errorGuard}; setError(err) }
      }
    `
    const safe = await verifyPromiseGraph(input("cancel", 'if (err.name === "AbortError") return'))
    expect(safe.findings).toEqual([])
    expect(safe.incomplete).toEqual([])
    expect(safe.proved.map((p) => p.property)).toContain("deep/concurrency/unhandled-abort-error")
    const unhandled = await verifyPromiseGraph(input("cancel", 'if (err.name === "AbortError") console.log(err)'))
    expect(unhandled.findings.find((f) => f.code === "unhandled-abort-error")?.witness).toContain("Caller aborts")
    const drops = await verifyPromiseGraph(input("undefined", 'if (err.name === "AbortError") return'))
    expect(drops.findings.find((f) => f.code === "abortsignal-not-threaded")?.witness).toContain("does not receive")
  })

  test("finally runs on the actual completion path and reads the shared count", async () => {
    const input = (guard: string) => `
      let outstanding = 0
      async function load() {
        outstanding += 1
        setLoading(true)
        try { await fetch("/data") }
        finally {
          outstanding -= 1
          ${guard}
        }
      }
    `
    const fixed = await verifyPromiseGraph(input("if (outstanding === 0) setLoading(false)"))
    expect(fixed.proved.map((p) => p.property)).toContain("deep/concurrency/premature-finally-loading")
    const broken = await verifyPromiseGraph(input("if (outstanding >= 0) setLoading(false)"))
    expect(broken.findings.find((f) => f.code === "premature-finally-loading")?.witness).toContain("peer's in-flight")
  })

  test("key factories and effective cancellation are checked with distinct exact and partial key semantics", async () => {
    const code = (guard: string, exact: boolean, rollback: string) => `
      import { useQuery as lookup, useMutation as change, useQueryClient as access } from "@tanstack/react-query"
      const cache = access()
      const keys = (page) => ["items", { page, type: "open" }]
      const target = keys(1)
      lookup({ queryKey: target })
      change({
        onMutate: async (item) => {
          ${guard} await cache.cancelQueries({ queryKey: ["items", { type: "open" }], exact: ${exact} })
          const before = cache.getQueryData(target)
          cache.setQueryData(target, rows => [...rows, item])
          return { before }
        },
        onError: (_, item, context) => {
          ${rollback}
        },
      })
    `
    const good = await verifyQueryCache(code("", false, "cache.setQueryData(target, items => items.filter(x => x.id !== item.id))"))
    expect(good.findings).toEqual([])
    expect(good.incomplete).toEqual([])
    expect(good.proved.map((p) => p.property)).toEqual(
      expect.arrayContaining(["deep/concurrency/query-prefix-key-mismatch", "deep/concurrency/optimistic-wholesale-rollback", "deep/concurrency/optimistic-missing-cancel"])
    )
    const bad = await verifyQueryCache(code("if (false)", true, "const c = context; cache.setQueryData(target, c.before)"))
    expect(bad.findings.map((f) => f.code)).toContain("optimistic-wholesale-rollback")
    expect(bad.findings.find((f) => f.code === "optimistic-missing-cancel")?.witness).toContain("survives the write")
    const exact = await verifyQueryCache(code("", true, "cache.setQueryData(target, items => items.filter(x => x.id !== item.id))"))
    expect(exact.findings.find((f) => f.code === "query-prefix-key-mismatch")?.witness).toContain("exact key")
  })

  test("browser ordering changes the actual element, lock and composing state", async () => {
    const source = (pause: string, lock: string, ime: string) => `
      function Form() {
        const [open, publish] = useState(true)
        const [name, write] = useState("")
        const gate = useRef(false)
        const submit = async () => {
          ${lock}
          await fetch("/sample", { method: "POST" })
          gate.current = false
        }
        return <div onBlur={event => { ${pause}; publish(false) }}>
          <input value={name} onChange={event => { ${ime}; write(event.target.value.trim().toUpperCase()) }} />
          {open && <button onClick={submit}>Save</button>}
        </div>
      }
    `
    const unsafe = await verifyEventLoop(source("void event.relatedTarget", "gate.current = true", "void event.nativeEvent.isComposing"))
    expect(unsafe.findings.map((f) => f.code)).toEqual(expect.arrayContaining(["blur-unmounts-click", "double-submit-before-commit", "ime-uncomposition-guarded-input"]))
    const safe = await verifyEventLoop(
      source("if (event.currentTarget.contains(event.relatedTarget)) return", "if (gate.current) return; gate.current = true", "if (event.nativeEvent.isComposing) return")
    )
    expect(safe.incomplete).toEqual([])
    expect(safe.findings).toEqual([])
    for (const code of ["blur-unmounts-click", "double-submit-before-commit", "ime-uncomposition-guarded-input"]) {
      expect(safe.proved.map((p) => p.property)).toContain(`deep/concurrency/${code}`)
    }
  })

  test("portal and composed listeners use receiver identity and propagation order", async () => {
    const portal = (stop: string) => `
      import { createPortal as teleport } from "react-dom"
      function Page() {
        const [open, update] = useState(false)
        return <main onClick={() => update(true)}>
          {teleport(<button onClick={click => { ${stop} }}>P</button>, document.body)}
        </main>
      }
    `
    expect((await verifyEventLoop(portal("if (false) click.stopPropagation()"))).findings[0]?.code).toBe("portal-synthetic-bubble")
    expect((await verifyEventLoop(portal("const e = click; e.stopPropagation()"))).proved[0]?.property).toBe("deep/concurrency/portal-synthetic-bubble")
    const shadow = (scope: string, read: string) => `
      const shadow = host.attachShadow({ mode: "open" })
      ${scope}.addEventListener("click", function receive(details) {
        const target = ${read}
        console.log(target.tagName)
      })
    `
    expect((await verifyEventLoop(shadow("document", "details.target"))).findings[0]?.code).toBe("shadow-dom-retargeting")
    expect((await verifyEventLoop(shadow("shadow", "details.target"))).findings).toEqual([])
    expect((await verifyEventLoop(shadow("document", "details.composedPath()[0]"))).proved[0]?.property).toBe("deep/concurrency/shadow-dom-retargeting")
  })

  test("Back reruns an effect only when its URL-derived input changes", async () => {
    const code = (action: string, deps: string) => `
      function Page() {
        const [parts] = useSearchParams()
        useEffect(() => { router.${action}("/search?page=" + parts.get("page")) }, ${deps})
      }
    `
    const trap = await verifyEventLoop(code("push", "[parts]"))
    expect(trap.findings[0]?.witness).toContain("after Back dispatch")
    const replace = await verifyEventLoop(code("replace", "[parts]"))
    expect(replace.proved[0]?.property).toBe("deep/concurrency/url-sync-back-button-trap")
    expect((await verifyEventLoop(code("push", "[]"))).findings).toEqual([])
  })

  test("IDB lifetime follows real await order, and the handler must close the same connection", async () => {
    const tx = (timing: string) => `
      async function update(storage: IDBDatabase) {
        const lease = storage.transaction("records", "readwrite")
        const store = lease.objectStore("records")
        const again = store
        ${timing}
        again.put({ id: 1 })
      }
    `
    expect((await verifySwMultitab(tx('await fetch("/wait")'))).findings[0]?.witness).toContain("commits during an external wait")
    expect((await verifySwMultitab(tx("await Promise.resolve(1)"))).proved[0]?.property).toBe("deep/concurrency/idb-tx-auto-commit")
    const db = (close: string) => `
      const storage = globalThis.indexedDB
      const connection = storage.open("docs", 1)
      connection.addEventListener("success", event => {
        const live = event.target.result
        const alias = live
        alias.addEventListener("versionchange", () => { ${close} })
      })
    `
    expect((await verifySwMultitab(db("if (false) alias.close()"))).findings[0]?.code).toBe("idb-missing-versionchange")
    expect((await verifySwMultitab(db("alias.close()"))).proved[0]?.property).toBe("deep/concurrency/idb-missing-versionchange")
  })

  test("an actual cache deletion and logout mutation change the second context", async () => {
    const sw = (guard: string) => `
      const watch = self
      const old = "assets-previous"
      watch.addEventListener("install", evt => evt.waitUntil(watch.skipWaiting()))
      watch.addEventListener("activate", async evt => {
        evt.waitUntil(watch.clients.claim())
        if (${guard}) await caches.delete(old)
      })
    `
    expect((await verifySwMultitab(sw("true"))).findings[0]?.witness).toContain("assets-previous")
    expect((await verifySwMultitab(sw("false"))).findings).toEqual([])
    const auth = (guard: string) => `
      let generation = 0
      const area = localStorage
      const bus = new BroadcastChannel("session")
      bus.onmessage = msg => { if (msg.data.type === "logout") { generation += 1; area.removeItem("token") } }
      async function refresh() {
        const seen = generation
        const res = await fetch("/refresh")
        ${guard}
        area.setItem("token", res.token)
      }
    `
    expect((await verifySwMultitab(auth("if (seen === generation) console.log(seen)"))).findings[0]?.code).toBe("cross-tab-auth-resurrection")
    expect((await verifySwMultitab(auth("if (seen !== generation) return"))).proved[0]?.property).toBe("deep/concurrency/cross-tab-auth-resurrection")
  })

  test("records unsupported and interrupted obligations even when sibling proofs succeed", async () => {
    const source = `
      import { useQuery } from "@tanstack/react-query"
      useQuery({ queryKey: ["feed", 1] })
      queryClient.invalidateQueries({ queryKey: ["feed"] })
      async function load() {
        const data = await fetch("/load")
        if (remoteGuard()) return
        setData(data)
      }
    `
    const mixed = await verifyConcurrencyDeep(source, { fileName: "evidence.ts" })
    expect(mixed.ok).toBe(false)
    expect(mixed.proofLevel).toBe("unverified")
    expect(mixed.incomplete).toContainEqual(expect.objectContaining({ code: "deep/concurrency/stale-response-overwrite", level: "unverified" }))
    expect(mixed.proved.map((p) => p.property)).toContain("deep/concurrency/query-prefix-key-mismatch")
    const controller = new AbortController()
    controller.abort()
    const cancelled = await verifyConcurrencyDeep(source, { fileName: "evidence.ts", useSmt: true, signal: controller.signal })
    expect(cancelled.proved).toEqual([])
    expect(cancelled.incomplete.map((f) => f.code)).toContain("deep/concurrency/query-prefix-key-mismatch")
  })
})

test("returned and detached promise chains preserve callback ordering and stale-overwrite detection", async () => {
  const query = (variant: "bad" | "guarded" | "detached" | "detached-guarded") => `
    let revision = 0
    function load() {
      const id = ++revision
      ${variant.startsWith("detached") ? "" : "return"} fetch("/entries").then(next => {
        ${variant.endsWith("guarded") ? "if (id !== revision) return" : ""}
        setEntries(next)
      })
    }
  `
  const bad = await verifyPromiseGraph(query("bad"))
  expect(bad.findings.find((f) => f.code === "stale-response-overwrite")?.trace?.length).toBe(4)
  const good = await verifyPromiseGraph(query("guarded"))
  expect(good.proved[0]?.property).toBe("deep/concurrency/stale-response-overwrite")
  const detached = await verifyPromiseGraph(query("detached"))
  expect(detached.proved).toEqual([])
  expect(detached.findings).toContainEqual(expect.objectContaining({ code: "stale-response-overwrite", severity: "error", level: "bounded-model-checked" }))
  expect(detached.findings.find((f) => f.code === "stale-response-overwrite")?.trace?.length).toBe(6)
  const detachedGuarded = await verifyPromiseGraph(query("detached-guarded"))
  expect(detachedGuarded.findings).toEqual([])
  expect(detachedGuarded.proved[0]?.property).toBe("deep/concurrency/stale-response-overwrite")
})

test("enumerates both inputs of a boolean guard and both invocation choices", async () => {
  const code = (guard: string) => `
    let sequence = 0
    async function refresh(urgent: boolean) {
      const captured = ++sequence
      const result = await fetch("/small")
      if (${guard}) return
      setResults(result)
    }
  `
  const good = await verifyPromiseGraph(code("captured !== sequence || urgent"))
  expect(good.incomplete).toEqual([])
  expect(good.proved[0]?.property).toBe("deep/concurrency/stale-response-overwrite")
  const faulty = await verifyPromiseGraph(code("captured !== sequence && urgent"))
  expect(faulty.findings[0]?.witness).toContain("urgent=false")
})

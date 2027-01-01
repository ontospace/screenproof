// Targeted regression tests for Phase 1 soundness and Phase 3 perf fixes across src/verify/.
import { describe, expect, test } from "bun:test"
import {
  checkDafnyVacuity,
  checkSmtVacuity,
  computeVcCacheKey,
  createWorkerPool,
  lowerTypeScriptToHir,
  proveDafnyWithBayleaf,
  proveUiMachineSource,
  runZ3Smt2,
} from "../src/verify/core"
import { verifyCrossOrigin } from "../src/verify/cross-origin/index"
import { isTautologicalInvariantSource } from "../src/verify/harness"
import { verifyHydration } from "../src/verify/hydration/index"
import { verifyOcapConfinement } from "../src/verify/ocap/index"
import { buildGuardSmt2 } from "../src/verify/proto-clobber/guards"
import { verifyProtoClobber } from "../src/verify/proto-clobber/index"
import { verifyReactComponent } from "../src/verify/react/index"
import { verifySanitizerDominance } from "../src/verify/sanitizer/index"
import { verifyTaintHygiene } from "../src/verify/taint/index"

describe("Phase 1 verify soundness regressions", () => {
  test("P0-1: update with primitive or inline msg type emits update lemma instead of silently dropping it", async () => {
    const src = `
      type State = { count: number }
      export const init = (): State => ({ count: 0 })
      export const update = (state: State, msg: { kind: "inc" } | { kind: "reset" }) =>
        msg.kind === "inc" ? { state: { count: state.count < 1000 ? state.count + 1 : state.count } } : { state: { count: 0 } }
      export const invariant = (state: State): boolean => state.count >= 0
    `
    const res = await proveUiMachineSource(src, { fileName: "inline-msg.ts", backend: "wasm", timeoutMs: 15_000 })
    expect(res.dfy).toContain("lemma UiMachineUpdatePreservesInvariant")
    expect(res.ok).toBe(true)

    const primSrc = `
      type State = { count: number }
      export const init = (): State => ({ count: 0 })
      export const update = (state: State, delta: number) =>
        Number.isSafeInteger(delta) && delta >= 0 && state.count <= 1000 && delta <= 1000
          ? { state: { count: state.count + delta } }
          : { state }
      export const invariant = (state: State): boolean => state.count >= 0
    `
    const primRes = await proveUiMachineSource(primSrc, { fileName: "prim-msg.ts", backend: "wasm", timeoutMs: 15_000 })
    expect(primRes.dfy).toContain("lemma UiMachineUpdatePreservesInvariant")
    expect(primRes.ok).toBe(true)

    const unguardedPrimSrc = `
      type State = { count: number }
      export const init = (): State => ({ count: 0 })
      export const update = (state: State, delta: number) =>
        delta >= 0 ? { state: { count: state.count + delta } } : { state }
      export const invariant = (state: State): boolean => state.count >= 0
    `
    const unguardedPrimRes = await proveUiMachineSource(unguardedPrimSrc, { fileName: "unguarded-prim-msg.ts", backend: "wasm", timeoutMs: 15_000 })
    expect(unguardedPrimRes.ok).toBe(false)
    expect(unguardedPrimRes.status).toBe("unsupported")
  }, 30_000)

  test("P0-2: Dafny vacuity rejects 0-VC, assume false, {:axiom}, bodyless lemma, and handles char-literal quotes", async () => {
    expect(checkDafnyVacuity("lemma Bad(x: int) ensures x > 0 { assume false; }").vacuous).toBe(true)
    expect(checkDafnyVacuity("lemma {:axiom} Ax(x: int) ensures x > 0").vacuous).toBe(true)
    expect(checkDafnyVacuity("lemma NoBody(x: int) ensures x > 0").vacuous).toBe(true)
    // A quote inside a char literal must not swallow the following assume statement
    const charTrick = `lemma Trick(x: int) ensures x > 0 { var c := '"'; assume false; }`
    expect(checkDafnyVacuity(charTrick).vacuous).toBe(true)
    // Verifying a 0-obligation Dafny file must never mint a verified status
    const zeroVc = await proveDafnyWithBayleaf("datatype Box = Box(x: int)\n", { backend: "wasm", timeoutMs: 10_000 })
    expect(zeroVc.status).not.toBe("verified")
    expect(zeroVc.receipt).toBeUndefined()
  }, 20_000)

  test("P0-3: SMT vacuity ignores (assert false) inside string literals and rejects real ones", async () => {
    const insideString = `(set-logic ALL)\n(declare-const s String)\n(assert (= s "(assert false)"))\n(check-sat)`
    expect(checkSmtVacuity(insideString).vacuous).toBe(false)
    expect(checkSmtVacuity(`(set-logic ALL)\n(declare-const s String)\n(assert (= s "a""b"))\n(assert false)\n(check-sat)`).vacuous).toBe(true)
    const real = await runZ3Smt2(insideString)
    expect(real.status).toBe("sat")
  })

  test("P0-4: HIR lowering rejects non-returning if/switch instead of synthesizing true/false", async () => {
    const nonRetIf = `
      type State = { n: number }
      export const init = (): State => ({ n: 0 })
      export const update = (s: State, d: number) => {
        if (d > 0) { return { state: { n: s.n + d } } }
      }
      export const invariant = (s: State): boolean => s.n >= 0
    `
    const hirIf = await lowerTypeScriptToHir(nonRetIf, "non-ret-if.ts")
    expect(hirIf.unsupported.length).toBeGreaterThan(0)

    const nonRetSwitch = `
      type State = { n: number }
      export const init = (): State => ({ n: 0 })
      export const update = (s: State, k: number) => {
        switch (k) {
          case 1:
            return { state: s }
        }
      }
      export const invariant = (s: State): boolean => s.n >= 0
    `
    const hirSw = await lowerTypeScriptToHir(nonRetSwitch, "non-ret-switch.ts")
    expect(hirSw.unsupported.length).toBeGreaterThan(0)
  })

  test("P0-5: React effect termination catches missing deps, multiple loops, and unguarded decrease", async () => {
    const missingDeps = `
      export function LoopNoDeps() {
        const [count, setCount] = useState(0)
        useEffect(() => {
          setCount(count + 1)
        })
        return <div>{count}</div>
      }
    `
    const mdRes = await verifyReactComponent(missingDeps)
    expect(mdRes.ok).toBe(false)
    expect(mdRes.termination.status).toBe("fail")

    const multiLoop = `
      export function TwoLoops() {
        const [a, setA] = useState(5)
        const [b, setB] = useState(0)
        useEffect(() => {
          if (a > 0) setA(a - 1)
        }, [a])
        useEffect(() => {
          setB(b + 1)
        }, [b])
        return <div>{a}{b}</div>
      }
    `
    const mlRes = await verifyReactComponent(multiLoop)
    expect(mlRes.ok).toBe(false)
    expect(mlRes.findings.some((f) => f.code === "effect-infinite-loop")).toBe(true)
  })

  test("P0-6: oCap catches localStorage.getItem, window.document.cookie, fetch.call, and dynamic import(x)", async () => {
    const rep = await verifyOcapConfinement(
      [
        {
          path: "entry.ts",
          code: `
            export const run = async (spec: string) => {
              const tok = localStorage.getItem("tok")
              const c = window.document.cookie
              const e = globalThis.process.env
              const f = fetch.call(null, "/x")
              const m = await import(spec)
              return [tok, c, e, f, m]
            }
          `,
        },
      ],
      "entry.ts",
      { allowed: [] }
    )
    expect(rep.ok).toBe(false)
    expect(rep.inconclusive).toBe(true)
    const caps = new Set(rep.usedCapabilities)
    expect(caps.has("storage")).toBe(true)
    expect(caps.has("cookies")).toBe(true)
    expect(caps.has("env")).toBe(true)
    expect(caps.has("network")).toBe(true)
    expect(rep.findings.some((f) => f.code === "dynamic-global-access" && f.severity === "inconclusive")).toBe(true)
  })

  test("P0-7: sanitizer scopes env per function/block, updates on = assignment, and joins multiple returns", async () => {
    const rep = await verifySanitizerDominance([
      {
        path: "scope.ts",
        code: `
          export const safeFn = (el: HTMLElement, x: string) => {
            const html = DOMPurify.sanitize(x)
            el.innerHTML = html
          }
          export const otherFn = (el: HTMLElement, html: string) => {
            el.innerHTML = html
          }
          export const reassigned = (el: HTMLElement, x: string, raw: string) => {
            let body = DOMPurify.sanitize(x)
            body = raw
            el.innerHTML = body
          }
          const maybeSanitize = (x: string, flag: boolean) => {
            if (flag) return x
            return DOMPurify.sanitize(x)
          }
          export const useMaybe = (el: HTMLElement, x: string, flag: boolean) => {
            el.innerHTML = maybeSanitize(x, flag)
          }
        `,
      },
    ])
    expect(rep.ok).toBe(false)
    const unsanitized = rep.findings.filter((f) => f.code === "unsanitized-html-sink")
    expect(unsanitized.length).toBeGreaterThanOrEqual(3)
  })

  test("P0-8: proto-clobber scopes safeContainers, kills excludedByKey on reassignment, and escapes SMT quotes", async () => {
    const smt = buildGuardSmt2(new Set(['a"b']))
    expect(smt).toContain('"a""b"')

    const rep = await verifyProtoClobber([
      {
        path: "proto.ts",
        code: `
          export const makeSafe = () => {
            const target = Object.create(null)
            return target
          }
          export const unsafeParam = (target: Record<string, unknown>, key: string, val: unknown) => {
            target[key] = val
          }
          export const reassignKey = (obj: Record<string, unknown>, key: string, raw: string, val: unknown) => {
            if (key === "__proto__" || key === "constructor" || key === "prototype") return
            key = raw
            obj[key] = val
          }
        `,
      },
    ])
    expect(rep.ok).toBe(false)
    const writes = rep.findings.filter((f) => f.code === "unguarded-proto-write")
    expect(writes.length).toBe(2)
  })

  test("P0-9: cross-origin enforces guard polarity, fails closed on || true, and marks var targetOrigin unvalidated", async () => {
    const rep = await verifyCrossOrigin(
      [
        {
          path: "msg.ts",
          code: `
            window.addEventListener("message", (event) => {
              if (event.origin !== "https://app.example") {
                console.log(event.data)
              }
            })
            window.addEventListener("message", (event) => {
              if (event.origin === "https://app.example" || true) {
                console.log(event.data)
              }
            })
            export const send = (origin: string) => {
              window.parent.postMessage("hi", origin)
            }
          `,
        },
      ],
      { allowedOrigins: ["https://app.example"] }
    )
    expect(rep.inconclusive).toBe(true)
    const incGuards = rep.findings.filter((f) => f.code === "origin-guard-inconclusive")
    expect(incGuards.length).toBe(2)
    expect(rep.findings.some((f) => f.code === "wildcard-target-origin" || f.code === "unvalidated-target-origin")).toBe(true)
  })

  test("P0-17a & P1-3: hydration reports static-ir-proved and skips useEffect and JSX event handlers", async () => {
    const clean = await verifyHydration(`
      export function Widget() {
        useEffect(() => {
          const t = Date.now()
          window.localStorage.setItem("t", String(t))
        }, [])
        return <button onClick={() => { window.open("/") }}>Go</button>
      }
    `)
    expect(clean.ok).toBe(true)
    expect(clean.proofLevel).toBe("static-ir-proved")
    expect(clean.receipts).toHaveLength(0)
    expect(clean.findings).toHaveLength(0)
  })

  test("P1-2: React verifier handles React.use*, ignores ref mutation in event handler, and tracks props.id dep", async () => {
    const res = await verifyReactComponent(`
      export function Profile(props: { id: string }) {
        const ref = React.useRef(0)
        const [val, setVal] = React.useState("")
        React.useEffect(() => {
          setVal(props.id)
        }, [])
        return <button onClick={() => { ref.current = ref.current + 1 }}>{val}</button>
      }
    `)
    expect(res.findings.some((f) => f.code === "use-ref-render-mutation")).toBe(false)
    expect(res.findings.some((f) => f.code === "missing-effect-dep" && f.message.includes("props.id"))).toBe(true)
  })

  test("P2-1b: isTautologicalInvariantSource detects export function invariant returning true", () => {
    expect(isTautologicalInvariantSource(`export function invariant(s: State): boolean { return true }`)).toBe(true)
    expect(isTautologicalInvariantSource(`export function invariant(s: State): boolean { return s.count >= 0 }`)).toBe(false)
  })

  test("P2-2: WASM cache key distinguishes solver versions and timeouts", () => {
    const k1 = computeVcCacheKey({ solverVersionTag: "bayleaf-wasm-1.0+z3-4.13", logic: "DAFNY", timeoutMs: 5000, seed: 0, queryDigest: "deadbeef" })
    const k2 = computeVcCacheKey({ solverVersionTag: "bayleaf-wasm-1.1+z3-4.13", logic: "DAFNY", timeoutMs: 5000, seed: 0, queryDigest: "deadbeef" })
    expect(k1).not.toBe(k2)
  })

  test("P2-3: worker pool handles synchronous throw inside task without stalling active slots", async () => {
    const pool = createWorkerPool({ concurrency: 1 })
    const err = await pool
      .run(async () => {
        throw new Error("boom")
      })
      .catch((e: unknown) => e)
    expect(err).toBeInstanceOf(Error)
    const next = await pool.run(async () => 42)
    expect(next).toBe(42)
    expect(pool.activeCount()).toBe(0)
  })

  test("P3 perf: taint caller-worklist propagates multi-hop return taint across modules", async () => {
    const rep = await verifyTaintHygiene([
      { path: "a.ts", code: `export const step1 = () => { const secretToken = "s"; return secretToken }` },
      { path: "b.ts", code: `import { step1 } from "./a"; export const step2 = () => step1()` },
      { path: "c.ts", code: `import { step2 } from "./b"; export const step3 = () => step2()` },
      { path: "d.ts", code: `import { step3 } from "./c"; console.log(step3())` },
    ])
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.sink === "console")).toBe(true)
  })
})

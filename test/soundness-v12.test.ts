// lemmascript-exempt(test-harness): Soundness regression tests for v1.2.0 fixes across SMT vacuity, React, sanitizer, hydration, proto-clobber, exact, expo, and timing.
import { describe, expect, test } from "bun:test"
import { compileExactToLinearSpec, parseExactContract } from "../src/exact/index"
import { useExpoScreenproofMachine } from "../src/expo/index"
import { bindUiMachine } from "../src/machine"
import { verifyHydration } from "../src/verify/hydration/index"
import { verifyProtoClobber } from "../src/verify/proto-clobber/index"
import { verifyReactComponent } from "../src/verify/react/index"
import { verifySanitizerDominance } from "../src/verify/sanitizer/index"
import { runZ3Smt2 } from "../src/verify/smt"
import { hasFreeSymbolicTerms } from "../src/verify/vacuity"

describe("v1.2.0 soundness regressions", () => {
  test("SMT vacuity rejects constant-only queries and contradictory preconditions", async () => {
    expect(hasFreeSymbolicTerms("(assert (not (= 1 0)))")).toBe(false)
    expect(hasFreeSymbolicTerms("(declare-const x Int) (assert (> x 0))")).toBe(true)

    const constantRes = await runZ3Smt2("(set-logic QF_LIA)\n(assert (= 1 2))\n(check-sat)", { timeoutMs: 2000 })
    expect(constantRes.status).toBe("unknown")
    expect(constantRes.receipt).toBeUndefined()

    const contraRes = await runZ3Smt2("(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 10))\n(assert (< x 5))\n(assert (not (= x 0)))\n(check-sat)", { timeoutMs: 5000 })
    expect(contraRes.status).toBe("unknown")
    expect(contraRes.receipt).toBeUndefined()
  })

  test("React verifier checks all components, memo/forwardRef, cancel guards, and ref deps", async () => {
    const multi = `
      import { useState, useEffect, useRef, memo } from "react"
      export const First = () => <div>ok</div>
      export const Second = memo(function Second() {
        const [data, setData] = useState("")
        const statusRef = useRef({ ok: true })
        useEffect(() => {
          let cancelled = false
          fetch("/api").then((r) => r.text()).then((d) => {
            if (cancelled) return
            if (statusRef.current.ok) setData(d)
          })
          return () => { cancelled = true }
        }, [])
        return <div>{data}</div>
      })
    `
    const clean = await verifyReactComponent(multi, { fileName: "Multi.tsx", skipSmt: true })
    expect(clean.findings.some((f) => f.code === "async-unmount-race")).toBe(false)

    const inverted = `
      import { useState, useEffect } from "react"
      export function Bad() {
        const [data, setData] = useState("")
        useEffect(() => {
          let cancelled = false
          fetch("/api").then((r) => r.text()).then((d) => {
            if (cancelled) {
              setData(d)
            }
          })
          return () => { cancelled = true }
        }, [])
        return <div>{data}</div>
      }
    `
    const bad = await verifyReactComponent(inverted, { fileName: "Bad.tsx", skipSmt: true })
    expect(bad.findings.some((f) => f.code === "async-unmount-race")).toBe(true)

    const decBy2 = `
      import { useState, useEffect } from "react"
      export function StepDown() {
        const [count, setCount] = useState(10)
        useEffect(() => {
          if (count > 0) setCount(count - 2)
        }, [count])
        return <div>{count}</div>
      }
    `
    const stepRep = await verifyReactComponent(decBy2, { fileName: "StepDown.tsx", skipSmt: false })
    expect(stepRep.findings.some((f) => f.code === "effect-infinite-loop")).toBe(false)
  })

  test("sanitizer catches bare decodeURIComponent mXSS and rejects arbitrary .sanitize()", async () => {
    const bareMxss = `
      import DOMPurify from "dompurify"
      export function Render({ raw }: { raw: string }) {
        const clean = DOMPurify.sanitize(raw)
        const broken = decodeURIComponent(clean)
        return <div dangerouslySetInnerHTML={{ __html: broken }} />
      }
    `
    const res1 = await verifySanitizerDominance([{ path: "Render.tsx", code: bareMxss }])
    expect(res1.ok).toBe(false)

    const fakeSanitizer = `
      const helper = { sanitize: (x: string) => x }
      export function Render({ raw }: { raw: string }) {
        return <div dangerouslySetInnerHTML={{ __html: helper.sanitize(raw) }} />
      }
    `
    const res2 = await verifySanitizerDominance([{ path: "Fake.tsx", code: fakeSanitizer }])
    expect(res2.ok).toBe(false)
  })

  test("hydration accepts pinned Intl.DateTimeFormat timeZone and deterministic new Date(arg)", async () => {
    const code = `
      export function Stamp() {
        const fmt = new Intl.DateTimeFormat("en-US", { dateStyle: "medium", timeZone: "UTC" })
        const d = new Date("2026-01-01T00:00:00Z")
        return <time>{fmt.format(d)}</time>
      }
    `
    const rep = await verifyHydration(code, { fileName: "Stamp.tsx", skipSmt: true })
    expect(rep.findings.filter((f) => f.severity === "error")).toHaveLength(0)
  })

  test("proto-clobber ignores TypedArray writes and fresh local plain object records", async () => {
    const code = `
      export function writeMatrix(dbm: { values: Float64Array }, k: number, items: string[]) {
        dbm.values[k] = 1
        const out: Record<string, string> = {}
        for (const item of items) out[item.toLowerCase()] = item
        return out
      }
    `
    const rep = await verifyProtoClobber([{ path: "matrix.ts", code }], { skipSmt: true })
    expect(rep.findings).toHaveLength(0)
  })

  test("exact parses left-associative subtraction and nested HTML views", () => {
    const source = [
      "contract Calc 0.2",
      "initial idle",
      "state idle [terminal]",
      "layout viewport 320..1440",
      "layout box hdr x=0 y=0 w=100 h=40",
      "layout constraint leftAssoc: 100 - 30 - 20 == 50",
      'view idle <div id="root"><section id="mid"><span id="leaf">ok</span></section></div>',
    ].join("\n")
    const parsed = parseExactContract(source)
    expect(parsed.diagnostics).toHaveLength(0)
    const spec = compileExactToLinearSpec(parsed.contract)
    expect(spec.constraints.length).toBeGreaterThanOrEqual(1)
    const rootView = parsed.contract.views["idle"]
    expect(rootView?.children?.length).toBe(1)
    expect(rootView?.children?.[0]?.children?.length).toBe(1)
  })

  test("useExpoScreenproofMachine calls hooks unconditionally even when AppState toggles", () => {
    const machine = bindUiMachine({
      init: () => ({ n: 0 }),
      update: (s: { n: number }, msg: { type: "inc" }) => ({ state: msg.type === "inc" ? { n: s.n + 1 } : s }),
    })
    let effectCalls = 0
    const hooks = {
      useRef: <T>(v: T) => ({ current: v }),
      useSyncExternalStore: <T>(_sub: (onStoreChange: () => void) => () => void, snap: () => T) => snap(),
      useEffect: () => {
        effectCalls += 1
      },
    }
    const r1 = useExpoScreenproofMachine(machine, { hooks, appState: undefined })
    const r2 = useExpoScreenproofMachine(machine, {
      hooks,
      appState: { currentState: "active", addEventListener: () => ({ remove: () => {} }) },
    })
    expect(r1.state.n).toBe(0)
    expect(r2.state.n).toBe(0)
    expect(effectCalls).toBe(2)
  })
})

// React-adjacent verification tests: SignalProof (P29), LensMigrateProof (P31), and RenderCostProof (P32).
import { describe, expect, test } from "bun:test"
import { verifyStorageLensMigration } from "../src/verify/lens/index"
import { verifyReactComponent } from "../src/verify/react/index"
import { verifyRenderCostBudget, verifyRenderCostSource } from "../src/verify/render-cost/index"
import { verifySignalSource } from "../src/verify/signals/index"

describe("P29 SignalProof TS extractor", () => {
  test("detects diamond glitch under push-naive and passes under epoch scheduler", async () => {
    const solidDiamond = `
      const [a, setA] = createSignal(1)
      const b = createMemo(() => a() * 2)
      const c = createMemo(() => a() + 1)
      const sum = createMemo(() => b() + c())
      function bump() {
        setA(2)
      }
    `
    const naiveRes = await verifySignalSource(solidDiamond, { scheduler: "push-naive" })
    expect(naiveRes.report.ok).toBe(false)
    expect(naiveRes.report.diamonds.length).toBeGreaterThan(0)
    expect(naiveRes.report.findings.some((f) => f.code === "diamond-glitch-risk")).toBe(true)
    expect(naiveRes.report.findings.some((f) => f.code === "diamond-glitch-witness")).toBe(true)

    const epochRes = await verifySignalSource(solidDiamond, { scheduler: "push-pull-epoch" })
    expect(epochRes.report.ok).toBe(true)
  })

  test("catches unbatched multi-signal invariant violations", async () => {
    const unbatched = `
      const [minVal, setMin] = createSignal(0)
      const [maxVal, setMax] = createSignal(10)
      function widenBad() {
        setMin(20)
        setMax(30)
      }
    `
    const res = await verifySignalSource(unbatched, {
      scheduler: "push-pull-epoch",
      invariants: [
        {
          id: "min-le-max",
          signals: ["minVal", "maxVal"],
          predicate: (v) => Number(v.minVal) <= Number(v.maxVal),
        },
      ],
    })
    expect(res.report.ok).toBe(false)
    expect(res.report.findings.some((f) => f.code === "unbatched-invariant-violation")).toBe(true)
  })
})

describe("P31 LensMigrateProof verification", () => {
  test("proves valid bidirectional storage migration and refutes broken one", async () => {
    const validSrc = `
      export type V1 = { count: number; flag: boolean }
      export type V2 = { total: number; enabled: boolean }
      export const up = (s: V1): V2 => ({ total: s.count + 1, enabled: s.flag })
      export const down = (v: V2): V1 => ({ count: v.total - 1, flag: v.enabled })
    `
    const validRes = await verifyStorageLensMigration({
      name: "counter_v1_v2",
      storageKind: "localStorage",
      source: validSrc,
    })
    expect(validRes.ok).toBe(true)
    expect(validRes.backendUsed).toBe("bayleaf")
    expect(validRes.receipts.length).toBeGreaterThan(0)

    const brokenSrc = `
      export type V1 = { count: number }
      export type V2 = { total: number }
      export const up = (s: V1): V2 => ({ total: s.count + 1 })
      export const down = (v: V2): V1 => ({ count: v.total })
    `
    const brokenRes = await verifyStorageLensMigration({
      name: "broken_counter_v1_v2",
      storageKind: "IndexedDB",
      source: brokenSrc,
    })
    expect(brokenRes.ok).toBe(false)
    expect(brokenRes.findings.length).toBeGreaterThan(0)
  }, 30_000)

  test("falls back to EditLens property checks when migration uses unsupported syntax", async () => {
    const unsupportedSrc = `
      export type V1 = { items: string }
      export type V2 = { items: string }
      export const up = (s: V1): V2 => { try { return { items: s.items } } catch { return { items: "" } } }
      export const down = (v: V2): V1 => ({ items: v.items })
    `
    const res = await verifyStorageLensMigration({
      name: "fallback_lens",
      storageKind: "localStorage",
      source: unsupportedSrc,
      runtimeUp: (s: { items: string }) => ({ items: s.items }),
      runtimeDown: (v: { items: string }) => ({ items: v.items }),
      sampleV1: [{ items: "a" }],
      sampleV2: [{ items: "b" }],
    })
    expect(res.ok).toBe(true)
    expect(res.backendUsed).toBe("property-fallback")
    expect(res.proofLevel).toBe("property-checked")
  })
})

describe("P32 RenderCostProof verification", () => {
  test("proves virtualized QF_LRA DOM budget and refutes unvirtualized blowup", async () => {
    const virt = await verifyRenderCostBudget({
      name: "virtual_feed",
      virtualized: true,
      minItemHeight: 40,
      maxViewportHeight: 800,
      overscan: 2,
      maxListLength: 100_000,
      perItemNodes: 4,
      headerNodes: 6,
      maxDomNodes: 200,
    })
    expect(virt.ok).toBe(true)
    expect(virt.proofLevel).toBe("smt-proved")
    expect(virt.linearQuery).toContain("QF_LRA")
    expect(virt.receipts.length).toBeGreaterThan(0)

    const unvirt = await verifyRenderCostBudget({
      name: "raw_feed",
      virtualized: false,
      minItemHeight: 40,
      maxViewportHeight: 800,
      maxListLength: 10_000,
      perItemNodes: 4,
      headerNodes: 6,
      maxDomNodes: 500,
    })
    expect(unvirt.ok).toBe(false)
    expect(unvirt.findings.some((f) => f.code === "dom-cardinality-exceeds-budget")).toBe(true)
  })

  test("statically detects broken memo props, inline Context Provider value, and nested maps", async () => {
    const badSrc = `
      const ThemeContext = React.createContext({})
      const Row = React.memo(({ style, onClick }: { style: object; onClick: () => void }) => <div />)
      export function Grid({ rows }: { rows: { cells: string[] }[] }) {
        return (
          <ThemeContext.Provider value={{ mode: "dark" }}>
            {rows.map((r) => (
              <div key="row">
                <Row style={{ color: "red" }} onClick={() => {}} />
                {r.cells.map((c) => <span key={c}>{c}</span>)}
              </div>
            ))}
          </ThemeContext.Provider>
        )
      }
    `
    const res = await verifyRenderCostSource(badSrc)
    expect(res.ok).toBe(false)
    expect(res.findings.some((f) => f.code === "context-provider-inline-value")).toBe(true)
    expect(res.findings.some((f) => f.code === "broken-memo-inline-prop")).toBe(true)
    expect(res.findings.some((f) => f.code === "nested-unvirtualized-map")).toBe(true)
  })

  test("only checks key prop on the root element returned by .map(), not its nested children", async () => {
    const keyed = `
      export function List({ items }: { items: { id: string; name: string; sub: string }[] }) {
        return (
          <div>
            {items.map((x) => (
              <button key={x.id}>
                <b>{x.name}</b>
                <small>{x.sub}</small>
              </button>
            ))}
          </div>
        )
      }
    `
    const okRes = await verifyReactComponent(keyed)
    expect(okRes.findings.some((f) => f.code === "unstable-list-key")).toBe(false)

    const unkeyed = `
      export function List({ items }: { items: { id: string; name: string }[] }) {
        return (
          <div>
            {items.map((x) => (
              <button><b>{x.name}</b></button>
            ))}
          </div>
        )
      }
    `
    const badRes = await verifyReactComponent(unkeyed)
    expect(badRes.findings.some((f) => f.code === "unstable-list-key")).toBe(true)
  })
})

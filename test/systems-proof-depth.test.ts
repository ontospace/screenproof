import { describe, expect, test } from "bun:test"
import { verifySystemsDeep } from "../src/verify/deep/systems/index"

describe("deep systems proof evidence", () => {
  test("CSS applies media guards and both box axes; unsupported geometry cannot prove the suite", async () => {
    const source = 'export const Card = () => <section className="box"><button className="control">Go</button></section>'
    const css = ".box { width: 200px; overflow-x: hidden; } .control { width: 80px; }"
    const good = await verifySystemsDeep({ source, css, fileName: "card.tsx" })
    expect(good.proved).toContain("symbolic-css")
    expect(good.reports.symbolicCss.receipts.some((r) => r.ruleId === "deep/systems/css-overflow-clip" && r.status === "unsat")).toBe(true)
    const broken = await verifySystemsDeep({ source, css: css + "@media (max-width: 420px) { .box > .control { width: calc(100% + 0.5px); } }", fileName: "card.tsx" })
    const clip = broken.reports.symbolicCss.findings.find((f) => f.code === "css-overflow-clip")
    expect(clip?.level).toBe("smt-proved")
    expect(clip?.selector).toBe("button.control")
    expect(clip?.witness?.vw).toBeLessThanOrEqual(420)
    const width = Number(css.match(/width: (\d+)px/)?.[1])
    expect(width + 0.5).toBeGreaterThan(width)
    const impossible = await verifySystemsDeep({ source, css: css + "@media (max-width: 100px) { .control { width: 300px; } }", fileName: "card.tsx" })
    expect(impossible.reports.symbolicCss.findings).toHaveLength(0)
    const partial = await verifySystemsDeep({ source, css: ".box { max-width: 200px; overflow-x: hidden; }", fileName: "card.tsx" })
    expect(partial.proved).not.toContain("symbolic-css")
    expect(partial.incomplete.some((f) => f.code === "deep/systems/css-overflow-clip")).toBe(true)
    const unavailable = await verifySystemsDeep({ source, css, fileName: "card.tsx", z3Path: "/no/such/z3" })
    expect(unavailable.incomplete.some((f) => f.code === "deep/systems/css-overflow-clip")).toBe(true)
    expect(unavailable.reports.symbolicCss.findings).toHaveLength(0)
  })

  test("CSS cannot use ancestor size as a proxy for fixed containing blocks", async () => {
    const source = 'export const View = () => <main className="shell"><dialog className="popup" open /></main>'
    const css = ".shell { height: 100vh; transform: translate(0px); } .shell > .popup { position: fixed; }"
    const rep = await verifySystemsDeep({ source, css, fileName: "view.tsx" })
    expect(rep.reports.symbolicCss.findings.find((f) => f.code === "css-fixed-trapped-in-transform")).toMatchObject({
      level: "static-ir-proved",
      selector: "dialog.popup",
    })
    const good = await verifySystemsDeep({ source, css: css.replace("transform: translate(0px)", "transform: none"), fileName: "view.tsx" })
    expect(good.reports.symbolicCss.findings).toHaveLength(0)
  })

  test("resource aliases and correlated guards reach cleanup without inventing a bad branch", async () => {
    const base = `export function run(blob: Blob, skip: boolean) {
      const url = URL.createObjectURL(blob)
      const renamed = url
      if (skip) URL.revokeObjectURL(renamed)
      if (skip) return 2
      URL.revokeObjectURL(url)
      return 3
    }`
    const safe = await verifySystemsDeep({ source: base, fileName: "res.ts" })
    expect(safe.reports.resourceTypestate.checked).toBe(true)
    expect(safe.proved).toContain("resource-typestate")
    const unsafe = await verifySystemsDeep({ source: base.replace("if (skip) URL", "if (!skip) URL"), fileName: "res.ts" })
    expect(unsafe.reports.resourceTypestate.findings.find((f) => f.code === "resource-leak-early-return")).toMatchObject({
      resource: "url",
      level: "model-checked",
      counterexample: expect.stringContaining("early return"),
    })
  })

  test("effect cleanup follows a conditional early exit", async () => {
    const source = `export function Panel(skip: boolean) { useEffect(() => {
      const observer = new ResizeObserver(() => {})
      return () => {
        if (skip) return
        observer.disconnect()
      }
    }, []) }`
    const bad = await verifySystemsDeep({ source, fileName: "effect.ts" })
    expect(bad.reports.resourceTypestate.findings.find((f) => f.code === "resource-leak-use-effect")).toMatchObject({ resource: "observer", level: "model-checked" })
    const good = await verifySystemsDeep({ source: source.replace("if (skip) return", "if (skip) { observer.disconnect(); return }"), fileName: "effect.ts" })
    expect(good.proved).toContain("resource-typestate")
  })

  test("detached provenance survives aliases and views created before transfer", async () => {
    const source = `export function send(worker: Worker) {
      const bytes = new ArrayBuffer(16)
      const view = new Uint8Array(bytes)
      const alias = bytes
      worker.postMessage(alias, { transfer: [alias] })
      return view.length
    }`
    const broken = await verifySystemsDeep({ source, fileName: "detach.ts" })
    expect(broken.reports.resourceTypestate.findings.find((f) => f.code === "transferable-use-after-detach")).toMatchObject({
      resource: "bytes",
      level: "model-checked",
      line: 6,
    })
    const repaired = source
      .replace("worker.postMessage(alias, { transfer: [alias] })", "const size = view.length; worker.postMessage(alias, { transfer: [alias] })")
      .replace("return view.length", "return size")
    const safe = await verifySystemsDeep({ source: repaired, fileName: "detach.ts" })
    expect(safe.proved).toContain("resource-typestate")
  })

  test("SAB links actual actors, message binding, overlapping byte addresses, and atomicity", async () => {
    const source = `export function run() {
      const worker = new Worker(new URL("./worker.ts", import.meta.url), { type: "module" })
      const bytes = new SharedArrayBuffer(16)
      const view = new Int32Array(bytes, 4)
      worker.postMessage({ memory: bytes })
      view[0] = 7
    }`
    const worker = `self.onmessage = (event) => {
      const alias = event.data.memory
      const view = new Int16Array(alias)
      Atomics.store(view, 2, 17)
    }`
    const run = async (raw: string, peer: string) => verifySystemsDeep({ source: raw, fileName: "main.ts", resolveWorkerSource: () => ({ fileName: "worker.ts", source: peer }) })
    const bad = await run(source, worker)
    expect(bad.reports.resourceTypestate.findings.find((f) => f.code === "sab-non-atomic-shared-write")).toMatchObject({
      level: "model-checked",
      counterexample: expect.stringContaining("worker.ts:4"),
    })
    const safe = await run(source, worker.replace("view, 2", "view, 0"))
    expect(safe.proved).toContain("resource-typestate")
    const missing = await verifySystemsDeep({ source, fileName: "main.ts" })
    expect(missing.incomplete.some((f) => f.code === "deep/systems/sab-non-atomic-shared-write")).toBe(true)
  })

  test("pricing lowers guarded early returns and IEEE-754 Math.round", async () => {
    const clean = `export function calculateTotal(p: number) {
      let next = p
      if (next < 0) next = 0
      return Math.round(next)
    }`
    const safe = await verifySystemsDeep({ source: clean, fileName: "prices.ts" })
    expect(safe.proved).toContain("financial-bmc")
    const negative = await verifySystemsDeep({ source: clean.replace("next = 0", "next = -2"), fileName: "prices.ts" })
    expect(negative.reports.financialBmc.findings.find((f) => f.code === "financial-negative-total")).toMatchObject({ subject: "calculateTotal", level: "smt-proved" })
    const mutated = (p: number) => Math.round(p < 0 ? -2 : p)
    expect(mutated(-1)).toBeLessThan(0)
    const partial = await verifySystemsDeep({ source: clean + "\nexport const otherTotal = (x: number) => calc(x)", fileName: "prices.ts" })
    expect(partial.proved).not.toContain("financial-bmc")
    expect(partial.incomplete.some((f) => f.code === "deep/systems/financial-negative-total")).toBe(true)
  })

  test("CRDT checks all declared fields at equal IDs and undo uses exact BigInt where declared", async () => {
    const source = `type RecordData = { id: string, payload: string }
      export function mergeRecords(first: RecordData, second: RecordData) {
        const left = first
        if (left.id > second.id) { return left }
        return second
      }
      export const applyDelta = (s: bigint, a: bigint) => s + a
      export const undo = (value: bigint, a: bigint) => value - a`
    const bad = await verifySystemsDeep({ source, fileName: "merge.ts" })
    expect(bad.reports.financialBmc.findings.find((f) => f.code === "crdt-merge-non-commutative")).toMatchObject({
      subject: "mergeRecords",
      level: "smt-proved",
      counterexample: expect.stringContaining("payload"),
    })
    expect(bad.reports.financialBmc.receipts.some((r) => r.ruleId === "deep/systems/reducer-lossy-undo" && r.status === "unsat")).toBe(true)
    const clean = await verifySystemsDeep({
      source: source.replace("if (left.id > second.id)", "if (left.id > second.id || (left.id === second.id && left.payload > second.payload))"),
      fileName: "merge.ts",
    })
    expect(clean.proved).toContain("financial-bmc")
  })

  test("schema follows imported aliases, stricter repeated bounds, and actual submit status CFG", async () => {
    const source = `import { z as schema } from "zod"
      const def = schema.object({ age: schema.number().min(14).min(18).max(40) })
      export function Form() {
        const [busy, update] = useState(false)
        async function send() {
          update(true)
          try {
            const packet = await fetch("/submit")
            if (!packet.ok) return
          } finally { update(false) }
        }
        return <form onSubmit={send}><input name="age" type="number" min={18} max={40} step="any" /></form>
      }`
    const safe = await verifySystemsDeep({ source, fileName: "schema.tsx" })
    expect(safe.proved).toContain("schema-refinement")
    const broken = await verifySystemsDeep({
      source: source.replace("min={18}", "min={14}").replace("finally { update(false) }", "finally { if (false) update(false) }"),
      fileName: "schema.tsx",
    })
    expect(broken.reports.schemaRefinement.findings.find((f) => f.code === "schema-client-unsound")).toMatchObject({ field: "age", level: "smt-proved" })
    expect(broken.reports.schemaRefinement.findings.find((f) => f.code === "schema-unhandled-error-status")).toMatchObject({ field: "update", level: "model-checked" })
  })
})

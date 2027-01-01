import { expect, test } from "bun:test"
import { computeDigest, verifyEngineReceipt } from "../src/receipt"
import { lConst, linearConstraint, lowerLinearSpec, lVar, type LinearSpec } from "../src/check/layout/constraints"
import { checkExactLayout, replayLinearWitness } from "../src/check/layout/linear-proof"
import { solveLinearSpec } from "../src/verify/linear"
import { verifyRenderCostBudget, verifyRenderCostSource } from "../src/verify/render-cost/index"

const solver = process.env.SCREENPROOF_TEST_Z3

test("source budget counts rendered imported descendants and uses actual slice bounds", async () => {
  const source = `import { Row as Item } from "./row"
    export function Feed({ elements }: { elements: string[] }) {
      const subset = elements.slice(0, 3)
      const renderRow = (label: string) => <li><Item label={label} /></li>
      return <ul>{subset.map(renderRow)}</ul>
    }`
  const options = {
    fileName: "feed.tsx",
    projectFiles: [{ path: "row.tsx", code: `export const Row = ({ label }: {label: string}) => <span>{label}</span>` }],
    z3Path: solver,
  }
  const bad = await verifyRenderCostSource(source, { ...options, budget: { maxDomNodes: 9, maxListLength: 100 } })
  expect(bad.findings).toEqual([
    expect.objectContaining({
      code: "dom-cardinality-exceeds-budget",
      file: "feed.tsx",
      level: "smt-proved",
      counterexample: expect.stringContaining("mounted nodes=10"),
    }),
  ])
  expect(bad.inconclusive).toEqual([])
  expect(bad.queries.some(({ query }) => query.includes("elements.length") && query.includes("(*"))).toBe(true)
  const safe = await verifyRenderCostSource(source, { ...options, budget: { maxDomNodes: 10, maxListLength: 100 } })
  expect(safe.ok).toBe(true)
  expect(safe.proved).toEqual([expect.objectContaining({ ruleId: "performance/dom-cardinality", subject: "feed.tsx:Feed", level: "smt-proved" })])
  expect(safe.receipts.every((receipt) => receipt.ruleId === "performance/dom-cardinality")).toBe(true)

  const replay = ["a", "b", "c", "d"].slice(0, 3).map((label) => [1, 1, Number(label.length > 0)])
  expect(1 + replay.flat().reduce((sum, size) => sum + size, 0)).toBe(10)
})

test("counts only reached mounted repetitions, including aliases and nested helper returns", async () => {
  const source = `import { renderCells as cells } from "./rows"
    export const Grid = ({ records }: { records: { items: string[] }[] }) => {
      const tree = records.map((record) => <div>{cells(record.items)}</div>)
      return <main>{tree}</main>
    }`
  const helpers = `export const renderCells = (input: string[]) => input.map((v) => <span>{v}</span>)`
  const options = { fileName: "grid.tsx", z3Path: solver, projectFiles: [{ path: "rows.tsx", code: helpers }] }
  const bad = await verifyRenderCostSource(source, options)
  expect(bad.findings).toEqual([expect.objectContaining({ code: "nested-unvirtualized-map", file: "rows.tsx", level: "smt-proved" })])
  expect(bad.inconclusive).toEqual([])
  const safe = await verifyRenderCostSource(source.replace("return <main>{tree}</main>", "return <main />"), options)
  expect(safe.ok).toBe(true)
  const bounded = await verifyRenderCostSource(source, {
    ...options,
    projectFiles: [{ path: "rows.tsx", code: helpers.replace("input.map", "input.slice(0, 5).map") }],
  })
  expect(bounded.ok).toBe(true)
})

test("identity checks compare mounted React allocations and respect cached props and custom memo comparison", async () => {
  const setup = `import { memo as wrap, createContext as make, useMemo } from "react"
    const Context = make(null)
    const defaultProps = {}
    const Row = wrap(() => <li>hi</li> COMPARATOR)
    export function List() {
      const props = SOURCE
      const value = SOURCE
      return <Context.Provider value={value}><ul><Row data={props} /></ul></Context.Provider>
    }`
  const bad = await verifyRenderCostSource(setup.replace("COMPARATOR", "").replaceAll("SOURCE", "{}"), { z3Path: solver })
  expect(bad.findings.map(({ code, level }) => [code, level]).sort()).toEqual([
    ["broken-memo-inline-prop", "static-ir-proved"],
    ["context-provider-inline-value", "static-ir-proved"],
  ])
  expect(bad.inconclusive).toEqual([])
  const safe = await verifyRenderCostSource(setup.replace("COMPARATOR", "").replaceAll("SOURCE", "useMemo(() => ({}), [])"), { z3Path: solver })
  expect(safe.ok).toBe(true)
  const custom = await verifyRenderCostSource(setup.replace("COMPARATOR", ", () => true").replace("SOURCE", "{}").replace("SOURCE", "defaultProps"), { z3Path: solver })
  expect(custom.ok).toBe(true)
})

test("standalone budget accounts for fractional item sizes, partial intersections, and available list items", async () => {
  const base = { name: "engine", virtualized: true, minItemHeight: 0.5, maxViewportHeight: 2, maxListLength: 20, overscan: 0, headerNodes: 0, perItemNodes: 1, z3Path: solver }
  const bad = await verifyRenderCostBudget({ ...base, maxDomNodes: 4 })
  expect(bad.findings[0]).toEqual(expect.objectContaining({ counterexample: "listLen=20, renderedItems=5, domNodes=5" }))
  const safe = await verifyRenderCostBudget({ ...base, maxDomNodes: 4, maxListLength: 4 })
  expect(safe.ok).toBe(true)
  expect(safe.linearQuery).toContain("QF_LRA")
  const unknown = await verifyRenderCostBudget({ ...base, maxDomNodes: 4, solverBackend: "smt", z3Path: "/screenproof-test-missing-z3" })
  expect(unknown.inconclusive).toHaveLength(1)
  expect(unknown.findings).toEqual([])
  expect(unknown.proved).toEqual([])
})

test("source cardinality carries guards over length, and models slices after mapping", async () => {
  const source = `export function Draw({ rows }: { rows: string[] }) {
    if (rows.length > 3) return <aside />
    const make = (entry: string) => <li key={entry}>{entry}</li>
    return <ul>{rows.map(make)}</ul>
  }`
  const bounded = await verifyRenderCostSource(source, { z3Path: solver, budget: { maxDomNodes: 7, maxListLength: 10 } })
  expect(bounded.ok).toBe(true)
  expect(bounded.proved[0]?.level).toBe("smt-proved")
  const sliced = await verifyRenderCostSource(source.replace("if (rows.length > 3) return <aside />", "").replace("rows.map(make)", "rows.map(make).slice(0, 3)"), {
    z3Path: solver,
    budget: { maxDomNodes: 7, maxListLength: 10 },
  })
  expect(sliced.ok).toBe(true)
})

test("nested stable hook results and typed filter pipelines preserve their modeled bounds", async () => {
  const input = `import { memo, useMemo } from "react"
    const Cell = memo(() => <span>cell</span>)
    export function Grid({ rows }: { rows: { visible: boolean; label: string }[] }) {
      const stable = useMemo(() => ({ data: [] }), [])
      const items = rows.filter((row) => row.visible).map((row) => <Cell key={row.label} data={stable.data} />)
      return <main>{items}</main>
    }`
  const result = await verifyRenderCostSource(input, { z3Path: solver, budget: { maxDomNodes: 7, maxListLength: 3 } })
  expect(result.ok).toBe(true)
  expect(result.proved[0]?.subject).toBe("component.tsx:Grid")
})

test("local array writes follow aliases before counting the returned JSX", async () => {
  const source = `export function Page() {
    const items = []
    const append = items
    for (let i = 0; i < 3; i++) append.push(<span key={i}>{i}</span>)
    return <div>{items}</div>
  }`
  const bad = await verifyRenderCostSource(source, { z3Path: solver, budget: { maxDomNodes: 6, maxListLength: 0 } })
  expect(bad.findings).toEqual([
    expect.objectContaining({ code: "dom-cardinality-exceeds-budget", level: "static-ir-proved", counterexample: expect.stringContaining("mounted nodes=7") }),
  ])
  const safe = await verifyRenderCostSource(source.replace("i < 3", "i < 2"), { z3Path: solver, budget: { maxDomNodes: 6, maxListLength: 0 } })
  expect(safe.ok).toBe(true)
})

test("real Bayleaf proves the stated budget and refutes a tighter one", async () => {
  const declared = {
    name: "bayleaf_budget",
    minItemHeight: 25,
    maxViewportHeight: 100,
    maxListLength: 12,
    overscan: 1,
    headerNodes: 2,
    perItemNodes: 4,
    virtualized: true,
    z3Path: solver,
    bayleafPath: process.env.SCREENPROOF_TEST_BAYLEAF,
    solverBackend: "bayleaf" as const,
  }
  const good = await verifyRenderCostBudget({ ...declared, maxDomNodes: 30 })
  expect(good.ok).toBe(true)
  expect(good.receipts[0]).toEqual(expect.objectContaining({ ruleId: "performance/dom-cardinality", engine: "bayleaf" }))
  const bad = await verifyRenderCostBudget({ ...declared, maxDomNodes: 29 })
  expect(bad.ok).toBe(false)
  expect(bad.inconclusive).toEqual([])
  const evidence = verifyEngineReceipt(bad.receipts[0], "performance/dom-cardinality", ["bayleaf"])
  expect(evidence).toMatchObject({ ok: true, meta: { engine: "bayleaf", status: "sat", queryDigest: computeDigest(bad.linearQuery!) } })
  expect(bad.findings[0]).toEqual(expect.objectContaining({ code: "dom-cardinality-exceeds-budget", counterexample: "listLen=12, renderedItems=7, domNodes=30" }))
}, 20_000)

test("a retained React state allocation keeps memo props stable on a repeat render", async () => {
  const code = `import { useState, memo } from "react"
    const Row = memo(() => <span>row</span>)
    export function Grid() {
      const [saved] = useState(() => ({ nested: {} }))
      return <Row value={saved.nested} />
    }`
  const result = await verifyRenderCostSource(code, { z3Path: solver })
  expect(result.ok).toBe(true)
  expect(result.findings).toEqual([])
})

test("retains the alternate SMT query and receipt when Bayleaf cannot supply a replayable model", async () => {
  const spec: LinearSpec = {
    name: "separate_witness_backend",
    logic: "QF_LRA",
    variables: [{ name: "visible", min: 1.25, max: 1.75 }],
    constraints: [],
    obligations: [
      {
        kind: "or",
        id: "integer-items",
        clauses: Array.from({ length: 12 }, (_, index) => linearConstraint(`integer-${index}`, lVar("visible"), "=", lConst(index))),
      },
    ],
  }
  expect(checkExactLayout(lowerLinearSpec(spec)).checks[0]).toMatchObject({
    status: "inconclusive",
    reason: expect.stringContaining("branch budget"),
  })
  const outcome = await solveLinearSpec(spec, {
    ruleId: "performance/dom-cardinality",
    backend: "bayleaf",
    z3Path: solver,
    bayleafPath: process.env.SCREENPROOF_TEST_BAYLEAF,
  })
  expect(outcome).toMatchObject({ status: "refuted", backendUsed: "smt", violated: ["integer-items"] })
  expect(outcome.query).toContain("(set-logic QF_LRA)")
  expect(replayLinearWitness(spec, outcome.witness!)).toEqual({ feasible: true, violated: ["integer-items"] })
  expect(verifyEngineReceipt(outcome.receipt, "performance/dom-cardinality", ["smt"])).toMatchObject({
    ok: true,
    meta: { engine: "smt", status: "sat", queryDigest: computeDigest(outcome.query) },
  })
}, 20_000)

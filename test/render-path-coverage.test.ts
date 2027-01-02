import { expect, test } from "bun:test"
import { verifyHydration } from "../src/verify/hydration/index"
import { verifyRenderCostSource } from "../src/verify/render-cost/index"

const budget = { maxDomNodes: 2, maxListLength: 8 }
const repeated = `export function Panel({open}:{open:boolean}) {
  return <section>{open ? <i/> : null}{!open ? <b/> : null}</section>
}`

test("correlated renders fit two paths and disjoint host elements never coexist", async () => {
  const cost = await verifyRenderCostSource(repeated, { maxPaths: 2, budget })
  expect(cost.inconclusive).toEqual([])
  expect(cost.findings).toEqual([])
  expect(cost.proved).toContainEqual(expect.objectContaining({ subject: "component.tsx:Panel", bounds: [{ dimension: "list length", min: 0, max: 8 }] }))
  const hydration = await verifyHydration(repeated, { maxPaths: 2 })
  expect(hydration.inconclusive).toEqual([])
  expect(hydration.findings).toEqual([])
  expect(hydration.proved.length).toBeGreaterThan(0)
  const both = await verifyRenderCostSource(repeated.replace("!open ?", "open ?"), { maxPaths: 2, budget })
  expect(both.proved).toEqual([])
  expect(both.findings).toContainEqual(
    expect.objectContaining({ subject: "component.tsx:Panel", code: "dom-cardinality-exceeds-budget", counterexample: expect.stringContaining("mounted nodes=3") })
  )
})

test("an exhausted path limit stays visible after a subsequent branch filters the retained traces", async () => {
  const independent = `export function Panel({open,wide}:{open:boolean,wide:boolean}) {
   const icon=open ? <i/> : <b/>
   const size=wide?<em/>:null
   return <aside>{icon}{size}{open && wide && <i/>}</aside>
 }`
  for (const report of [await verifyRenderCostSource(independent, { maxPaths: 2 }), await verifyHydration(independent, { maxPaths: 2 })]) {
    expect(report.inconclusive).toContainEqual(expect.objectContaining({ subject: "component.tsx:Panel", reason: expect.stringContaining("limit is 2 paths") }))
    expect(report.proved).toEqual([])
  }
  for (const maxPaths of [0, NaN, 0.5, -1]) {
    const report = await verifyRenderCostSource(independent, { maxPaths })
    expect(report.inconclusive).toContainEqual(expect.objectContaining({ reason: expect.stringContaining("positive safe integer") }))
    expect(report.proved).toEqual([])
  }
})

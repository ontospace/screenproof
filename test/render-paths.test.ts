import { parseSource } from "../src/lang/ts/client"
import { expect, test } from "bun:test"
import { branch, cap, expandPaths, initialState } from "../src/verify/hydration/render-ir"
import { verifyRenderCostSource } from "../src/verify/render-cost"

test("lazy render expansion preserves the prefix and the coverage flag for every partition of four inputs", async () => {
  const node = (await parseSource("entry.tsx", "const x = 0")).statements[0]!
  const state = initialState("entry.tsx")
  const rows = [0, 1, 2, 3]
  for (let pattern = 0; pattern < 81; pattern++) {
    const expand = (k: number) => Array.from({ length: Math.floor(pattern / 3 ** k) % 3 }, (_, i) => branch(state, 2 * k + i))
    for (let maxPaths = 1; maxPaths <= 8; maxPaths++) {
      const messages: string[] = []
      const limits = { maxPaths, onPathLimit: (_at: unknown, message: string) => messages.push(message) }
      const expected = cap(limits, node, rows.flatMap(expand))
      const issues = messages.splice(0)
      let visits = 0
      const result = await expandPaths(limits, node, rows, async (i) => {
        visits++
        return expand(i)
      })
      expect(result.map((t) => t.value)).toEqual(expected.map((t) => t.value))
      expect(messages).toEqual(issues)
      if (pattern === 80 && maxPaths === 1) expect(visits).toBe(1)
    }
  }
})

test("exhausting a render path limit in a loop cannot certify the entry", async () => {
  const source = `export function Example({n}:{n:number}) {
    let i=0
    while(i<n) { i++ }
    return <div>{i}</div>
  }`
  const result = await verifyRenderCostSource(source, { fileName: "entry.tsx", maxPaths: 3, budget: { maxDomNodes: 2, maxListLength: 5 } })
  expect(result.inconclusive).toContainEqual(expect.objectContaining({ reason: expect.stringContaining("limit is 3 paths") }))
  expect(result.proved).toEqual([])
})

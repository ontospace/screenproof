import { expect, test } from "bun:test"
import { renderDecider } from "../src/verify/hydration/decision"
import { Terms, not, TRUE } from "../src/verify/hydration/terms"
import { runRenderSmt2 } from "../src/verify/hydration/node-smt"
import type { SmtRunOptions } from "../src/verify/smt"

const rule = "performance/dom-cardinality"

test("the same render query can replay on one tree and fail on a different tree", async () => {
  const inputs = new Terms()
  const visible = inputs.variable("Bool", "show row")
  const calls: string[] = []
  const control = new AbortController()
  const options = {
    signal: control.signal,
    provenance: "Feed.tsx:Feed",
    runZ3Smt2: (query: string, opts: SmtRunOptions) => {
      calls.push(query)
      return runRenderSmt2(query, opts)
    },
  }
  const decide = renderDecider(rule, options)
  const first = await decide([visible], TRUE, () => false)
  expect(first).toMatchObject({ status: "unknown", reason: expect.stringContaining("did not replay") })
  const second = await decide([visible], TRUE, (values) => values.get(visible.id) === true)
  expect(second).toMatchObject({ status: "sat", level: "smt-proved" })
  expect(second.query).toEqual(first.query)
  expect((await decide([visible], TRUE, () => false)).status).toBe("unknown")
  expect(calls).toHaveLength(1)
  expect((await decide([visible], not(visible))).status).toBe("unsat")
  expect((await decide([visible], not(visible))).status).toBe("unsat")
  expect(calls).toHaveLength(2)
  const other = renderDecider(rule, options)
  expect((await other([visible], TRUE)).status).toBe("sat")
  expect(calls).toHaveLength(3)
  control.abort()
  expect(await decide([visible], TRUE)).toMatchObject({ status: "unknown", reason: expect.stringContaining("cancelled") })
})

test("partial render evidence and solver failures cannot populate the entry's cache", async () => {
  const visible = new Terms().variable("Bool", "visible")
  let calls = 0
  const decide = renderDecider(rule, {
    runZ3Smt2: async (query, opts) => {
      const evidence = await runRenderSmt2(query, opts)
      calls++
      if (calls === 1) return { ...evidence, assertionCount: 0 }
      if (calls === 2) return { ...evidence, status: "unknown" as const }
      if (calls === 3) return { ...evidence, receipt: undefined }
      return evidence
    },
  })
  for (let i = 0; i < 3; i++) expect((await decide([visible], TRUE)).status).toBe("unknown")
  expect((await decide([visible], TRUE)).status).toBe("sat")
  expect((await decide([visible], TRUE)).status).toBe("sat")
  expect(calls).toBe(4)
})

import { expect, test } from "bun:test"
import { verifyReactTreeDeep } from "../src/verify/deep/react-tree"
import { decideKernel } from "../src/verify/kernel-decision"

const code = "concurrent-use-promise-livelock"
const ruleId = "deep/react/" + code
const run = async (line: string) =>
  verifyReactTreeDeep(
    [
      {
        path: "View.tsx",
        code: `import {use} from "react"
const cached=Promise.resolve("ok")
export function Payload({load}:{load:()=>Promise<string>}){
  const pending=${line}
  const value=use(pending)
  return <p>{value}</p>
}`,
      },
    ],
    { enabledRuleIds: new Set([ruleId]) }
  )

test("a stable retry slot progresses after settlement, regardless of an external producer's promise identity", async () => {
  const external = await run("load()")
  expect(external.findings).toMatchObject([{ code, severity: "inconclusive", level: "unverified", component: "Payload", line: 4 }])
  expect(external.proved).toContainEqual(
    expect.objectContaining({ ruleId, subject: "Payload (View.tsx:5)", level: "smt-proved", detail: expect.stringContaining("value or rejection") })
  )
  const retained = await run("cached")
  expect(retained.findings).toEqual([])
  expect(retained.proved).toContainEqual(expect.objectContaining({ ruleId, subject: "Payload (View.tsx:5)", level: "smt-proved" }))
  const duplicate = await run('Promise.resolve("ok")')
  expect(duplicate.findings).toMatchObject([{ code, severity: "error", level: "smt-proved", component: "Payload", line: 5 }])
  expect(duplicate.proved).toEqual([])
}, 30_000)

test("replay uses the ordinal's prior fulfillment or rejection and cannot resume a missing slot", async () => {
  const query = (proposition: string) => decideKernel({ ruleId, kernelId: "react/TransitionsSuspense", proposition })
  expect((await query("RetryRead([4,7], [7,4], 1, UseValue, WaitForThenable) == UseValue")).status).toBe("holds")
  expect((await query("RetryRead([4,7], [7,4], 1, UseRejection, WaitForThenable) == WaitForThenable")).status).toBe("violated")
  expect((await query("RetryRegardlessOfIdentity([1,2], [3,1], 1)")).status).toBe("holds")
  expect((await query("RetryRegardlessOfIdentity([1,2], [3], 1)")).status).toBe("violated")
  expect((await query("SettledRetryProgress([4], [4,7], 1)")).status).toBe("violated")
}, 30_000)

import { expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"
import { computeVcCacheKey } from "../src/verify/cache"
import { createHash } from "node:crypto"

const dead = "ts/unreachable-or-assertion-fail"
const inspect = async (code: string, explainBranches: true | ReadonlySet<string> = true) =>
  runAutoProofs([{ path: "trace.ts", code }], { explainBranches, enabledRuleIds: new Set([dead]) })

test("branch evidence is site-specific and checks both outcomes, even without an else", async () => {
  const r = await inspect(
    [
      "export function first(x:number){if(x===3)return x;return 4}",
      "export function second(x:number){if(x===3){if(x!==3)return 1}return 2}",
      "export function other(){if(false)return 0;return 1}",
    ].join("\n"),
    new Set(["trace.ts:1", "trace.ts:2"])
  )
  expect(r.branches?.map((b) => [b.location, b.condition, b.arm, b.status])).toEqual([
    ["trace.ts:1", "x===3", "then", "reachable"],
    ["trace.ts:1", "x===3", "else", "reachable"],
    ["trace.ts:2", "x===3", "then", "reachable"],
    ["trace.ts:2", "x===3", "else", "reachable"],
    ["trace.ts:2", "x!==3", "then", "unreachable"],
    ["trace.ts:2", "x!==3", "else", "reachable"],
  ])
  expect(r.branches?.[0]).toMatchObject({ witness: ["x = 3"] })
  expect(r.findings).toContainEqual(expect.objectContaining({ location: "trace.ts:2", code: dead, severity: "error" }))
  expect(r.findings).toContainEqual(expect.objectContaining({ location: "trace.ts:3", code: dead, severity: "error" }))
})

test("opaque calls cannot count as concrete branch evidence", async () => {
  const r = await inspect("declare function external():boolean; export function f(){if(external())return 1;return 0}")
  expect(r.branches?.map((b) => b.status)).toEqual(["inconclusive", "inconclusive"])
})

test("the cache namespace rejects pre-fix boxing results, including custom solver paths with unchanged version strings", () => {
  const key = { solverVersionTag: "custom", logic: "DAFNY", timeoutMs: 1000, seed: 1, queryDigest: "mixed-sort-assertion" }
  const old = createHash("sha256").update(["vc-v3", key.solverVersionTag, key.logic, "1000", "1", "0", "0", key.queryDigest].join("\0")).digest("hex")
  expect(computeVcCacheKey(key)).not.toBe(old)
})

import { expect, test } from "bun:test"
import { runAutoProofs, type AutoProofOptions, type BranchEvidence, type BranchImport, type BranchScenario, type BranchScenarioResult } from "../src/verify"

test("the public verifier keeps module assumptions out of ordinary reachability", async () => {
  const path = "score.ts"
  const files = [{ path, code: 'import {accept} from "policy"; export function score(n:number){ if(accept(n))return 1;return 0 }' }]
  const policy: BranchImport = { specifier: "policy", importers: [path], code: "export const accept=(n:number)=>n>0" }
  const branchScenario: BranchScenario = { label: "positive score", modules: [policy], calls: [-1, 1].map((n) => ({ file: path, exportName: "score", args: [n] })) }
  const options: AutoProofOptions = { enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]), explainBranches: true }
  const unbound = await runAutoProofs(files, options)
  const { branchScenario: proof, ...ordinary } = await runAutoProofs(files, { ...options, branchScenario })
  expect(ordinary).toEqual(unbound)
  const branches: readonly BranchEvidence[] = ordinary.branches!
  expect(branches.map((b) => b.status)).toEqual(["inconclusive", "inconclusive"])
  const evidence: BranchScenarioResult = proof!
  expect(evidence.proved).toEqual([expect.objectContaining({ subject: path + ":1", property: expect.stringContaining("positive score"), level: "static-ir-proved" })])
  expect(evidence.traces.map((t) => t.reached.map((b) => b.arm))).toEqual([["else"], ["then"]])
  expect(ordinary.proved).toEqual([])
})

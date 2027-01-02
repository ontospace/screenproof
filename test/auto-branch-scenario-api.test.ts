import { expect, test } from "bun:test"
import {
  runAutoProofs,
  replayBranchInputs,
  type BranchInput,
  type AutoProofOptions,
  type BranchEvidence,
  type BranchImport,
  type BranchScenario,
  type BranchScenarioResult,
} from "../src/verify"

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

test("an asynchronous branch replay checks one argument and module snapshot", async () => {
  const path = "entry.ts"
  const imports = new Map([["./value", "value.ts"]])
  const files = [
    {
      path,
      imports,
      code: 'import {value} from "./value";import {score} from "measure";export function run(xs:any,other:any){if(xs===other&&xs.self===xs&&score(xs.n)===value)return 1;return 0}',
    },
    { path: "value.ts", code: "export const value=4" },
  ]
  const shared: { n: number; self?: BranchInput } = { n: 4 }
  shared.self = shared
  const args = [shared, shared]
  const module = { specifier: "measure", code: "export const score=(x:number)=>x", importers: [path] }
  const calls = [
    { file: path, exportName: "run", args },
    { file: path, exportName: "run", args: [shared, { n: 4 }] },
  ]
  const result = runAutoProofs(files, {
    onlyFiles: new Set([path]),
    enabledRuleIds: new Set(["ts/unreachable-or-assertion-fail"]),
    explainBranches: true,
    branchScenario: { label: "cycle", calls, modules: [module] },
  })
  imports.clear()
  files[1]!.code = "export const value=7"
  shared.n = 9
  args.pop()
  calls.length = 1
  module.code = "export const score=()=>8"
  module.importers.length = 0
  const { branchScenario: s } = await result
  expect(s?.traces.map((t) => t.reached.map((b) => b.arm))).toEqual([["then"], ["else"]])
  expect(s?.proved).toEqual([expect.objectContaining({ subject: path + ":1", level: "static-ir-proved" })])
  expect(s?.bindings[0]?.importers).toEqual([path])
})

test("proof inputs reject accessor positions without invoking them", async () => {
  let reads = 0
  const args: number[] = []
  Object.defineProperty(args, "0", {
    get() {
      reads++
      return 1
    },
    enumerable: true,
  })
  await expect(
    replayBranchInputs([{ path: "p.ts", code: "export function f(x:number){if(x)return true;return false}" }], [{ file: "p.ts", exportName: "f", args }])
  ).rejects.toThrow("data properties")
  expect(reads).toBe(0)
})

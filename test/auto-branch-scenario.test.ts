import { expect, test } from "bun:test"
import { runAutoProofs, type BranchCase } from "../src/verify/auto-proof"
import type { BranchImport } from "../src/verify"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"
import { createHash } from "node:crypto"

const path = "src/load.ts"
const rule = "ts/unreachable-or-assertion-fail"
const options = { enabledRuleIds: new Set([rule]), onlyFiles: new Set([path]), explainBranches: new Set([path + ":7"]) }
const code = [
  'import {extract} from "sheet"',
  'import {append} from "./append"',
  "export const load=(entry:{rows:string[]})=>columns(extract(entry))",
  "function columns(rows:string[]){",
  " const state:{current:string|null}={current:null}, items:string[]=[]",
  " for(const row of rows) append(state,items,row)",
  " if(state.current && items.length>1) return true",
  " return false",
  "}",
].join("\n")
const helper = 'export function append(state:{current:string|null},items:string[],key:string){if(key==="first") state.current=key; items.push(key)}'
const sources = [
  { path, code },
  { path: "src/append.ts", code: helper },
]
const model = "export function extract(entry:{rows:string[]}){ return entry.rows }"
const calls = [["first"], ["first", "second"]].map((rows) => ({ file: path, exportName: "load", args: [{ rows }] }))
const scenario = (body: string, inputs: readonly BranchCase[] = calls) => ({
  label: "string rows",
  calls: inputs,
  modules: [{ specifier: "sheet", importers: [path], code: body }],
})

// Let the compiler finish its asynchronous reads before entering a matcher.
const rejectsImport = async (result: Promise<unknown>, message: string) => {
  const error: unknown = await result.then(
    () => undefined,
    (cause: unknown) => cause
  )
  expect(error).toBeInstanceOf(TypeError)
  expect((error as TypeError).message).toContain(message)
}

test("replay binds external code only to the named unresolved import and preserves local calls", async () => {
  const plain = await runAutoProofs(sources, options)
  const result = await runAutoProofs(sources, { ...options, branchScenario: scenario(model) })
  expect(result.findings).toEqual(plain.findings)
  expect(result.proved).toEqual(plain.proved)
  expect(result.branches).toEqual(plain.branches)
  expect(result.findings.some((f) => f.location === path + ":7" && f.severity === "error")).toBeFalse()
  const s = result.branchScenario!
  const digest = createHash("sha256").update(model).digest("hex")
  expect(s.bindings).toEqual([{ specifier: "sheet", importers: [path], digest }])
  expect(s.trustBoundary).toEqual([expect.objectContaining({ reason: expect.stringContaining(digest) })])
  expect(s.proved).toEqual([
    expect.objectContaining({
      ruleId: rule,
      subject: path + ":7",
      property: 'Both arms of `state.current && items.length>1` at column 5 are reachable under scenario "string rows".',
      level: "static-ir-proved",
      detail: expect.stringContaining(s.graphDigest),
    }),
  ])
  expect(s.traces).toHaveLength(2)
  for (const [i, trace] of s.traces.entries()) {
    expect(trace.completion).toBe("returned")
    expect(trace.invocation).toMatch(new RegExp('export "load" case ' + i + " arguments [a-f0-9]{64}$"))
    expect(trace.reached).toEqual([expect.objectContaining({ arm: i === 0 ? "else" : "then", location: path + ":7", level: "static-ir-proved", witness: [trace.invocation] })])
    expect(s.proved[0]?.detail).toContain(trace.invocation!)
  }
  const native = new Bun.Transpiler({ loader: "ts" }).transformSync([model, helper, code.split("\n").slice(2).join("\n")].join("\n").replaceAll("export ", ""))
  expect(calls.map((c) => Function(native + ";return load")()(...c.args))).toEqual([false, true])
})

test("a changed effect, a thrown adapter, or missing inputs cannot certify both arms", async () => {
  const cut = await runAutoProofs(sources, { ...options, branchScenario: scenario(model.replace("entry.rows", "entry.rows.slice(0,1)")) })
  expect(cut.branchScenario?.proved).toEqual([])
  expect(cut.branchScenario?.traces.map((t) => t.reached.map((b) => b.arm))).toEqual([["else"], ["else"]])
  const nonmutating = [sources[0]!, { path: sources[1]!.path, code: helper.replace("state.current=key", "state.current=null") }]
  const changed = await runAutoProofs(nonmutating, { ...options, branchScenario: scenario(model) })
  expect(changed.branchScenario?.proved).toEqual([])
  expect(changed.branchScenario?.graphDigest).not.toBe(cut.branchScenario?.graphDigest)
  const thrown = await runAutoProofs(sources, { ...options, branchScenario: scenario("export function extract(){throw new Error()}") })
  expect(thrown.branchScenario?.traces.map((t) => t.completion)).toEqual(["threw", "threw"])
  expect(thrown.branchScenario?.traces.every((t) => !t.reached.length)).toBeTrue()
  expect(thrown.branchScenario?.proved).toEqual([])
  const unbound = await runAutoProofs(sources, { ...options, branchScenario: { label: "no binding", calls } })
  expect(unbound.branchScenario?.traces.every((t) => t.completion === "inconclusive")).toBeTrue()
  expect(unbound.branchScenario?.proved).toEqual([])
})

test("a scenario cannot overwrite a real module or substitute it twice", async () => {
  const spec = scenario(model)
  for (const modules of [[{ ...spec.modules[0]!, specifier: "./append" }], [...spec.modules, ...spec.modules]]) {
    await rejectsImport(runAutoProofs(sources, { ...options, branchScenario: { ...spec, modules } }), "unresolved import")
  }
})

test("an import model grants access per source file, including siblings in the same directory", async () => {
  const other = "src/other.ts"
  const files = [
    { path, code: 'import {other} from "./other"\nimport {score} from "pkg"\nexport function load(x:number){ if(other(score(x)))return 1; return 2 }' },
    { path: other, code: 'import {score as transform} from "pkg"; export function other(v:number){ return transform(v)>0 }' },
  ]
  const binding = { specifier: "pkg", importers: [path], code: "export const score=(x:number)=>x" }
  const run = (modules: readonly BranchImport[]) =>
    runAutoProofs(files, {
      ...options,
      explainBranches: new Set([path + ":3"]),
      branchScenario: { label: "scoped", modules, calls: [1, -1].map((x) => ({ file: path, exportName: "load", args: [x] })) },
    })
  const single = await run([binding])
  expect(single.branchScenario?.proved).toEqual([])
  for (const trace of single.branchScenario!.traces) {
    expect(trace.completion).toBe("inconclusive")
    expect(trace.incomplete.map((site) => site.arm)).toEqual(["then", "else"])
    expect(trace.incomplete[0]!.reason).toContain(other)
  }
  const shared = await run([{ ...binding, importers: [path, other] }])
  const split = await run([binding, { ...binding, importers: [other], code: "export const score=(x:number)=>-x" }])
  for (const result of [shared, split]) {
    expect(result.branchScenario?.proved).toEqual([expect.objectContaining({ ruleId: rule, subject: path + ":3", level: "static-ir-proved" })])
    expect(result.proved).toEqual(single.proved)
    expect(result.findings).toEqual(single.findings)
    expect(result.branches).toEqual(single.branches)
  }
  expect(shared.branchScenario?.traces.map((trace) => trace.reached.map((site) => site.arm))).toEqual([["then"], ["else"]])
  expect(split.branchScenario?.traces.map((trace) => trace.reached.map((site) => site.arm))).toEqual([["else"], ["then"]])
  expect(shared.branchScenario?.graphDigest).not.toBe(split.branchScenario?.graphDigest)
})

test("a direct import of a generated model path is outside the listed bindings", async () => {
  const hash = createHash("sha256").update(model).digest("hex")
  const leak = { path: "src/sibling.ts", code: `import {extract} from "../__branch_replay__/0-${hash}"; export const extra=extract` }
  await rejectsImport(runAutoProofs([...sources, leak], { ...options, branchScenario: scenario(model) }), "outside its declared binding")
})

test("the invocation digest distinguishes aliases, unread fields and numeric edge values", async () => {
  const child = { n: 0 }
  const args = [
    [child, child],
    [{ n: 0 }, { n: 0 }],
    [{ n: -0 }, { n: 0 }],
    [{ n: NaN }, { n: 0 }],
    [{ n: undefined }, { n: 0 }],
    [{}, { n: 0 }],
  ]
  const result = await replayBranchInputs(
    [{ path, code: "export function load(a:any,b:any){ if(a===b)return 0;return 1}" }],
    args.map((values) => ({ file: path, exportName: "load", args: values }))
  )
  expect(new Set(result.map((t) => t.invocation?.split(" arguments ").at(-1))).size).toBe(args.length)
  expect(result.map((t) => t.reached[0]?.arm)).toEqual(["then", "else", "else", "else", "else", "else"])
})

test("unsupported callable arguments are rejected without calling their coercion hooks", async () => {
  let calls = 0
  const callable = Object.assign(() => 0, {
    toString() {
      calls++
      return "callable"
    },
  })
  await expect(
    replayBranchInputs([{ path, code: "export function load(x: unknown){ if(x)return true }" }], [{ file: path, exportName: "load", args: [callable as unknown as number] }])
  ).rejects.toThrow("plain objects")
  expect(calls).toBe(0)
})

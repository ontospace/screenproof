import { expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { vueFrameworkPlugin } from "../src/frameworks/vue/plugin"

const race = "vue/watch-async-stale-race"
const check = async (code: string, signal?: AbortSignal) =>
  vueFrameworkPlugin.verify({
    allProjectPaths: ["Panel.ts"],
    codeFiles: [{ path: "Panel.ts", code }],
    tsxFiles: [],
    enabledRuleIds: new Set([race]),
    ...(signal ? { signal } : {}),
  })
const setup = (guard: string, afterFailure = "") => `const selection=box<string|undefined>(), rows=box([]), pending=box(false)
let generation=0
async function list(id:string){
  const found=[]
  while(true){
    const page=await retrieve({id})
    if (R.isLeft(page)) return R.left(page.left)
    found.push(...page.right.entries)
    if (page.right.entries.length < limit) break
  }
  return R.right(found)
}
observe(selection,async()=>{
  const ticket=++generation
  if(!selection.value)return
  pending.value=true
  const result=await list(selection.value)
  ${guard}
  if(R.isLeft(result)){pending.value=false;return}
  ${afterFailure}
  rows.value=result.right
  pending.value=false
},{immediate:true})`
const imports = `import {watch as observe,ref as box} from "vue"
import * as R from "fp-ts/Either"
import {query as retrieve,limit} from "backend"
`
const current = "if(ticket!==generation)return"
test("two asynchronous selections can commit old rows and clear the new pending flag", async () => {
  const out = await check(imports + setup(""))
  expect(out.proved).toHaveLength(0)
  expect(out.findings).toMatchObject([{ code: race, location: "Panel.ts:16", severity: "error", level: "bounded-model-checked" }])
  const ce = out.findings[0]?.counterexample
  expect(ce).toContain("limit > 1")
  expect(ce).toContain("start backend#query")
  expect(ce).toContain("rows: B → A with selection=B")
  expect(ce).toContain("A resolves Left while B is pending → pending: true → false")
  const partial = await check(imports + setup("", current))
  expect(partial.findings).toMatchObject([{ code: race, severity: "error", level: "bounded-model-checked" }])
  expect(partial.findings[0]?.counterexample).toContain("pending: true → false")
  expect(partial.findings[0]?.counterexample).not.toContain("rows: B → A")
})
test("generation guard covers both outcomes in the two-request bound", async () => {
  const out = await check(imports + setup(current))
  expect(out.findings).toHaveLength(0)
  expect(out.proved).toMatchObject([{ ruleId: race, property: "Panel.ts:16 watch", level: "bounded-model-checked" }])
  expect(out.proved[0]?.detail).toContain("both serial selections deliver")
  expect(out.proved[0]?.detail).toContain("six schedules")
})
test("an initially empty selection cannot hide an opaque branch or interruption", async () => {
  const body = imports + setup("if (opaque(result)) return")
  const out = await check(body)
  expect(out.proved).toHaveLength(0)
  expect(out.findings).toMatchObject([{ code: race, severity: "inconclusive", level: "unverified" }])
  const aborted = await check(imports + setup(current), AbortSignal.abort())
  expect(aborted.proved).toHaveLength(0)
  expect(aborted.findings).toMatchObject([{ code: race, severity: "inconclusive", level: "unverified" }])
})
test("nextTick reads from the current cursor, unless the cursor was captured before suspension", async () => {
  const code = (source: string) => `import {watch,ref,nextTick as flush} from "vue"
const query=ref(0),cursor=ref({line:2}),dest=ref(0)
watch(query, async()=>{
 const old=cursor.value
 await flush()
 dest.value=${source}?.line
})`
  const safe = await check(code("cursor.value"))
  expect(safe.findings).toHaveLength(0)
  expect(safe.proved).toMatchObject([{ ruleId: race, property: "Panel.ts:3 watch", level: "static-ir-proved" }])
  const bad = await check(code("old"))
  expect(bad.findings).toMatchObject([{ code: race, location: "Panel.ts:3", severity: "error", level: "model-checked" }])
  expect(bad.findings[0]?.counterexample).toContain('writes "dest"')
  const external = await check(`import {watch,nextTick} from "vue"
const query=useInput(), text=useModel(), cursor=useCursor(),editor=useEditor()
watch(query,async value=>{if(value){text.value=value;await nextTick();if(cursor.value) editor.position.value=cursor.value}})`)
  expect(external.proved).toMatchObject([{ ruleId: race, property: "Panel.ts:3 watch", level: "static-ir-proved" }])
  expect(external.proved[0]?.detail).toContain("editor.position.value")
})

const replay = async (guard: string) => {
  const js = await ts.transpileModule(setup(guard), "sample.ts", { target: ts.ScriptTarget.ES2022 })
  const waiters = new Map<string, (value: unknown) => void>()
  let invoke!: () => Promise<void>
  const api = { left: (left: unknown) => ({ _tag: "Left", left }), right: (right: unknown) => ({ _tag: "Right", right }), isLeft: (r: { _tag: string }) => r._tag === "Left" }
  const init = new Function("box", "observe", "retrieve", "R", "limit", js + "\nreturn {selection,rows,pending}")
  const state = init(
    (value: unknown) => ({ value }),
    (_: unknown, fn: () => Promise<void>) => {
      invoke = fn
      void fn()
    },
    ({ id }: { id: string }) => new Promise((resolve) => waiters.set(id, resolve)),
    api,
    10
  )
  return {
    start: (id: string) => {
      state.selection.value = id
      return invoke()
    },
    finish: (id: string, ok = true) => waiters.get(id)!(ok ? api.right({ entries: [{ id }] }) : api.left("failed")),
    read: () => [state.selection.value, state.pending.value, state.rows.value[0]?.id],
  }
}
test("replay the same callback with controlled promises, including serial and failure paths", async () => {
  for (const guard of ["", current]) {
    const run = await replay(guard)
    const a = run.start("A"),
      b = run.start("B")
    run.finish("B")
    await b
    expect(run.read()).toEqual(["B", false, "B"])
    run.finish("A")
    await a
    expect(run.read()).toEqual(["B", false, guard ? "B" : "A"])
    const first = run.start("A"),
      second = run.start("B")
    run.finish("A", false)
    await first
    expect(run.read()[1]).toBe(!!guard)
    run.finish("B")
    await second
    for (const id of ["A", "B"]) {
      const response = run.start(id)
      run.finish(id)
      await response
      expect(run.read()).toEqual([id, false, id])
    }
  }
})

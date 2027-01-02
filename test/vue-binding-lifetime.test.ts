import { expect, test } from "bun:test"
import { vueFrameworkPlugin } from "../src/frameworks/vue/plugin"

const rule = "vue/reactive-destructure-loss"
const run = async (body: string) =>
  vueFrameworkPlugin.verify({
    allProjectPaths: ["panel.ts"],
    codeFiles: [{ path: "panel.ts", code: 'import { reactive, computed, watchEffect, toRefs } from "vue";const state=reactive({start:0,end:1})\n' + body }],
    tsxFiles: [],
    enabledRuleIds: new Set([rule]),
    bayleafBackend: "native",
    timeoutMs: 15_000,
  })

test("Vue proves fresh reads on each call and each dependency-triggered reevaluation", async () => {
  const good = await run(`function updateVisibleChunks(){
 const {start:left,end}=state
 const count=end-left
 return count+1
}
const size=computed(()=>{const {start:low,end:high}=state;return high-low})
const updateVisibleRows=async()=>{const {start:from}=state;setTimeout(()=>console.log(from),20)}
`)
  expect(good.findings).toEqual([])
  expect(good.proved.map((c) => c.property)).toEqual(["panel.ts:3 left", "panel.ts:3 end", "panel.ts:7 low", "panel.ts:7 high", "panel.ts:8 from"])
  expect(good.proved.every((c) => c.ruleId === rule && c.level === "smt-proved")).toBe(true)
  expect(good.proved[0]?.detail).toContain("new invocation")
  expect(good.proved[2]?.detail).toContain("notifies")
  const state = { start: 1, end: 3 }
  const update = () => {
    const { start: left, end } = state
    return end - left + 1
  }
  expect(update()).toBe(3)
  state.end = 7
  expect(update()).toBe(7)
}, 30_000)

test("Vue preserves captures in a nested watcher, an exported view and a returned closure", async () => {
  const code = `function useValue(){
 const { start:entry } = state
 const saved=entry
 const view={saved}
 return view
}
function setup(){const {start:initial}=state;watchEffect(()=>console.log(initial))}
function reader(){const {end:last}=state;return ()=>last}
function shadow(){const {end:n}=state;watchEffect(()=>{const n=1; console.log(n)});return n+1}
`
  const lost = await run(code)
  expect(lost.findings.map((f) => [f.location, f.level, f.severity])).toEqual([3, 8, 9].map((n) => ["panel.ts:" + n, "smt-proved", "error"]))
  expect(lost.proved.map((c) => c.property)).toEqual(["panel.ts:10 n"])
  const linked = await run(code.replaceAll(/=\s*state/g, "=toRefs(state)"))
  expect(linked.findings).toEqual([])
  expect(linked.proved.map((c) => c.property)).toEqual(["panel.ts:3 entry", "panel.ts:8 initial", "panel.ts:9 last", "panel.ts:10 n"])
  const obj = { end: 1 }
  const { end: last } = obj
  const read = () => last
  obj.end = 8
  expect(read()).toBe(1)
}, 30_000)

test("scalar aliases remain local while an alias to a returned observer retains the slot", async () => {
  const cases = await run(`function sample(){const {start:current}=state;const alias=current;return alias}
 function retain(){const {start:initial}=state;const first=()=>initial; const reader=first; return reader}
 `)
  expect(cases.proved).toMatchObject([{ level: "smt-proved", property: "panel.ts:2 current" }])
  expect(cases.findings).toMatchObject([{ code: rule, location: "panel.ts:3", level: "smt-proved", severity: "error" }])
}, 30_000)

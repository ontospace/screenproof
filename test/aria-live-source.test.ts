import { test, expect } from "bun:test"
import { liveAnalysis, liveId } from "../src/extract/aria-live"
import { verifyAriaLiveTrace, type AriaLiveEvent } from "../src/check/aria-live"
import { runRules } from "../src/kernel/runner"
import { a11yStrictPlugin } from "../src/plugins/a11y-strict"

const snapshot = (name: string, source: string) => ({ rootDir: "/live", files: [name], readFile: (n: string) => (n === name ? source : undefined) })
const component = (body: string, jsx = '<div aria-live="polite">{n}</div>') => `
import {useState as state,useEffect} from "react"
export function Alerts(){
 const [n,set]=state(0)
 useEffect(()=>{${body}},[])
 return ${jsx}
}
`
const inspect = async (source: string, opts: Record<string, unknown> = {}) =>
  liveAnalysis.run({ project: snapshot("Live.tsx", source), enabledRuleIds: new Set([liveId]), options: new Map([[liveId, opts]]) })
const periodic = (dt: number, markup?: string) => component("const t=setInterval(()=>set(n=>n+1)," + dt + ");return ()=>clearInterval(t)", markup)
test("a static assertive live region creates no spurious storm", async () => {
  const res = await inspect(component("", "<div aria-live='assertive'>Saved</div>"))
  expect(res.findings).toEqual([])
  expect(res.proved).toContainEqual(expect.objectContaining({ ruleId: liveId, level: "bounded-model-checked" }))
})
test("timer closures drive distinct committed text, replayable burst and strict boundary", async () => {
  const bad = await inspect(periodic(300))
  const burst = bad.findings.find((f) => f.message.includes("exceeded"))
  expect(burst, bad.findings.map((x) => x.message).join("; ")).toBeDefined()
  const { events } = JSON.parse(burst!.counterexample!) as { events: AriaLiveEvent[] }
  expect(events.map((e) => e.timeMs)).toEqual([0, 300, 600, 900, 1200])
  expect(verifyAriaLiveTrace(events).findings[0]?.code).toBe("rate-limit-storm")
  const good = await inspect(periodic(334))
  expect(good.findings).toEqual([])
  expect(good.proved).toHaveLength(1)
  const stronger = await inspect(periodic(334), { maxAnnouncementsPerWindow: 2 })
  expect(stronger.findings).toContainEqual(expect.objectContaining({ severity: "error" }))
})
test("React batching, cancellation, role priority and aria-busy change the same schedule", async () => {
  for (const src of [
    component("const id=setInterval(()=>set(1),100);clearInterval(id)"),
    component("setTimeout(()=>{set(1);set(2);set(3);set(4)},100)"),
    component("setInterval(()=>set(1),100)"),
    periodic(100, "<section aria-busy={true}><p role='alert'>{n}</p></section>"),
    periodic(100, "<section role='alert'>{0}</section>"),
  ]) {
    const r = await inspect(src)
    expect(r.findings, src).toEqual([])
    expect(r.proved, src).toHaveLength(1)
  }
  const priority = await inspect(periodic(400, "<div role='alert'>{n}</div>"))
  expect(priority.findings).toContainEqual(expect.objectContaining({ message: expect.stringContaining("assertive") }))
  const polite = await inspect(periodic(400, "<div role='alert' aria-live='polite'>{n}</div>"))
  expect(polite.findings).toEqual([])
})
test("setup and unmount clocks, dynamic inputs and reachable event schedules", async () => {
  const failed = await inspect(component("setTimeout(()=>set(1),2);setTimeout(()=>set(2),30)", "n===2?null:<p role='status'>{n}</p>"))
  expect(failed.findings).toContainEqual(expect.objectContaining({ message: expect.stringContaining("after mount") }))
  expect(failed.findings).toContainEqual(expect.objectContaining({ message: expect.stringContaining("disappeared") }))
  const unknown = await inspect(`declare function payload():string;export function Dynamic(){return <p role="status">{payload()}</p>}`)
  expect(unknown.proved).toEqual([])
  expect(unknown.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive" }))
  const event = await inspect(component("", "<button onClick={()=>setInterval(()=>set(x=>x+1),90)}><strong role='status'>{n}</strong></button>"))
  expect(event.findings).toContainEqual(expect.objectContaining({ severity: "error", counterexample: expect.stringContaining("onClick") }))
})
test("explicit lifecycle automata and the portable plugin share a model-checking receipt", async () => {
  const project = snapshot(
    "aria-live.json",
    JSON.stringify({
      automaton: {
        initial: "a",
        states: ["a", "b"],
        transitions: [
          { from: "a", to: "b", event: "mount" },
          { from: "b", to: "b", event: "announce", dtMs: 50 },
        ],
      },
    })
  )
  const result = await runRules({ target: project.rootDir, project, builtInPlugins: [a11yStrictPlugin], config: { extends: [], rules: { [liveId]: "error" } } })
  expect(result.findings).toContainEqual(expect.objectContaining({ code: liveId, message: expect.stringContaining("exceeded") }))
})

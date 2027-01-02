import { describe, expect, test } from "bun:test"
import { runDeepAudit } from "../src/verify/deep-audit"
import { resolveLocalTsImport } from "../src/verify/ast-utils"

const audit = async (files: Record<string, string>, suite: string, entry: string) =>
  runDeepAudit({
    project: { rootDir: ".", files: [entry], readFile: (rel) => files[rel] },
    allProjectPaths: Object.keys(files),
    enabledRuleIds: new Set(["deep/" + suite]),
  })

describe("deep source dependencies and witnesses survive a shard", () => {
  test("keeps imported event callbacks and executes shared declarations before either parent", async () => {
    const files = {
      "app.ts": 'import { register } from "./register.js"; import { stop } from "./handler"; export function setup(el: HTMLElement){register(el,stop)}',
      "register.ts": 'import { options } from "./shared"; export function register(el:HTMLElement, fn:(e:Event)=>void){el.addEventListener("wheel",fn,options)}',
      "handler.ts": 'import { options } from "./shared"; export function stop(e:Event){ if (!options.passive) e.preventDefault() }',
      "shared.ts": "export const options={passive:false}",
      "unrelated.ts": 'window.addEventListener("wheel",e=>e.preventDefault(),{passive:false})',
    }
    const bad = await audit(files, "jank", "app.ts")
    expect(bad.findings.filter((f) => f.code.endsWith("scroll-blocking-prevent-default"))).toMatchObject([
      { level: "bounded-model-checked", counterexample: expect.stringContaining("cancels dispatch") },
    ])
    const safe = await audit({ ...files, "shared.ts": "export const options={passive:true}" }, "jank", "app.ts")
    expect(safe.findings).toHaveLength(0)
    expect(safe.proved.some((claim) => claim.property.includes("passive"))).toBe(true)
  })

  test("reports missing styles on every affected rule and keeps the sibling SMT witness", async () => {
    const src = 'import "./missing.css";import "./local.css";export const A=()=><main className="outer"><button className="inner">Go</button></main>'
    const files = { "ui/a.tsx": src, "ui/local.css": ".outer{width:180px;overflow-x:hidden}.inner{width:200px}" }
    const r = await audit(files, "systems", "ui/a.tsx")
    expect(new Set(r.findings.filter((f) => f.severity === "inconclusive" && f.message.includes("missing.css")).map((f) => f.code)).size).toBe(3)
    expect(r.findings.some((f) => f.code.endsWith("css-overflow-clip") && f.level === "smt-proved" && f.counterexample)).toBe(true)
    expect(r.proved.some((p) => p.property === "symbolic-css")).toBe(false)
  })

  test("compares actual byte offsets in two modules and keeps absent workers open", async () => {
    const main =
      'export function run(){const thread=new Worker(new URL("./peer.js",import.meta.url));const shared=new SharedArrayBuffer(16);const words=new Int32Array(shared,4);thread.postMessage({alias:shared});words[0]=12}'
    const worker = "self.onmessage=e=>{const bytes=e.data.alias;const narrow=new Int16Array(bytes);Atomics.store(narrow,3,19)}"
    const file = "ui/worker-host.ts"
    const r = await audit({ [file]: main, "ui/peer.ts": worker }, "systems", file)
    expect(r.findings.some((f) => f.code.endsWith("sab-non-atomic-shared-write") && f.level === "model-checked" && f.counterexample?.includes("ui/peer.ts"))).toBe(true)
    const gap = await audit({ [file]: main }, "systems", file)
    expect(gap.findings.some((f) => f.code.endsWith("sab-non-atomic-shared-write") && f.severity === "inconclusive")).toBe(true)
    expect(resolveLocalTsImport("host.ts", "../peer.js", new Set(["peer.ts"]))).toBeUndefined()
  })

  test("retains the replay token from the executed interleaving", async () => {
    const program =
      'const gen = {current:0}; async function load(){const request=++gen.current; const result=await fetch("/data"); if(request!==gen.current) console.log(request);setResults(result)}'
    const r = await audit({ "app.ts": program }, "concurrency", "app.ts")
    expect(r.findings.find((f) => f.code.endsWith("stale-response-overwrite"))).toMatchObject({ level: "bounded-model-checked", replayToken: expect.stringMatching(/^sp1_/) })
  })

  test("ignores in-memory style records and still reaches computed property reads on DOM nodes", async () => {
    const record = "interface Item {style:{width:number};offsetWidth: number}; function f(n:Item){for(let i=0; i<2; i++){n.style.width=i;console.log(n.offsetWidth)}}"
    const data = await audit({ "record.ts": record }, "jank", "record.ts")
    expect(data.findings).toHaveLength(0)
    expect(data.proved).toHaveLength(0)
    const dom = 'function f(n: HTMLElement){const prop="offset"+"Width";for(let i=0;i<2;i++){n.style.width=i+"px";console.log(n[prop])}}'
    const real = await audit({ "dom.ts": dom }, "jank", "dom.ts")
    expect(real.findings.some((f) => f.code.endsWith("forced-reflow-loop-cycle"))).toBe(true)
  })
})

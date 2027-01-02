import { expect, test } from "bun:test"
import { verifyHydration } from "../src/verify/hydration"
import { verifyReconcileHydration } from "../src/verify/deep/react-tree"

const parity = "react-hydration-nondeterministic-render"
const rule = "core/hydration-proof"
const ui = async (code: string) => verifyHydration(code, { fileName: "Panel.tsx" })

test("all successful return paths must resolve to the server renderer before excluding its JSX from hydration", async () => {
  const route = async (body: string, source = "next/og") =>
    ui(`
   import * as images from "${source}"
   const Picture=images.ImageResponse
   export async function Cover({show}:{show:boolean}){
     await request()
     if(show) return new Picture(<p>{new Date()}</p>)
     ${body}
   }
 `)
  const safe = await route("return new Picture(<main>{Date.now()}</main>)")
  expect(safe.findings).toEqual([])
  expect(safe.inconclusive).toEqual([])
  expect(safe.proved).toEqual(
    ["Panel.tsx:6 (Cover)", "Panel.tsx:7 (Cover)"].map((subject) =>
      expect.objectContaining({
        ruleId: rule,
        subject,
        level: "static-ir-proved",
        property: expect.stringContaining("Every normal return is a server ImageResponse"),
      })
    )
  )
  for (const unresolved of [await route("return <main>{Date.now()}</main>"), await route("return new Picture(<main/>)", "./renderer"), await route("")]) {
    expect(unresolved.proved).toEqual([])
    expect(unresolved.inconclusive).toContainEqual(expect.objectContaining({ subject: "Panel.tsx:Cover", ruleId: rule }))
  }
  const changed = await ui('import {ImageResponse as Picture} from "next/og";export function Cover(){return <p>{Date.now()}</p>}')
  expect(changed.findings).toContainEqual(
    expect.objectContaining({
      code: "hydration-clock-mismatch",
      severity: "error",
      level: "smt-proved",
      subject: "Panel.tsx:Cover",
      counterexample: expect.stringContaining('SSR "'),
    })
  )
  expect(changed.proved).toEqual([])
})

test("a nested component's clock ref has an independent payload proof only if no eager read or escape is reachable", async () => {
  const check = async (extra: string) =>
    ui(`
   import {useRef as cell,useEffect as later} from "react"
   function Ticker(){
     const clock=cell(Date.now())
     const alias=clock
     later(()=>{log(alias.current)},[])
     ${extra}
     return <div onClick={()=>log(clock.current)}>ready</div>
   }
   export function Panel(){ load(); return <Ticker/> }
 `)
  const safe = await check("alias.current=0")
  expect(safe.proved).toEqual([
    expect.objectContaining({
      ruleId: rule,
      level: "static-ir-proved",
      subject: "Panel.tsx:4 (Ticker)",
      property: expect.stringContaining("local React ref"),
      detail: expect.stringMatching(/1 aliases.*read in effect.*read in event|1 aliases.*read in event.*read in effect/),
    }),
  ])
  expect(safe.inconclusive.some((item) => item.subject === "Panel.tsx:Panel")).toBe(true)
  for (const behavior of [
    "return <p>{alias.current}</p>",
    "read({alias})",
    "read(clock)",
    "const run=()=>alias.current; run()",
    "return <Widget onClick={()=>log(clock.current)}/>",
  ]) {
    const exposed = await check(behavior)
    expect(exposed.proved, behavior).toEqual([])
    expect(exposed.inconclusive.length, behavior).toBeGreaterThan(0)
  }
  const active = await ui('import {useRef} from "react"; export function Meter(){const r=useRef(Date.now());const alias=r;return <p>{alias.current}</p>}')
  expect(active.findings).toContainEqual(
    expect.objectContaining({
      code: "hydration-clock-mismatch",
      subject: "Panel.tsx:Meter",
      severity: "error",
      level: "smt-proved",
      line: 1,
      counterexample: expect.stringContaining("CSR"),
    })
  )
  expect(active.proved).toEqual([])
})

test("fresh roots replace markup, while a hydration root compares its props to the paired server call", async () => {
  const compare = async (client: string, setup = 'const handle=document.getElementById("app"); const mount=handle') =>
    verifyReconcileHydration([
      { path: "Badge.tsx", code: "export function Badge({text}:{text:string}){return <b>{text}</b>}" },
      { path: "server.tsx", code: 'import {renderToString} from "react-dom/server"; import {Badge} from "./Badge"; export const html=renderToString(<Badge text="server"/>)' },
      { path: "client.tsx", code: `import {createRoot,hydrateRoot} from "react-dom/client"; import {Badge} from "./Badge";${setup};${client}` },
    ])
  const mismatch = await compare('hydrateRoot(mount,<Badge text="client"/>)')
  expect(mismatch.findings).toContainEqual(
    expect.objectContaining({
      code: parity,
      level: "static-ir-proved",
      component: "Badge",
      severity: "error",
      counterexample: expect.stringContaining('SSR "server", CSR "client"'),
    })
  )
  expect(mismatch.proved).toEqual([])
  const match = await compare('hydrateRoot(mount,<Badge text="server"/>)')
  expect(match.findings).toEqual([])
  expect(match.proved).toContainEqual(expect.objectContaining({ subject: "Badge (Badge.tsx:1)", level: "static-ir-proved", ruleId: "deep/react/" + parity }))
  const fresh = await compare('createRoot(mount).render(<Badge text="client"/>)')
  expect(fresh.findings).toEqual([])
  expect(fresh.proved.some((p) => p.ruleId === "deep/react/" + parity)).toBe(false)
  const unresolved = await compare('hydrateRoot(mount,<Badge text="server"/>)', 'const mount=locateRoot("app")')
  expect(unresolved.proved).toEqual([])
  expect(unresolved.findings).toContainEqual(expect.objectContaining({ code: parity, severity: "inconclusive", level: "unverified" }))
})

test("a closed indexed child compares literal JavaScript remainders including a negative dividend", async () => {
  const app = async (index: string) =>
    ui(`
   import {useRef} from "react"
   export function Panel(){
     const time=useRef(Date.now())
     const entries=["ok",time.current]
     return <b>{entries[${index}%entries.length]}</b>
   }
 `)
  const safe = await app("0")
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: rule, subject: "Panel.tsx:Panel", level: "static-ir-proved" }))
  const leak = await app("3")
  expect(leak.findings).toContainEqual(expect.objectContaining({ code: "hydration-clock-mismatch", severity: "error", subject: "Panel.tsx:Panel", level: "smt-proved" }))
  const negative = await app("-3")
  expect(negative.findings).toEqual([])
  expect(negative.proved).toContainEqual(expect.objectContaining({ ruleId: rule, subject: "Panel.tsx:Panel", level: "static-ir-proved" }))
})

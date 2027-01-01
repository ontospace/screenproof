import { expect, test } from "bun:test"
import { verifyEngineReceipt } from "../src/receipt"
import { verifyPingPong } from "../src/verify/deep/react-tree"

const rule = "deep/react/react-tree-ping-pong-divergence"

test("traces the state-changing effect even when another effect queues a bailout last", async () => {
  const source = (second: string) => [
    {
      path: "Status.tsx",
      code: `export function Status(){
    const [mode,change]=useState("ready")
    const [flag,mark]=useState(false)
    useEffect(()=>{
      if(mode==="ready") change("busy")
      else change("${second}")
    },[mode])
    useEffect(()=>{mark(false)},[mode])
    return <p>{mode}</p>
  }`,
    },
  ]
  const bad = await verifyPingPong(source("ready"))
  expect(bad.findings).toEqual([
    expect.objectContaining({ component: "Status", file: "Status.tsx", line: 5, level: "smt-proved", counterexample: expect.stringContaining("Status.tsx:6") }),
  ])
  expect(verifyEngineReceipt(bad.receipts[0], rule, ["smt"])).toMatchObject({ ok: true, meta: { status: "sat" } })
  expect(bad.proved).toEqual([])
  const safe = await verifyPingPong(source("busy"))
  expect(safe.findings).toEqual([])
  expect(verifyEngineReceipt(safe.receipts[0], rule, ["smt"])).toMatchObject({ ok: true, meta: { status: "unsat" } })
  expect(safe.proved[0]?.level).toBe("smt-proved")
  const unavailable = await verifyPingPong(source("ready"), { z3Path: "/nonexistent/z3" })
  expect(unavailable.findings).toEqual([expect.objectContaining({ line: 5, level: "bounded-model-checked" })])
  expect(unavailable.receipts).toEqual([])
})

test("requires nonnumeric fields to stay invariant before projecting a symbolic clamp", async () => {
  const source = (label: string) => [
    {
      path: "Page.tsx",
      code: `export function Page({limit}:{limit:number}){
    const [state,set] = useState({n:9,label:"first"})
    useEffect(()=>{
      if (state.n > limit) set({...state,n:limit,label:${label}})
      else if (state.label==="other") set({n:9,label:"first"})
    },[state,limit])
    return <p>{state.n}</p>
  }`,
    },
  ]
  const good = await verifyPingPong(source("state.label"))
  expect(good.findings).toEqual([])
  expect(good.proved[0]?.level).toBe("smt-proved")
  expect(verifyEngineReceipt(good.receipts[0], rule, ["smt"])).toMatchObject({ ok: true, meta: { status: "unsat" } })
  const bad = await verifyPingPong(source('"other"'))
  expect(bad.proved).toEqual([])
  expect(bad.findings).toContainEqual(expect.objectContaining({ severity: "error", level: "bounded-model-checked", counterexample: expect.stringContaining("limit=") }))
})

import { expect, test } from "bun:test"
import { verifyIdentityLeak, verifyReconcileHydration, type ReactTreeDeepOptions } from "../src/verify/deep/react-tree"

const mode = "controlled-uncontrolled-transition"
const position = "react-index-key-stateful-list"
const file = "History.tsx"
const source = (body: string) => [{ path: file, code: 'import {useState,useReducer,useRef,useEffect,useCallback} from "react"\n' + body }]
const run = async (body: string, opts?: ReactTreeDeepOptions) => verifyIdentityLeak(source("export function App(){" + body + "}"), opts)
const counter = (advance: string, danger: string, extra = "", start = "0") =>
  "const [n,set]=useState(" +
  start +
  ");" +
  extra +
  ';return <section><button id="advance" onClick={()=>{' +
  advance +
  "}}/><input value={" +
  danger +
  '?"x":undefined}/></section>'
const key = "deep/react/" + mode
const error = (result: Awaited<ReturnType<typeof run>>) => {
  const failure = result.findings.find((f) => f.code === mode && f.severity === "error")
  expect(failure).toMatchObject({ file, line: 2, component: "App", level: "smt-proved" })
  expect(result.proved.some((p) => p.ruleId === key)).toBe(false)
  return failure!
}
const proved = (result: Awaited<ReturnType<typeof run>>, detail: string) => {
  expect(result.findings).toEqual([])
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: key, subject: "App (History.tsx:2)", level: "smt-proved", detail: expect.stringContaining(detail) }))
  expect(result.receipts).toContainEqual(expect.objectContaining({ ruleId: key, engine: "model-checker", status: "checked" }))
}
const click = "onClick (#advance)"

test("a delayed failure includes every dispatch and terminates at its first bad commit", async () => {
  const found = error(await run(counter("set(n+1)", "n===258")))
  expect(found.witness).toEqual(Array(258).fill(click))
  expect(found.counterexample).toEndWith(click + " -> render controlled.")
}, 15000)

test("a branching graph records the shortest ordered trace and folds return edges", async () => {
  const machine = (last: string) =>
    'const [s,set]=useState("a");return <section><button id="L" onClick={()=>set(s==="a"?"b":s==="c"?"d":"a")}/><button id="R" onClick={()=>set(s==="b"?"c":s==="d"?"e":"a")}/><input value={s==="' +
    last +
    '"?"x":undefined}/></section>'
  expect(error(await run(machine("e"))).witness).toEqual(["onClick (#L)", "onClick (#R)", "onClick (#L)", "onClick (#R)"])
  proved(await run(machine("f")), "5 distinct states")
})

test("complete coverage requires an empty frontier or an inductive certificate", async () => {
  const rotate = counter("set((n+1)%15)", "n===15")
  proved(await run(rotate), "15 distinct states")
  const partial = await run(rotate, { maxEventStates: 3 })
  expect(partial.findings).toContainEqual(
    expect.objectContaining({ file, line: 2, component: "App", code: mode, severity: "inconclusive", message: expect.stringContaining("maxEventStates=3") })
  )
  expect(partial.proved.some((row) => row.ruleId === key)).toBe(false)
  expect(partial.checked).toContainEqual(expect.objectContaining({ ruleId: key, incomplete: true, level: "unverified" }))
  expect(partial.receipts.some((r) => r.engine === "model-checker" && r.ruleId === key)).toBe(false)
})

test("unbounded dispatch counts can close with a binary64 invariant", async () => {
  const increasing = await run(counter("set(n+1)", "n<0"), { maxEventStates: 3 })
  proved(increasing, "Induction proved closure")
  expect(increasing.receipts).toContainEqual(expect.objectContaining({ ruleId: key, engine: "interval", status: "proved" }))
  // Each step is rounded, including overflow. Infinity * 0 yields NaN,
  // which refutes the tempting nonnegative invariant.
  const nan = await run(counter("set(n===Infinity?n*0:n*2)", "n!==n", "", "1e307"))
  expect(error(nan).witness).toEqual(Array(6).fill(click))
})

test("a new field is tracked after it first mounts and a ref can change between commits", async () => {
  const delayed = 'const [n,set]=useState(0);return <><button onClick={()=>set((n+1)%8)}/>{n>=3?<input value={n>=5?"x":undefined}/>:null}</>'
  expect(error(await run(delayed)).witness).toEqual(Array(5).fill("onClick"))
  const ref = (max: number) => counter("ref.current=(ref.current+1)%" + max + ";if(ref.current===4)set(1)", "n===1", "const ref=useRef(0)")
  const bad = error(await run(ref(5)))
  expect(bad.witness).toEqual(Array(4).fill(click))
  expect(bad.counterexample).not.toContain("commit")
  proved(await run(ref(4)), "4 distinct states")
})

test("a host event settles the causal effect queue before the next dispatch", async () => {
  const work = counter("set(n+1)", "n===6", "useEffect(()=>{if(n>0 && n<6)set(n+1)},[n])")
  expect(error(await run(work)).witness).toEqual([click, ...Array(5).fill("effect update")])
})

test("late reorders of newly mounted rows compare the actual retained hosts", async () => {
  const reorder = (stable: boolean) =>
    source(
      "export function List(){const [n,set]=useState(0);return <section><button onClick={() => set((n+1)%9)}/>{n>=2?(n>=6?[2,1]:[1,2]).map((item,i)=><input key={" +
        (stable ? "item" : "i") +
        "} defaultValue={item}/>):null}</section>}"
    )
  const moved = await verifyReconcileHydration(reorder(false))
  expect(moved.findings).toContainEqual(
    expect.objectContaining({
      file,
      line: 2,
      component: "List",
      code: position,
      severity: "error",
      level: "smt-proved",
      counterexample: expect.stringMatching(/position 0 .*onClick( -> commit -> onClick){5} -> position 1/),
    })
  )
  const safe = await verifyReconcileHydration(reorder(true))
  expect(safe.findings).toEqual([])
  expect(safe.proved).toContainEqual(
    expect.objectContaining({ ruleId: "deep/react/" + position, subject: "List (History.tsx:2)", detail: expect.stringContaining("9 distinct states") })
  )
  const partial = await verifyReconcileHydration(reorder(true), { maxEventStates: 7 })
  expect(partial.findings).toContainEqual(expect.objectContaining({ file, line: 2, component: "List", code: position, severity: "inconclusive" }))
  expect(partial.proved.some((p) => p.ruleId === "deep/react/" + position)).toBe(false)
})

import { expect, test } from "bun:test"
import { verifyConcurrent, verifyPingPong } from "../src/verify/deep/react-tree"

const feedback = "react-tree-ping-pong-divergence"
const retry = "concurrent-use-promise-livelock"
const input = (code: string) => [{ path: "Cache.tsx", code }]
const symbols = 'import {useState,useMemo,useCallback,useEffect,use,Suspense} from "react"'
const row = 'import {c as allocate} from "react/compiler-runtime"'
const sentinel = 'Symbol.for("react.memo_cache_sentinel")'

test("memo hooks and generated cache rows retain committed values and invalidate changing dependencies", async () => {
  const check = async (expression: string, changing: boolean) => {
    const report = await verifyPingPong(
      input(`${symbols}
      ${row}
      export function Toggle(){
        const [on,set]=useState(false)
        ${expression}
        useEffect(()=>{set(x=>!x)},[token])
        return <output>{on?"on":"off"}</output>
      }`)
    )
    if (changing) {
      expect(report.findings).toContainEqual(
        expect.objectContaining({
          severity: "error",
          code: feedback,
          level: "bounded-model-checked",
          component: "Toggle",
          counterexample: expect.stringMatching(/false -> true.*true -> false/),
        })
      )
      expect(report.proved.some((c) => c.ruleId === "deep/react/" + feedback)).toBe(false)
    } else {
      expect(report.findings).toEqual([])
      expect(report.proved).toContainEqual(
        expect.objectContaining({
          ruleId: "deep/react/" + feedback,
          subject: "Toggle (Cache.tsx:3)",
          level: "bounded-model-checked",
        })
      )
    }
  }
  for (const changing of [false, true]) {
    for (const name of ["useMemo", "useCallback"]) await check(`const token=${name}(()=>({}),[${changing ? "on" : ""}]);`, changing)
    // Separate cache rows and an aliased slot. A fresh row copies the old
    // object identity unless the actual dependency guard invalidates it.
    await check(
      `
       const first=allocate(1), cells=allocate(41), alias=cells
       if(first[0]===${sentinel}) first[0]=1
       if(${changing ? "alias[0]!==on" : "alias[0]===" + sentinel}) {
         cells[0]=on; alias[40]={value:first[0]}
       }
       const token=cells[40]
    `,
      changing
    )
  }
}, 30000)

test("a fresh initial mount retry can discard uncommitted memo, callback and generated caches", async () => {
  const run = async (body: string, stable: boolean) => {
    const result = await verifyConcurrent(
      input(`${symbols}
      ${row}
      const shared=Promise.resolve(7)
      const requests=new Map()
      function Read(){ ${body}
        return <p>{use(request)}</p>
      }
      export function App(){return <Suspense fallback="loading"><Read/></Suspense>}`)
    )
    if (stable) {
      expect(result.findings).toEqual([])
      expect(result.proved).toContainEqual(
        expect.objectContaining({
          ruleId: "deep/react/" + retry,
          subject: "Read (Cache.tsx:6)",
          level: "smt-proved",
          detail: expect.stringContaining("discarding uncommitted caches"),
        })
      )
    } else {
      expect(result.findings).toContainEqual(
        expect.objectContaining({
          code: retry,
          severity: "error",
          component: "Read",
          level: "smt-proved",
          counterexample: expect.stringContaining("restart before commit"),
        })
      )
      expect(result.proved.some((p) => p.ruleId === "deep/react/" + retry)).toBe(false)
    }
    expect(result.receipts).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + retry, engine: "bayleaf", projection: stable ? "holds" : "violated" }))
  }
  for (const stable of [true, false]) {
    const value = stable ? "shared" : "Promise.resolve(7)"
    await run(`const request=useMemo(()=>${value},[])`, stable)
    await run(`const callback=useCallback(()=>7,[]); if(!requests.has(callback)) requests.set(callback,${value}); const request=requests.get(callback)`, stable)
    await run(`const $=allocate(1); if($[0]===${sentinel}) $[0]=${value}; const request=$[0]`, stable)
  }
}, 30000)

test("retry starts from the prefix at the actual suspended read", async () => {
  const check = async (early: boolean) =>
    verifyConcurrent(
      input(`${symbols}
    let saved
    function Read(){
      if (!saved) saved=Promise.resolve(7)
      const input=saved
      ${early ? "saved=undefined" : ""}
      const value=use(input)
      ${early ? "" : "saved=undefined"}
      return <output>{value}</output>
    }
    export function App(){return <Suspense fallback="wait"><Read/></Suspense>}`)
    )
  const evict = await check(true)
  expect(evict.findings).toContainEqual(expect.objectContaining({ code: retry, severity: "error", line: 7, level: "smt-proved" }))
  const preserve = await check(false)
  expect(preserve.findings).toEqual([])
  expect(preserve.proved).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + retry, subject: "Read (Cache.tsx:7)", level: "smt-proved" }))
}, 30000)

test("symbolic cache sizes and an exhausted state budget cannot certify a feedback loop", async () => {
  const check = async (size: string) =>
    verifyPingPong(
      input(`${symbols}
    import * as compiler from "react/compiler-runtime"
    export function Panel({width}:{width:number}){
      const $=compiler.c(${size});const [count,set]=useState(0)
      if ($[0]===${sentinel}) $[0]={}
      useEffect(()=>{set(n=>n+1)},[$[0]])
      return <output>{count}</output>
    }`),
      { maxStateCells: 30000 }
    )
  for (const size of ["width", "40000"]) {
    const report = await check(size)
    expect(report.proved.some((c) => c.ruleId === "deep/react/" + feedback)).toBe(false)
    expect(report.checked).toContainEqual(expect.objectContaining({ ruleId: "deep/react/" + feedback, level: "unverified", incomplete: true }))
  }
})

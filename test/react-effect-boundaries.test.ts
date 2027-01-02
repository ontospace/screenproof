import { test, expect } from "bun:test"
import { verifyReactComponent } from "../src/verify/react"

const counter = (n: number, timed = false) => `import {useEffect,useState} from "react"
export function Countdown() {
 const [n,setN]=useState(${n})
 useEffect(()=>{
   if(n>0) {
     ${timed ? "const id=setTimeout(()=>setN(n-1),100);return ()=>clearTimeout(id)" : "setN(n-1)"}
   }
 },[n])
 return <div>{n}</div>
}`

test("a decreasing rank alone cannot discharge the render budget", async () => {
  const long = await verifyReactComponent(counter(53), { maxBmcDepth: 4 })
  expect(long.termination).toMatchObject({ status: "fail", depth: 53, cycle: ["n"] })
  expect(long.findings).toContainEqual(expect.objectContaining({ code: "effect-infinite-loop", line: 6, severity: "error" }))
  const boundary = await verifyReactComponent(counter(52), { maxBmcDepth: 4 })
  expect(boundary.termination).toMatchObject({ status: "proved", reason: "ranking-function" })
})
test("deferred commits do not accumulate synchronous depth", async () => {
  const spaced = await verifyReactComponent(counter(65, true))
  expect(spaced.termination).toMatchObject({ status: "proved", reason: "fixed-point" })
  const started = `import {useEffect,useState} from "react"
 export function Later() {
   const [n,setN]=useState(0)
   const [armed,arm]=useState(false)
   useEffect(()=>{ const id=setTimeout(()=>arm(true),50);return ()=>clearTimeout(id) },[])
   useEffect(()=>{
      if(!armed)return
      arm(true)
      setN(x=>x+1)
   },[armed,n])
   return <p>{n}</p>
 }`
  const loop = await verifyReactComponent(started)
  expect(loop.termination).toMatchObject({ status: "fail", depth: 53, cycle: ["n"] })
  expect(loop.findings).toContainEqual(expect.objectContaining({ code: "effect-infinite-loop", line: 9, severity: "error" }))
  const fixed = await verifyReactComponent(started.replace("setN(x=>x+1)", "if(n<52)setN(x=>x+1)"))
  expect(fixed.termination.status).toBe("proved")
})

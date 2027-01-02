import { expect, test } from "bun:test"
import { verifyReactComponent } from "../src/verify/react"

const schedule = async (dependency: string) =>
  verifyReactComponent(`
  import {useEffect, useState} from 'react'
  export function Meter() {
    const [poll, setPoll] = useState(0)
    const [progress, setProgress] = useState(0)
    useEffect(() => {
      setPoll(n=>n+1)
      setProgress(Math.round(Math.min(90, 10+poll*8)))
    }, [${dependency}])
    return <progress value={progress} />
  }
`)
test("capping an output cannot stop a cascade driven by a separate counter", async () => {
  const hot = await schedule("poll")
  expect(hot.termination).toMatchObject({ status: "fail", depth: 53, cycle: ["poll"] })
  expect(hot.findings).toContainEqual(expect.objectContaining({ line: 7, code: "effect-infinite-loop", severity: "error", level: "bounded-model-checked" }))
  const cold = await schedule("poll < 12 ? poll : 12")
  expect(cold.termination).toMatchObject({ status: "proved", reason: "fixed-point" })
  expect(cold.findings.filter((x) => x.severity === "error")).toEqual([])
})
test("round, min and max retain negative zero, and NaN stops a SameValue update", async () => {
  const run = async (next: string) =>
    verifyReactComponent(`import {useState, useEffect} from "react"
  export function C(){ const [x,setX]=useState(0)
    useEffect(()=>{setX(${next})},[x])
    return <p>{x}</p>
  }`)
  const cycle = await run("Object.is(x,0) ? Math.min(Math.round(-0.1),0) : Math.max(-0,+0)")
  expect(cycle.termination).toMatchObject({ status: "fail", cycle: ["x"] })
  const steady = await run("Math.max(NaN,x)")
  expect(steady.termination).toMatchObject({ status: "proved", reason: "fixed-point" })
})

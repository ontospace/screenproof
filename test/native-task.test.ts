import { expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { join } from "node:path"
import { hasUnsettledSolverTasks, runNativeTask } from "../src/verify/native-task"
import { runNodeSmt2 } from "../src/verify/bayleaf-node"

test("pre-cancelled work never starts and a stale result cannot replace an abort", async () => {
  const ctrl = new AbortController()
  let calls = 0
  let complete!: (status: string) => void
  let own: AbortSignal | undefined
  const first = runNativeTask(
    (signal) => {
      own = signal
      calls++
      return new Promise<string>((resolve) => {
        complete = resolve
      })
    },
    15000,
    ctrl.signal
  )
  ctrl.abort()
  expect(await first).toEqual({ ok: false, aborted: true })
  expect(own?.aborted).toBe(true)
  expect(await runNativeTask(async () => ++calls, 1000, ctrl.signal)).toEqual({ ok: false, aborted: true })
  expect(calls).toBe(1)
  expect(hasUnsettledSolverTasks()).toBe(true)
  complete("unsat")
  await Promise.resolve()
  expect(hasUnsettledSolverTasks()).toBe(false)
})
test("a solver deadline cancels just that request and late native errors are consumed", async () => {
  let cancelled = false
  const timed = await runNativeTask(
    (signal) =>
      new Promise<never>((_, reject) => {
        signal.addEventListener(
          "abort",
          () => {
            cancelled = true
            reject(Error("cancelled"))
          },
          { once: true }
        )
      }),
    15
  )
  expect(timed).toEqual({ ok: false, aborted: false })
  expect(cancelled).toBe(true)
  expect(hasUnsettledSolverTasks()).toBe(false)
  expect(await runNativeTask(async (signal) => !signal.aborted, 250)).toEqual({ ok: true, value: true })
})
test("startup failure detaches the cancellation listener", async () => {
  const ctrl = new AbortController()
  const failed = runNativeTask(
    () => {
      throw new Error("bad start")
    },
    60000,
    ctrl.signal
  )
  await expect(failed).rejects.toThrow("bad start")
  ctrl.abort()
  expect(hasUnsettledSolverTasks()).toBe(false)
})
test("a standalone command flushes its complete receipt even if a cancelled native job retains the event loop", () => {
  const program = [
    'import {runNativeTask} from "./src/verify/native-task.ts"',
    'import {finishCommand} from "./src/bin/solver-shutdown.ts"',
    "setInterval(()=>{},60000)",
    "const result=await runNativeTask(()=>new Promise(()=>{}),10)",
    'process.stdout.write(JSON.stringify({result,payload:"x".repeat(1024*512)}))',
    "await finishCommand(130)",
  ].join("\n")
  const child = spawnSync(process.execPath, ["-e", program], { cwd: join(import.meta.dir, ".."), encoding: "utf8", timeout: 10_000, maxBuffer: 2 ** 20 })
  expect(child.error).toBeUndefined()
  expect(child.status).toBe(130)
  const json = JSON.parse(child.stdout)
  expect(json.result).toEqual({ ok: false, aborted: false })
  expect(json.payload.length).toBe(1024 * 512)
}, 15_000)
test("pre-abort cannot turn a true result into evidence, and the next native SMT call remains usable", async () => {
  const script = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (> x 3))\n(check-sat)\n"
  const ctrl = new AbortController()
  ctrl.abort()
  const first = await runNodeSmt2(script, { signal: ctrl.signal })
  expect(first).toMatchObject({ status: "timeout", reason: "z3 aborted by caller signal" })
  expect(await runNodeSmt2(script, { timeoutMs: 3000 })).toMatchObject({ status: "sat" })
})

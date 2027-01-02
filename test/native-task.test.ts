import { expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { join } from "node:path"
import { hasUnsettledSolverTasks, runNativeTask } from "../src/verify/native-task"
import { runNodeSmt2 } from "../src/verify/bayleaf-node"
import { proveDafnyWithBayleaf } from "../src/verify/bayleaf"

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
test("a cancelled worker holds its slot through native cleanup, including late errors", async () => {
  const ctrl = new AbortController()
  let reject!: (reason: Error) => void
  const cancelled = runNativeTask(
    () =>
      new Promise<never>((_, fail) => {
        reject = fail
      }),
    15000,
    ctrl.signal
  )
  ctrl.abort()
  expect(await cancelled).toEqual({ ok: false, aborted: true })
  const calls: string[] = []
  const enqueue = (name: string) => runNativeTask(async () => calls.push(name), 15000)
  const first = enqueue("first")
  expect(calls).toEqual([])
  // A separate free slot still serves the oldest request.
  const second = enqueue("second")
  expect(await first).toEqual({ ok: true, value: 1 })
  expect(calls).toEqual(["first"])
  reject(new Error("cancelled"))
  expect(await second).toEqual({ ok: true, value: 2 })
  expect(calls).toEqual(["first", "second"])
  expect(hasUnsettledSolverTasks()).toBe(false)
})
test("a deadline or caller abort while waiting for cleanup never launches a solve", async () => {
  let finish!: () => void
  const deadline = runNativeTask(
    () =>
      new Promise<void>((done) => {
        finish = done
      }),
    10
  )
  expect(await deadline).toEqual({ ok: false, aborted: false })
  let calls = 0
  const ctrl = new AbortController()
  const stopped = runNativeTask(async () => ++calls, 15000, ctrl.signal)
  ctrl.abort()
  expect(await stopped).toEqual({ ok: false, aborted: true, queued: true })
  expect(await runNativeTask(async () => ++calls, 15)).toEqual({ ok: false, aborted: false, queued: true })
  finish()
  await Promise.resolve()
  expect(calls).toBe(0)
  expect(hasUnsettledSolverTasks()).toBe(false)
})
test("a waiting native proof reports the deadline and cannot produce a receipt", async () => {
  const source = "lemma Fresh(x: int) ensures x + 1 > x {}"
  const previous = new AbortController()
  let finish!: () => void
  const abandoned = runNativeTask(
    () =>
      new Promise<void>((done) => {
        finish = done
      }),
    15000,
    previous.signal
  )
  previous.abort()
  await abandoned
  try {
    const blocked = await proveDafnyWithBayleaf(source, { backend: "native", timeoutMs: 20 })
    expect(blocked).toMatchObject({ status: "timeout", members: [], assertionCount: 0 })
    expect(blocked.reason).toContain("waiting for a cancelled native worker to stop")
    expect(blocked.receipt).toBeUndefined()
  } finally {
    finish()
  }
  const fresh = await proveDafnyWithBayleaf(source, { backend: "native", timeoutMs: 3000 })
  expect(fresh).toMatchObject({ status: "verified", backendUsed: "native" })
  expect(fresh.receipt).toBeDefined()
  const bad = await proveDafnyWithBayleaf(source.replace("1", "0"), { backend: "native", timeoutMs: 3000 })
  expect(bad.status).toBe("sat")
  expect(bad.receipt).toBeUndefined()
}, 15000)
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

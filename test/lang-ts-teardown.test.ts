import { afterAll, expect, test } from "bun:test"
import { EventEmitter } from "node:events"
import { closeApiBounded, closeCompiler, CompilerLostError, compilerApi, isApiClosing, parseSource } from "../src/lang/ts/client"
import { syntax } from "../src/standard/syntax"

afterAll(closeCompiler)

test("closeCompiler does not poison the process for subsequent parses", async () => {
  const first = await parseSource("first.ts", "export const a = 1")
  expect(first.statements).toHaveLength(1)
  await closeCompiler()
  const second = await parseSource("second.ts", "export const b = 2")
  expect(second.statements).toHaveLength(1)
})

test("closeCompiler marks the closing generation and rejects in-flight requests without respawning", async () => {
  const { api } = await compilerApi()
  expect(isApiClosing(api)).toBe(false)
  const pending = parseSource("inflight.ts", "export const c = 3")
  const closing = closeCompiler()
  expect(isApiClosing(api)).toBe(true)
  await closing
  try {
    const file = await pending
    // Request may have already completed before stdin closed; if so it must be valid.
    expect(file.statements).toHaveLength(1)
  } catch (err) {
    expect(err).toBeInstanceOf(CompilerLostError)
  }
  // Subsequent call after shutdown starts a fresh, non-closing generation cleanly.
  const next = await compilerApi()
  expect(next.api).not.toBe(api)
  expect(isApiClosing(next.api)).toBe(false)
  expect((await parseSource("after.ts", "export const d = 4")).statements).toHaveLength(1)
})

test("closeApiBounded force-kills a stuck child process that ignores stdin EOF", async () => {
  const proc = Object.assign(new EventEmitter(), {
    exitCode: null as number | null,
    signalCode: null as NodeJS.Signals | null,
    killedWith: undefined as NodeJS.Signals | number | undefined,
    stdin: { end: () => undefined, ref: () => undefined, unref: () => undefined },
    stdout: { ref: () => undefined, unref: () => undefined },
    kill(signal?: NodeJS.Signals | number) {
      proc.killedWith = signal
      proc.signalCode = (typeof signal === "string" ? signal : "SIGKILL") as NodeJS.Signals
      proc.emit("exit")
      return true
    },
  })
  const fakeApi = {
    client: {
      process: proc,
      apiRequest: async () => undefined,
      apiRequestBinary: async () => undefined,
    },
    close: async () => undefined,
  } as unknown as Parameters<typeof closeApiBounded>[0]

  const t0 = Date.now()
  await closeApiBounded(fakeApi, 40)
  const elapsed = Date.now() - t0
  expect(proc.killedWith).toBe("SIGKILL")
  expect(elapsed).toBeLessThan(1000)
})

test("syntax.inspect reports explicit inconclusive parse-error when cancelled before scanning", async () => {
  const controller = new AbortController()
  controller.abort()
  const report = await syntax.inspect({
    project: {
      rootDir: "/proj",
      files: ["a.ts", "b.ts"],
      readFile: () => "export const x = 1",
    },
    enabledRuleIds: new Set(["core/parse-error"]),
    signal: controller.signal,
  })
  expect(report.findings).toHaveLength(1)
  expect(report.findings[0]!.code).toBe("core/parse-error")
  expect(report.findings[0]!.severity).toBe("inconclusive")
  expect(report.findings[0]!.message).toContain("cancelled")
})

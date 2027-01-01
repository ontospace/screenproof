import { describe, expect, test } from "bun:test"
import { extractEffectPipelines } from "../src/frameworks/effect/extract"
import { verifyEffectPipelineWithBayleaf } from "../src/frameworks/effect/compose"
import { effectFrameworkPlugin } from "../src/frameworks/effect/plugin"
import { runEffectModel } from "../src/frameworks/effect/machine"
import { findBayleafBinary } from "../src/verify/bayleaf"

const path = "src/effects.ts"
const effectRule = "screenproof/effect-kernel-pipeline-effect"
const streamRule = "screenproof/effect-kernel-pipeline-stream"
const missingLayer = "effect/missing-layer-dependency"
const unguardedStream = "effect/unguarded-stream"

const verify = async (code: string, extra = {}) =>
  effectFrameworkPlugin.verify({
    codeFiles: [{ path, code }],
    tsxFiles: [],
    allProjectPaths: [path],
    ...extra,
  })

const claim = (out: Awaited<ReturnType<typeof verify>>, rule: string, name: string): boolean =>
  out.proved.some((p) => p.ruleId === rule && p.subject.endsWith(` ${name}`) && p.level === "bounded-model-checked")

describe("Effect project operator lowering", () => {
  test("Layer dependencies follow nested inputs and exported aliases, not unrelated definitions", async () => {
    const out = await verify(`
import { Context as C, Effect as Fx, Layer as L } from "effect"
const { runPromise: run } = Fx
class database extends C.Service<database, { ready: boolean }>()("infra/db") {}
class client extends C.Service<client, { ready: boolean }>()("infra/client") {}
const live = L.succeed(database, { ready: true })
const clientLive = L.effect(client, Fx.gen(function* () { return yield* database }))
const requireClient = Fx.gen(function* () { return yield* client })
const nested = run(requireClient.pipe(Fx.provide(clientLive.pipe(L.provide(live)))))
const merged = run(requireClient.pipe(Fx.provide(L.mergeAll(clientLive, live))))
const later = run(requireClient)
const direct = run(Fx.provideService(requireClient, client, { ready: true }))
const alias = direct
export function shadowed() {
  const Fx = { runPromise: (input: string) => input }
  return Fx.runPromise("locally owned, no Effect runtime")
}
`)
    expect(claim(out, missingLayer, "nested")).toBe(true)
    expect(claim(out, missingLayer, "direct")).toBe(true)
    expect(out.findings.filter((f) => f.code === missingLayer && f.severity === "warning").map((f) => f.meta?.subject)).toEqual(["merged", "later"])
    expect(out.findings.find((f) => f.meta?.subject === "merged")?.counterexample).toContain("infra/db")
    expect(out.proved.some((p) => p.subject.endsWith(" shadowed"))).toBe(false)
    expect(out.proved.every((p) => p.ruleId !== undefined)).toBe(true)
  })

  test("a runtime on one branch does not turn an adjacent lazy branch into a runtime call", async () => {
    const out = await verify(`
import { Context, Effect as E } from "effect"
class Token extends Context.Service<Token, { id: string }>()("lazy/auth") {}
const need = E.gen(function* () { return yield* Token })
const optionallyRun = (active: boolean) => active ? E.runPromise(E.succeed(1)) : need
const actuallyRun = E.runPromise(need)
const observedFailure = E.runPromiseExit(E.fail("handled by Exit"))
`)
    expect(out.findings.filter((item) => item.code === missingLayer).map((item) => item.meta?.subject)).toEqual(["actuallyRun"])
    expect(claim(out, effectRule, "observedFailure")).toBe(true)
  })

  test("binds the same Context tag across project-local imports", async () => {
    const files = [
      {
        path: "src/tag.ts",
        code: `import { Context, Effect } from "effect"
export class Token extends Context.Service<Token, { value: string }>()("service/token") {}
export const needed = Effect.gen(function* () { return yield* Token })`,
      },
      {
        path: "src/use.ts",
        code: `import { Effect as Runtime } from "effect"
import { Token as Renamed, needed as operation } from "./tag"
export const success = Runtime.runPromise(operation.pipe(Runtime.provideService(Renamed, { value: "a" })))
export const failure = Runtime.runPromise(operation)`,
      },
    ]
    const out = await effectFrameworkPlugin.verify({ codeFiles: files, tsxFiles: [], allProjectPaths: files.map((f) => f.path), onlyFiles: new Set(["src/use.ts"]) })
    expect(claim(out, missingLayer, "success")).toBe(true)
    expect(out.findings.find((f) => f.code === missingLayer)?.meta?.subject).toBe("failure")
  })

  test("interruption closes matched listener identities and does not count unrelated finalizers", async () => {
    const out = await verify(`
import { Effect, Stream } from "effect"
const noop = () => {}
const other = () => {}
export const guarded = (target: EventTarget) => Stream.callback(() =>
  Effect.acquireRelease(
    Effect.sync(() => target.addEventListener("tick", noop)),
    () => Effect.sync(() => target.removeEventListener("tick", noop))
  )
).pipe(Stream.runDrain)
export const unguarded = (target: EventTarget) => Stream.callback(() =>
  Effect.acquireRelease(
    Effect.sync(() => target.addEventListener("tick", noop)),
    () => Effect.sync(() => target.removeEventListener("tick", other))
  )
).pipe(Stream.runDrain)
export const builtin = (target: EventTarget) => Stream.fromEventListener(target, "tick").pipe(Stream.runDrain)
`)
    expect(claim(out, unguardedStream, "guarded")).toBe(true)
    expect(claim(out, unguardedStream, "builtin")).toBe(true)
    const error = out.findings.find((f) => f.code === unguardedStream)
    expect(error?.severity).toBe("warning")
    expect(error?.meta?.subject).toBe("unguarded")
    expect(error?.counterexample).toContain("request interruption")
    expect(error?.counterexample).toContain("removeEventListener")
  })

  test("separate fiber identities, lexical shadowing, and automatic child cleanup", async () => {
    const out = await verify(`
import { Effect, Fiber } from "effect"
const automatic = Effect.runPromise(Effect.forkChild(Effect.never))
const scoped = Effect.runPromise(Effect.scoped(Effect.forkScoped(Effect.never)))
const lackingScope = Effect.runPromise(Effect.forkScoped(Effect.never))
const balanced = Effect.runPromise(Effect.gen(function* () {
  const first = yield* Effect.forkDetach(Effect.never)
  const copy = first
  {
    const first = yield* Effect.forkDetach(Effect.never)
    yield* Fiber.interrupt(first)
  }
  yield* Fiber.interrupt(copy)
}))
const leak = Effect.runPromise(Effect.gen(function* () {
  const first = yield* Effect.forkDetach(Effect.never)
  yield* Effect.forkDetach(Effect.never)
  yield* Fiber.interrupt(first)
  yield* Fiber.interrupt(first)
}))
`)
    for (const name of ["automatic", "scoped", "balanced"]) expect(claim(out, effectRule, name)).toBe(true)
    const failures = out.findings.filter((f) => f.code === effectRule && f.severity === "error")
    expect(failures.map((f) => f.meta?.subject)).toEqual(["lackingScope", "leak"])
    expect(failures[1]?.message).toContain("detached fiber")
    expect(failures[1]?.counterexample).toContain("Fiber.interrupt")
  })

  test("explicit scopes do not masquerade as ambient resources", async () => {
    const out = await verify(`
import { Effect, Scope, Fiber } from "effect"
const safe = Effect.runPromise(Effect.scopedWith((scope) => Effect.gen(function* () {
  yield* Scope.addFinalizer(scope, Effect.void)
  const child = yield* Effect.forkIn(Effect.never, scope)
  yield* Fiber.interrupt(child)
})))
const unsafe = Effect.runPromise(Effect.scopedWith((_scope) => Effect.forkScoped(Effect.never)))
`)
    expect(claim(out, effectRule, "safe")).toBe(true)
    expect(out.findings.find((item) => item.meta?.subject === "unsafe")?.message).toContain("requires an open Scope")
  })

  test("queue, deferred, and semaphore waits model capacity, lexical aliasing, and interleavings", async () => {
    const out = await verify(`
import { Effect as E, Queue, Deferred, Semaphore } from "effect"
const safeQueue = E.gen(function* () {
  const q = yield* Queue.bounded(1)
  const alias = q
  yield* E.all([Queue.take(q), Queue.offer(alias, 1)], { concurrency: 2 })
})
const stuckQueue = E.gen(function* () {
  const q = yield* Queue.bounded(1)
  const other = yield* Queue.bounded(1)
  yield* E.all([Queue.take(q), Queue.offer(other, 1)], { concurrency: 2 })
})
const closedQueue = E.gen(function* () {
  const q = yield* Queue.bounded(1)
  yield* Queue.shutdown(q)
  yield* Queue.take(q)
})
const safeDeferred = E.gen(function* () {
  const d = yield* Deferred.make()
  yield* E.all([Deferred.await(d), Deferred.succeed(d, true)], { concurrency: 2 })
})
const stuckDeferred = E.gen(function* () {
  const d = yield* Deferred.make()
  const other = yield* Deferred.make()
  yield* E.all([Deferred.await(d), Deferred.succeed(other, true)], { concurrency: 2 })
})
const twoLocks = E.gen(function* () {
  const outer = yield* Semaphore.make(1)
  const inner = yield* Semaphore.make(1)
  yield* outer.withPermits(1)(inner.withPermits(1)(E.void))
})
const reentrant = E.gen(function* () {
  const lock = yield* Semaphore.make(1)
  const alias = lock
  yield* lock.withPermits(1)(alias.withPermits(1)(E.void))
})
`)
    for (const name of ["safeQueue", "closedQueue", "safeDeferred", "twoLocks"]) expect(claim(out, effectRule, name)).toBe(true)
    expect(out.findings.filter((f) => f.code === effectRule && f.severity === "error").map((f) => [f.meta?.subject, f.meta?.check])).toEqual([
      ["stuckQueue", "queue-progress"],
      ["stuckDeferred", "deferred-progress"],
      ["reentrant", "semaphore-progress"],
    ])
  })

  test("a yielded read/write pair can race while atomic updates remain isolated", async () => {
    const out = await verify(`
import { Effect as E, Ref } from "effect"
const increment = (n: number) => n + 1
const conflict = E.gen(function* () {
  const ref = yield* Ref.make(0)
  yield* E.all([
    E.gen(function* () {
      const old = yield* Ref.get(ref)
      yield* E.yieldNow
      const incremented = old + 1
      yield* Ref.set(ref, incremented)
    }),
    Ref.update(ref, increment),
  ], { concurrency: 2 })
})
const atomic = E.gen(function* () {
  const ref = yield* Ref.make(0)
  yield* E.all([Ref.update(ref, increment), Ref.update(ref, increment)], { concurrency: 2 })
})
const readOnly = E.gen(function* () {
  const ref = yield* Ref.make(0)
  yield* E.all([Ref.get(ref), Ref.set(ref, 1)], { concurrency: 2 })
})
`)
    expect(claim(out, effectRule, "atomic")).toBe(true)
    expect(claim(out, effectRule, "readOnly")).toBe(true)
    expect(out.findings.find((f) => f.meta?.subject === "conflict" && f.severity === "error")?.counterexample).toContain("Effect.yieldNow")
  })

  test("typed catches follow lexical execution and handlers can rethrow", async () => {
    const out = await verify(`
import { Effect as E } from "effect"
const safe = E.catchTag(E.fail({ _tag: "Old" }), "Old", () => E.void)
const rethrow = E.catchTag(E.fail({ _tag: "Old" }), "Old", () => E.fail({ _tag: "New" }))
const afterFailure = E.gen(function* () {
  yield* E.fail({ _tag: "Old" })
  yield* E.catchAll(E.fail("unreached"), () => E.void)
})
const earlyExit = (stop: boolean) => E.gen(function* () {
  if (stop) return
  if (stop) yield* E.fail("infeasible")
  yield* E.catchAll(E.fail("caught"), () => E.void)
})
`)
    expect(claim(out, effectRule, "safe")).toBe(true)
    expect(claim(out, effectRule, "earlyExit")).toBe(true)
    const f = out.findings.filter((item) => item.severity === "error")
    expect(f.map((item) => [item.meta?.subject, item.message])).toEqual([
      ["rethrow", "Typed failure New escapes the Effect."],
      ["afterFailure", "Typed failure Old escapes the Effect."],
    ])
    expect(f[1]?.counterexample).not.toContain("unreached")
  })

  test("inconclusive execution cannot borrow a successful sibling proof", async () => {
    const out = await verify(`
import { Effect as E, STM } from "effect"
const empty = E.succeed(1)
const sibling = E.catchAll(E.fail(1), () => E.void)
const loop = E.gen(function* () { while (true) { yield* E.void } })
const opaque = E.gen(function* () { yield* STM.atomically(STM.succeed(1)) })
`)
    expect(claim(out, effectRule, "sibling")).toBe(true)
    expect(out.proved.some((p) => p.subject.endsWith(" empty") || p.subject.endsWith(" opaque"))).toBe(false)
    expect(out.findings.some((d) => d.code === effectRule && d.severity === "inconclusive" && d.message.includes("while"))).toBe(true)
    expect(out.findings.some((d) => d.code === effectRule && d.severity === "inconclusive" && d.message.includes("STM.atomically"))).toBe(true)
    expect(out.proved.some((p) => p.subject === "effect/ui")).toBe(false)
  })

  test("explicit cancellation produces inconclusive rather than an empty proof", async () => {
    const [pipeline] = await extractEffectPipelines(path, `import { Effect } from "effect"; export const run = Effect.fail("x")`)
    expect(pipeline).toBeDefined()
    const abort = AbortSignal.abort()
    const report = runEffectModel(pipeline!, { signal: abort })
    expect(report.states).toBe(0)
    expect(report.incomplete.join(" ")).toContain("cancelled")
  })

  test("finite streams execute each modeled consumer at its pull and honor demand", async () => {
    const out = await verify(`
import { Effect, Ref, Stream } from "effect"
const finite = Effect.gen(function*() {
  const tally = yield* Ref.make(0)
  yield* Stream.make(1, 2).pipe(
    Stream.mapEffect(() => Ref.update(tally, (n: number) => n + 1)),
    Stream.take(1),
    Stream.runForEach(() => Ref.update(tally, (n: number) => n + 1)),
  )
})
const failed = Stream.make(1, 2).pipe(Stream.take(1), Stream.runForEach(() => Effect.fail({ _tag: "SinkFailed" })))
const unpulled = Stream.make(1, 2).pipe(Stream.take(0), Stream.runForEach(() => Effect.fail({ _tag: "SinkFailed" })))
`)
    expect(claim(out, streamRule, "finite")).toBe(true)
    expect(claim(out, unguardedStream, "unpulled")).toBe(true)
    expect(out.findings.find((f) => f.code === unguardedStream && f.meta?.subject === "failed")?.message).toContain("SinkFailed")
    expect(out.findings.some((f) => f.severity === "inconclusive")).toBe(false)
  })

  test("opaque effectful per-element consumers are explicit unsupported obligations", async () => {
    const out = await verify(`import { Effect, Stream } from "effect"; export const work = Stream.make(0).pipe(Stream.runForEach(() => Effect.promise(() => callExternal())))`)
    expect(out.findings.some((f) => f.code === streamRule && f.severity === "inconclusive")).toBe(true)
  })
})

const solver = findBayleafBinary() !== undefined ? describe : describe.skip
solver("Effect sequential Bayleaf lowering", () => {
  test("proves checked scope keys and catches, refutes a failing branch, and fails closed when disabled", async () => {
    const prefix = `import { Context, Effect as IO, Layer } from "effect"
class Store extends Context.Service<Store, { seed: number }>()("store") {}
const body = IO.gen(function* () { yield* Store; yield* IO.fail({ _tag: "Error" }) })`
    const run = async (tag: string, skipSmt = false, signal?: AbortSignal) => {
      const code = `${prefix}
export const run = IO.runPromise(body.pipe(IO.provide(Layer.succeed(Store, { seed: 0 })), IO.catchTag("${tag}", () => IO.void)))`
      const pipeline = (await extractEffectPipelines(path, code)).find((p) => p.id === "run")
      return verifyEffectPipelineWithBayleaf(pipeline!, { backend: "native", skipSmt, ...(signal !== undefined ? { signal } : {}) })
    }
    const ok = await run("Error")
    const bad = await run("Different")
    const unavailable = await run("Error", true)
    expect(ok.result.status).toBe("proved")
    expect(ok.result.level).toBe("smt-proved")
    expect(ok.result.receipt?.ruleId).toBe(effectRule)
    expect(ok.dafnySource).toContain("EffectRequire")
    expect(ok.dafnySource).toContain("failure.errorTag")
    expect(bad.result.status).toBe("refuted")
    expect(bad.dafnySource).not.toEqual(ok.dafnySource)
    expect(unavailable.result.status).toBe("unknown")
    expect(unavailable.diagnostic?.severity).toBe("inconclusive")
  }, 60_000)
})

import { describe, expect, test } from "bun:test"
import { effectFrameworkPlugin } from "../src/frameworks/effect/plugin"
import { verifyEffectQueryCacheKeyWithBayleaf, verifyEffectStreamWithBayleaf } from "../src/frameworks/effect/compose"
import { findBayleafBinary } from "../src/verify/bayleaf"

const path = "src/ui.ts"
const verify = async (code: string, extra = {}) =>
  effectFrameworkPlugin.verify({
    codeFiles: [{ path, code }],
    tsxFiles: [],
    allProjectPaths: [path],
    bayleafBackend: "native",
    ...extra,
  })
const solver = findBayleafBinary() !== undefined ? describe : describe.skip

const key = "screenproof/effect-kernel-query-cache-key"
const epoch = "screenproof/effect-kernel-infinite-epoch"
const race = "screenproof/effect-infinite-page-reset-race"
const dedupe = "screenproof/effect-infinite-duplicate-page"
const life = "screenproof/effect-kernel-stream-lifecycle"
const pause = "screenproof/effect-stream-no-disconnect-pause"
const reconnect = "screenproof/effect-stream-no-reconnect"
const revoke = "screenproof/effect-stream-revocation-not-terminal"
const chart = "screenproof/effect-stream-statechart"
const switching = "screenproof/effect-kernel-command-switch"
const queue = "screenproof/effect-kernel-command-queue"
const drop = "screenproof/effect-kernel-command-drop"
const exhaust = "screenproof/effect-kernel-command-exhaust"
const switchRace = "screenproof/effect-command-switch-race"

const proofIds = (out: Awaited<ReturnType<typeof verify>>, id: string): Set<string | undefined> =>
  new Set(out.proved.filter((p) => p.subject.endsWith(` ${id}`)).map((p) => p.ruleId))

const statement = (policy: "safe" | "open") =>
  policy === "safe"
    ? `if ($.model.busy) return $.model
      return $.evolve({ busy: true }).run(save.make())`
    : `return $.evolve({ busy: true }).run(save.make())`

const app = (policy: "safe" | "open") => `
  import { Effect, Schema } from "effect"
  import { Command as Operators, Component, UiSchema } from "effect/ui"
  const Msg = UiSchema.TaggedEnum({ Submitted: {}, Finished: {} })
  const make = Operators.make
  const save = make("save", {}, () => Effect.succeed(Msg.Finished()))
  const Widget = Component.define({ name: "widget", model: Schema.Struct({ busy: Schema.Boolean }), message: Msg }).make({
    init: () => ({ busy: false }),
    update: ($, message) => Msg.match(message, {
      Submitted: () => { ${statement(policy)} },
      Finished: () => $.evolve({ busy: false })
    }),
    view: (h) => h.el("span"),
  })
`

describe("Effect UI source policies", () => {
  test("an issuing component can drop overlapping runs, unlike the same reducer with its guard removed", async () => {
    const safe = await verify(app("safe"), { enabledRuleIds: new Set([drop, exhaust]) })
    const unsafe = await verify(app("open"), { enabledRuleIds: new Set([drop, exhaust]) })
    expect(proofIds(safe, "save")).toEqual(new Set([drop, exhaust]))
    expect(safe.proved.every((p) => p.level === "bounded-model-checked")).toBe(true)
    expect(unsafe.proved).toHaveLength(0)
    expect(new Set(unsafe.findings.map((f) => f.code))).toEqual(new Set([drop, exhaust]))
    expect(unsafe.findings.every((f) => f.severity === "error" && f.counterexample?.includes("submit 2") === true)).toBe(true)
  })

  test("unbound faux UI constructors contribute no claims and dynamic queues remain inconclusive", async () => {
    const escaped = await verify(`
      import { Effect } from "effect"
      const fake = Query.InfiniteService({ dedupe: true, reset: true })
      const unchecked = Command.Service({ mode: "switch" })
    `)
    expect(escaped.proved).toEqual([])
    expect(escaped.findings).toEqual([])
    const open = await verify(`
      import { Effect } from "effect"
      import { Command } from "effect/ui"
      export const create = (pick: "switch" | "queue") => Command.make("dynamic", { mode: pick }, () => Effect.void)
    `)
    expect(open.proved.every((claim) => claim.ruleId !== queue && claim.ruleId !== switching)).toBe(true)
    expect(open.findings.some((f) => f.code === queue && f.severity === "inconclusive")).toBe(true)
  })

  test("a local command configuration is resolved only when no other reference can mutate it", async () => {
    const source = `
      import { Effect } from "effect"
      import { Command as Jobs } from "effect/ui"
      const options = { mode: "concurrent", concurrency: "switch" } as const
      const save = Jobs.make("save", options, () => Effect.void)
    `
    const rules = { enabledRuleIds: new Set([switchRace]) }
    const bad = await verify(source, rules)
    expect(bad.findings).toMatchObject([{ code: switchRace, severity: "error", level: "bounded-model-checked" }])
    expect(bad.findings[0]?.counterexample).toContain("deliver result of 1")
    const guarded = source.replace('mode: "concurrent"', 'mode: "switch"')
    const safe = await verify(guarded.replaceAll("options", "policy"), rules)
    expect(proofIds(safe, "save")).toEqual(new Set([switchRace]))
    expect(safe.findings).toEqual([])
    for (const write of ['Object.assign(options, { mode: "concurrent" })', 'const alias = { options }; alias.options.mode = "concurrent"']) {
      const unresolved = await verify(guarded.replace("const save", `${write}; const save`), rules)
      expect(unresolved.proved).toEqual([])
      expect(unresolved.findings).toMatchObject([{ code: switchRace, severity: "inconclusive" }])
    }
  })

  test("an effectful item key can admit one item twice across pages", async () => {
    const out = await verify(
      `
      import { Schema } from "effect"
      import { Query } from "effect/ui"
      let serial = 0
      class Feed extends Query.InfiniteService<Feed>()("mutable-key", {
        page: Schema.Array(Schema.String), items: (rows) => rows,
        key: () => String(++serial), cursor: Schema.Number, next: () => null, staleTime: 0,
      }) {}
    `,
      { enabledRuleIds: new Set([dedupe]) }
    )
    expect(out.proved).toHaveLength(0)
    expect(out.findings).toHaveLength(1)
    expect(out.findings[0]?.code).toBe(dedupe)
    expect(out.findings[0]?.level).toBe("bounded-model-checked")
    expect(out.findings[0]?.counterexample).toBe('item from page 1: key "1" → item from page 2: key "2"')
  })
})

solver("Effect UI native Bayleaf composition", () => {
  test("queue and switch operate on the actual encoded dispatch group", async () => {
    const source = `
      import { Effect, Schema } from "effect"
      import { Command as C } from "effect/ui"
      const queued = C.make("queued", { args: { org: Schema.String }, group: ["org"], mode: "queue" }, () => Effect.void)
      const switched = C.make("switched", { args: { org: Schema.String }, group: ["org"], mode: "switch" }, () => Effect.void)
      const brokenQueue = C.make("broken-q", { mode: "concurrent", concurrency: "queue" } as const, () => Effect.void)
      const brokenSwitch = C.make("broken-s", { mode: "concurrent", concurrency: "switch" } as const, () => Effect.void)
    `
    const out = await verify(source, { enabledRuleIds: new Set([queue, switching, switchRace]) })
    expect(proofIds(out, "queued")).toEqual(new Set([queue]))
    expect(proofIds(out, "switched")).toEqual(new Set([switching, switchRace]))
    expect(out.findings.some((f) => f.code === switchRace && f.counterexample?.includes("deliver result of 1") === true)).toBe(true)
    expect(out.findings.filter((f) => f.level === "smt-proved").map((f) => f.code)).toEqual([queue, switching])
  }, 60_000)

  test("Schema normalization and per-key query entry selection reach both key and epoch solvers", async () => {
    const constructor = (name: string, field: string) => `
      class ${name} extends Fetch.InfiniteService<${name}>()("${name}", {
        args: { filter: Schema.Struct({ page: ${field} }) },
        page: Schema.Array(Schema.Struct({ id: Schema.String })),
        key: ({ id }) => id, items: (rows) => rows, cursor: Schema.Number,
        next: () => Option.none(), staleTime: 0,
      }) {}
    `
    const out = await verify(
      `
      import { Option, Schema } from "effect"
      import { Query as Fetch } from "effect/ui"
      ${constructor("SafeList", "Schema.String")}
      ${constructor("Collision", "Schema.optional(Schema.NullOr(Schema.Number))")}
    `,
      { enabledRuleIds: new Set([key, epoch, race, dedupe]) }
    )
    expect(proofIds(out, "SafeList")).toEqual(new Set([key, epoch, race, dedupe]))
    expect(proofIds(out, "Collision")).toEqual(new Set([dedupe]))
    expect(out.findings.filter((f) => f.severity === "error").map((f) => f.code)).toEqual([key, race, epoch])
    expect(out.findings.find((f) => f.code === race)?.counterexample).toContain("filter.page: undefined → null")
  }, 90_000)

  test("scope all stream lifecycle outcomes to the actual retry predicate", async () => {
    const stream = (name: string, mark: string, condition: string) => `
      class ${name} extends Query.StreamService<${name}>()("${name}", { success: Schema.String, error: Schema.Union([Disconnected, Revoked]) }) {
        static layer = this.toLayer(() => Stream.fromReadableStream({ evaluate: browserTransport, onError: (err) => err }).pipe(
          Stream.tapErrorTag("Disconnected", () => ${mark}),
          Stream.retry(Schedule.spaced("1 seconds").pipe(Schedule.while(({ input }) => ${condition}))),
        ))
      }
    `
    const out = await verify(
      `
      import { Effect, Stream, Schedule, Schema } from "effect"
      import { Query } from "effect/ui"
      class Disconnected extends Schema.TaggedErrorClass<Disconnected>()("Disconnected", {}) {}
      class Revoked extends Schema.TaggedErrorClass<Revoked>()("Revoked", {}) {}
      declare const browserTransport: () => ReadableStream<string>
      ${stream("Guarded", "Query.reconnecting", 'input._tag === "Disconnected"')}
      ${stream("RetriesRevocation", "Effect.void", "true")}
      ${stream("Opaque", "Effect.void", "supportsRetry(input)")}
    `,
      { enabledRuleIds: new Set([life, pause, reconnect, revoke, chart]) }
    )
    expect(proofIds(out, "Guarded")).toEqual(new Set([pause, reconnect, revoke, chart, life]))
    expect(proofIds(out, "RetriesRevocation").has(life)).toBe(false)
    expect(proofIds(out, "Opaque")).toEqual(new Set())
    for (const id of [life, pause, reconnect, revoke, chart]) {
      expect(out.findings.some((f) => f.code === id && f.severity === "error")).toBe(true)
      expect(out.findings.some((f) => f.code === id && f.severity === "inconclusive")).toBe(true)
    }
    expect(out.findings.find((f) => f.code === revoke && f.severity === "error")?.counterexample).toContain("revoked:retry")
  }, 60_000)

  test("solver unavailable cannot turn source key or lifecycle conclusions into native proof", async () => {
    const result = await verify(
      `
      import { Schema } from "effect"
      import { Query } from "effect/ui"
      class Read extends Query.Service<Read>()("read", { args: { id: Schema.String }, success: Schema.String, staleTime: 0 }) {}
    `,
      { skipSmt: true, enabledRuleIds: new Set([key]) }
    )
    expect(result.proved).toEqual([])
    expect(result.findings.map((f) => [f.code, f.severity])).toEqual([[key, "inconclusive"]])
  })

  test("direct key function samples execute; asserted field lists cannot establish key separation", async () => {
    const safe = await verifyEffectQueryCacheKeyWithBayleaf(
      {
        id: "safe",
        kind: "query",
        cacheKey: (p) => [p.org, p.id],
        paramSamples: [
          { org: "a", id: 1 },
          { org: "b", id: 1 },
        ],
      },
      { backend: "native" }
    )
    const bad = await verifyEffectQueryCacheKeyWithBayleaf(
      {
        id: "bad",
        kind: "query",
        cacheKey: (p) => [p.id],
        paramSamples: [
          { org: "a", id: 1 },
          { org: "b", id: 1 },
        ],
      },
      { backend: "native" }
    )
    const inaccessible = await verifyEffectQueryCacheKeyWithBayleaf(
      {
        id: "opaque",
        kind: "query",
        cacheKey: () => [],
        paramDimensions: ["org"],
        keyDimensions: ["org"],
      },
      { backend: "native" }
    )
    expect(safe?.result.status).toBe("proved")
    expect(bad?.result.status).toBe("refuted")
    expect(inaccessible?.result.status).toBe("unknown")
  }, 60_000)

  test("lifecycle verifies equal-event alternatives and refuses truncated or opaque charts", async () => {
    const make = (unsafe: boolean, opaque = false) => ({
      id: "lifecycle",
      handlesDisconnectPause: true,
      handlesReconnect: true,
      handlesRevocationTerminal: true,
      customStatechart: {
        id: "stream",
        initial: "connecting",
        nodes: ["connecting", "streaming", "paused", "revoked"].map((id) => ({ id, kind: "atomic" as const, ...(id === "revoked" ? { isTerminal: true } : {}) })),
        transitions: [
          { id: "connected", from: "connecting", to: "streaming", event: "connected", kind: "normal" as const },
          { id: "disconnect", from: "streaming", to: "paused", event: "disconnect", kind: "normal" as const },
          { id: "reconnect", from: "paused", to: "connecting", event: "reconnect", kind: "normal" as const },
          { id: "revoke", from: "streaming", to: "revoked", event: "revoke", kind: "normal" as const },
          ...(unsafe ? [{ id: "extra", from: "revoked", to: "connecting", event: "reconnect", kind: "normal" as const, ...(opaque ? { guard: "remotePolicy" } : {}) }] : []),
        ],
      },
    })
    const safe = await verifyEffectStreamWithBayleaf(make(false), { backend: "native" })
    const bad = await verifyEffectStreamWithBayleaf(make(true), { backend: "native" })
    const maybe = await verifyEffectStreamWithBayleaf(make(true, true), { backend: "native" })
    expect(safe.result.status).toBe("proved")
    expect(bad.result.status).toBe("refuted")
    expect(maybe.result.status).toBe("unknown")
    expect(safe.dafnySource).toContain("UserLifecycleValid")
    expect(bad.dafnySource).not.toEqual(safe.dafnySource)
  }, 60_000)
})

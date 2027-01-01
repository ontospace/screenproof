// Model two deliveries over persistent marker stores. Every statement has its
// own rank. Marker lookups read previously applied inserts, and conditional
// inserts test the actual tuple in the conflict key at their statement rank.
import type { RaceBool } from "../prisma/race-terms"
import type { HookEvent, EventKey, HookModel } from "./webhook-model"

export const HOOK_WORKERS = ["A", "B"] as const
type Worker = (typeof HOOK_WORKERS)[number]
const eq = (a: string, b: string): string => `(= ${a} ${b})`
const not = (a: string): string => `(not ${a})`
const or = (...args: readonly string[]): string => (args.length === 0 ? "false" : args.length === 1 ? args[0]! : `(or ${args.join(" ")})`)
const and = (...args: readonly string[]): string => (args.length === 0 ? "true" : args.length === 1 ? args[0]! : `(and ${args.join(" ")})`)
const imp = (a: string, b: string): string => `(=> ${a} ${b})`
export const stringLiteral = (s: string): string =>
  `"${[...s].map((c) => (c === '"' ? '""' : c === "\\" || (c.codePointAt(0) ?? 0) < 32 || (c.codePointAt(0) ?? 0) > 126 ? `\\u{${c.codePointAt(0)!.toString(16)}}` : c)).join("")}"`
const delivery = (w: Worker): string => `delivery_${w}`
export const hookChoice = (w: Worker): string => `path_${w}`
export const hookRank = (w: Worker, path: number, event: number): string => `rank_${w}_${path}_${event}`

interface Occurrence {
  readonly event: HookEvent
  readonly worker: Worker
  readonly path: number
  readonly pos: number
  readonly rank: string
  readonly enabled: string
  readonly result: string
  readonly foreign: string
}
export interface HookQuery {
  readonly keyName: (worker: Worker, label: string) => string
  readonly boolName: (worker: Worker, label: string) => string
  readonly reach: string
  readonly unsafe: string
  readonly unknown: string
}

export const mentionsMarker = (guard: RaceBool, site: string): boolean => {
  if (guard.kind === "atom") return guard.key === `marker:${site}`
  if (guard.kind === "not") return mentionsMarker(guard.inner, site)
  return (guard.kind === "and" || guard.kind === "or") && guard.args.some((p) => mentionsMarker(p, site))
}

export const hookIsWrite = (event: HookEvent): boolean => event.operation === "insert" || event.operation === "unique-create" || event.operation === "append"

export const buildHookQuery = (model: HookModel): HookQuery => {
  const keys = new Map<string, { id: number; payload: boolean }>()
  const atoms = new Map<string, number>()
  const keyName = (worker: Worker, label: string): string => `key_${worker}_${keys.get(label)!.id}`
  const boolName = (worker: Worker, label: string): string => `flag_${worker}_${atoms.get(label)!}`
  const term = (w: Worker, v: EventKey): string => {
    switch (v.kind) {
      case "literal":
        return stringLiteral(v.text)
      case "delivery":
        return delivery(w)
      case "concat":
        return v.parts.length === 0 ? '""' : v.parts.length === 1 ? term(w, v.parts[0]!) : `(str.++ ${v.parts.map((p) => term(w, p)).join(" ")})`
      case "input":
        if (!keys.has(v.label)) keys.set(v.label, { id: keys.size, payload: v.payload })
        return keyName(w, v.label)
    }
  }
  const active = (w: Worker, path: number): string => eq(hookChoice(w), String(path))
  const events: Occurrence[] = HOOK_WORKERS.flatMap((worker) =>
    model.paths.flatMap((path, p) =>
      path.events.map((event, pos) => ({
        event,
        worker,
        path: p,
        pos,
        rank: hookRank(worker, p, pos),
        enabled: active(worker, p),
        result: `marker_${worker}_${p}_${pos}`,
        foreign: `foreign_${worker}_${p}_${pos}`,
      }))
    )
  )
  const terminal = (item: Occurrence): Occurrence | undefined =>
    item.event.transaction !== undefined
      ? events.find(
          (e) =>
            e.worker === item.worker &&
            e.path === item.path &&
            e.event.transaction === item.event.transaction &&
            (e.event.operation === "commit" || e.event.operation === "rollback")
        )
      : undefined
  const effectsAreDurable = (item: Occurrence): boolean => item.event.transaction === undefined || terminal(item)?.event.operation === "commit"
  const emits = (item: Occurrence): string =>
    item.event.operation === "append" || (item.event.operation === "unique-create" && item.event.result === "applied")
      ? item.enabled
      : item.event.operation === "insert"
        ? and(item.enabled, item.result)
        : "false"
  const same = eq(delivery("A"), delivery("B"))
  const lookup = (w: Worker, p: number, b: RaceBool): string => {
    switch (b.kind) {
      case "constant":
        return String(b.value)
      case "atom":
        if (b.key.startsWith("marker:")) return events.find((e) => e.worker === w && e.path === p && e.event.site === b.key.slice(7))?.result ?? "false"
        if (b.key.startsWith("payload-compare:")) {
          const [a, bval] = JSON.parse(b.key.slice("payload-compare:".length)) as [EventKey, EventKey]
          return eq(term(w, a), term(w, bval))
        }
        if (!atoms.has(b.key)) atoms.set(b.key, atoms.size)
        return eq(boolName(w, b.key), "1")
      case "not":
        return not(lookup(w, p, b.inner))
      case "and":
        return and(...b.args.map((x) => lookup(w, p, x)))
      case "or":
        return or(...b.args.map((x) => lookup(w, p, x)))
      case "key-eq":
        throw new Error("unexpected Prisma key equality in webhook model")
    }
  }
  const declarations: string[] = []
  const constraints: string[] = []
  const declare = (name: string, sort: string): void => {
    declarations.push(`(declare-const ${name} ${sort})`)
  }
  const assert = (condition: string): void => {
    constraints.push(`(assert ${condition})`)
  }
  for (const worker of HOOK_WORKERS) {
    declare(delivery(worker), "String")
    declare(hookChoice(worker), "Int")
    assert(not(eq(delivery(worker), '""')))
    assert(or(...model.paths.map((_, p) => active(worker, p))))
    model.paths.forEach((path, index) => {
      assert(imp(active(worker, index), lookup(worker, index, path.guard)))
      for (let i = 1; i < path.events.length; i += 1) {
        assert(imp(active(worker, index), `(< ${hookRank(worker, index, i - 1)} ${hookRank(worker, index, i)})`))
      }
    })
  }
  for (const item of events) {
    declare(item.rank, "Int")
    if (item.event.store === undefined) continue
    declare(item.result, "Bool")
    declare(item.foreign, "Bool")
    const others = events
      .filter(({ event, path, worker, pos }) => event.store === item.event.store && hookIsWrite(event) && (worker !== item.worker || (path === item.path && pos < item.pos)))
      .map((prior) => {
        const words = item.event.keys ?? []
        const previous = prior.event.keys ?? []
        const keysEqual =
          previous.length === words.length && words.length > 0 ? and(...words.map((word, i) => eq(term(item.worker, word), term(prior.worker, previous[i]!)))) : "false"
        const sameTransaction = prior.worker === item.worker && prior.event.transaction === item.event.transaction
        const boundary = terminal(prior)
        const passed = `(< ${prior.rank} ${item.rank})`
        const settled = boundary !== undefined ? `(< ${boundary.rank} ${item.rank})` : "false"
        const visible = prior.event.transaction === undefined || sameTransaction ? passed : boundary?.event.operation === "commit" ? settled : "false"
        if (boundary !== undefined && !sameTransaction && (item.event.operation === "insert" || item.event.operation === "unique-create"))
          assert(not(and(item.enabled, emits(prior), keysEqual, passed, not(settled))))
        return { cause: and(emits(prior), visible, keysEqual), foreign: prior.worker !== item.worker }
      })
    const hit = or(...others.map((c) => c.cause))
    const isFresh = item.event.operation === "insert" || item.event.operation === "unique-create"
    assert(eq(item.result, item.event.operation === "append" ? "true" : isFresh ? not(hit) : hit))
    assert(eq(item.foreign, or(...others.filter((c) => c.foreign).map((c) => c.cause))))
    if (item.event.operation === "unique-create") assert(imp(item.enabled, item.event.result === "applied" ? item.result : not(item.result)))
  }
  if (events.length > 1) assert(`(distinct ${events.map((item) => item.rank).join(" ")})`)
  for (const [label, { payload }] of keys) {
    for (const worker of HOOK_WORKERS) declare(keyName(worker, label), "String")
    if (payload) assert(imp(same, eq(keyName("A", label), keyName("B", label))))
  }
  for (const label of atoms.keys())
    for (const worker of HOOK_WORKERS) {
      const atom = boolName(worker, label)
      declare(atom, "Int")
      assert(or(eq(atom, "0"), eq(atom, "1")))
    }
  const incomplete = or(...HOOK_WORKERS.flatMap((w) => model.paths.flatMap((p, i) => (p.reason !== undefined ? [active(w, i)] : []))))
  const effects = events.filter((e) => e.event.operation === "effect" && effectsAreDurable(e))
  const duplicates = effects
    .filter((a) => a.worker === "A")
    .flatMap((a) => effects.flatMap((b) => (b.worker === "B" && b.event.site === a.event.site ? [and(a.enabled, b.enabled)] : [])))
  const foreignCollision = events.flatMap((e) => {
    const path = model.paths[e.path]!
    const blocks = (e.event.operation === "unique-create" && e.event.result === "conflict") || mentionsMarker(path.guard, e.event.site)
    return e.event.store !== undefined && blocks && !effects.some((effect) => effect.path === e.path && effect.worker === e.worker)
      ? [and(e.enabled, e.foreign, or(...effects.filter((f) => f.worker !== e.worker).map((f) => f.enabled)))]
      : []
  })
  const script = (test: string, withModel: boolean): string =>
    ["(set-logic QF_SLIA)", ...declarations, ...constraints, `(assert ${test})`, "(check-sat)", ...(withModel ? ["(get-model)"] : [])].join("\n")
  return {
    keyName,
    boolName,
    reach: script(and(not(incomplete), or(...effects.map((e) => e.enabled))), false),
    unsafe: script(and(not(incomplete), or(and(same, or(...duplicates)), and(not(same), or(...foreignCollision)))), true),
    unknown: script(incomplete, false),
  }
}

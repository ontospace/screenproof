import { parseSmtIntModel } from "../../verify/deep/concurrency/interleaving-z3"
import type { RaceBool } from "../prisma/race-terms"
import type { EventKey, HookModel } from "./webhook-model"
import { hookChoice, HOOK_WORKERS, hookRank, hookIsWrite, mentionsMarker, type HookQuery } from "./webhook-schedule"

type Worker = (typeof HOOK_WORKERS)[number]

const stringModel = (raw: string): ReadonlyMap<string, string> => {
  const output = new Map<string, string>()
  for (const match of raw.matchAll(/\(define-fun\s+(\w+)\s*\(\)\s+String\s+"((?:[^"]|"")*)"\s*\)/g)) {
    const text = match[2]!.replaceAll('""', '"').replace(/\\u\{([a-f0-9]+)\}/gi, (_, hex: string) => String.fromCodePoint(Number.parseInt(hex, 16)))
    output.set(match[1]!, text)
  }
  return output
}

export const replayHook = (model: HookModel, query: HookQuery, raw: string | undefined): string | undefined => {
  if (raw === undefined) return undefined
  const strings = stringModel(raw)
  const integers = parseSmtIntModel(raw)
  const integer = (name: string): number => {
    const value = integers.get(name)
    if (value === undefined || !Number.isSafeInteger(value)) throw new Error("missing schedule value")
    return value
  }
  const string = (name: string): string => {
    const value = strings.get(name)
    if (value === undefined) throw new Error("missing event key")
    return value
  }
  const id = (w: Worker): string => string(`delivery_${w}`)
  const key = (w: Worker, expr: EventKey): string => {
    switch (expr.kind) {
      case "literal":
        return expr.text
      case "delivery":
        return id(w)
      case "input":
        return string(query.keyName(w, expr.label))
      case "concat":
        return expr.parts.map((p) => key(w, p)).join("")
    }
  }
  try {
    const all = HOOK_WORKERS.flatMap((worker) => {
      const i = integer(hookChoice(worker))
      const p = model.paths[i]
      if (p === undefined || p.reason !== undefined) throw new Error("no complete handler path")
      return p.events.map((event, pos) => ({ worker, event, pos, path: p, rank: integer(hookRank(worker, i, pos)) }))
    }).sort((a, b) => a.rank - b.rank)
    const markers = new Map<string, Worker>()
    const state = new Map<string, boolean>()
    const pending = new Map<string, Map<string, Worker>>()
    const effects = new Map<string, Worker>()
    const lastOp = new Map<Worker, number>()
    const foreignBlock = new Set<Worker>()
    const trace: string[] = []
    let duplicate = false
    const condition = (w: Worker, b: RaceBool): boolean => {
      switch (b.kind) {
        case "constant":
          return b.value
        case "atom":
          if (b.key.startsWith("marker:")) return state.get(`${w}:${b.key.slice(7)}`) === true
          if (b.key.startsWith("payload-compare:")) {
            const [left, right] = JSON.parse(b.key.slice("payload-compare:".length)) as [EventKey, EventKey]
            return key(w, left) === key(w, right)
          }
          return integer(query.boolName(w, b.key)) === 1
        case "not":
          return !condition(w, b.inner)
        case "and":
          return b.args.every((p) => condition(w, p))
        case "or":
          return b.args.some((p) => condition(w, p))
        case "key-eq":
          return false
      }
    }
    const isDurable = (worker: Worker, event: import("./webhook-model").HookEvent): boolean =>
      event.transaction === undefined || all.some((item) => item.worker === worker && item.event.transaction === event.transaction && item.event.operation === "commit")
    for (const { worker, event, path, pos } of all) {
      if ((lastOp.get(worker) ?? -1) >= pos) return undefined
      lastOp.set(worker, pos)
      const tx = event.transaction !== undefined ? `${worker}:${event.transaction}` : undefined
      if (tx !== undefined && event.operation === "begin") pending.set(tx, new Map())
      if (tx !== undefined && (event.operation === "commit" || event.operation === "rollback")) {
        if (event.operation === "commit") for (const [key, owner] of pending.get(tx) ?? []) markers.set(key, owner)
        pending.delete(tx)
        trace.push(`${worker} ${event.operation === "rollback" ? "rolls back" : "commits"} at line ${event.line}`)
      }
      if (event.operation === "effect" && isDurable(worker, event)) {
        const prev = effects.get(event.site)
        if (prev !== undefined && prev !== worker && id(prev) === id(worker)) duplicate = true
        effects.set(event.site, worker)
        trace.push(`${worker} applies effect at line ${event.line}`)
      }
      if (event.store === undefined) continue
      const stored = JSON.stringify([event.store, ...(event.keys ?? []).map((v) => key(worker, v))])
      const owner = (tx !== undefined ? pending.get(tx)?.get(stored) : undefined) ?? markers.get(stored)
      const already = owner !== undefined
      const result = event.operation === "check" ? already : event.operation === "append" || !already
      state.set(`${worker}:${event.site}`, result)
      if (event.operation === "unique-create" && result !== (event.result === "applied")) return undefined
      if (hookIsWrite(event) && result && owner === undefined) {
        if (tx !== undefined) {
          const staged = pending.get(tx)
          if (staged === undefined) return undefined
          staged.set(stored, worker)
        } else markers.set(stored, worker)
      }
      trace.push(`${worker} ${event.operation} at line ${event.line}: ${already ? "marker already present" : "marker absent"}`)
      if (
        already &&
        owner !== worker &&
        id(owner) !== id(worker) &&
        (mentionsMarker(path.guard, event.site) || (event.operation === "unique-create" && event.result === "conflict")) &&
        !path.events.some((e) => e.operation === "effect" && isDurable(worker, e))
      )
        foreignBlock.add(worker)
    }
    for (const w of HOOK_WORKERS) {
      const p = model.paths[integer(hookChoice(w))]!
      if (!condition(w, p.guard)) return undefined
    }
    if (duplicate) return `Same delivery: ${trace.join("; ")}`
    if ([...foreignBlock].some((w) => [...effects.values()].some((worker) => worker !== w))) return `Different delivery IDs share a marker: ${trace.join("; ")}`
    return undefined
  } catch {
    return undefined
  }
}

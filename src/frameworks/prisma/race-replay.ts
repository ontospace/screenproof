// Replay the SMT witness as reads and unique-constrained inserts over an actual
// table fixture. Check path predicates, read rows, visibility and returned row.
import { predicateFields } from "./race-keys"
import { commitRank, dataName, choiceName, readRank, readRow, writeRank, RACE_WORKERS, type RaceQuery, type RaceWorker } from "./race-schedule"
import type { KeyPredicate, RaceBool, RaceKey, RacePlan } from "./race-terms"

interface StoredRow {
  readonly createdBy: RaceWorker | "initial"
  readonly data: readonly number[]
}
const literalTag = (literal: string | number | boolean | null): string => JSON.stringify([typeof literal, literal])

export const replayRace = (plan: RacePlan, query: RaceQuery, model: ReadonlyMap<string, number>): string | undefined => {
  const get = (name: string): number => {
    const val = model.get(name)
    if (val === undefined || !Number.isSafeInteger(val)) throw new Error("missing witness value")
    return val
  }
  const key = (w: RaceWorker, v: RaceKey): number =>
    v.kind === "undefined" ? -1 : v.kind === "literal" ? query.constants.get(literalTag(v.value))! : get(query.inputName(w, v.key))
  const where = (w: RaceWorker, p: KeyPredicate, row: StoredRow): boolean => {
    switch (p.kind) {
      case "equal":
        return p.value.kind === "undefined" || row.data[query.fields.indexOf(p.field)] === key(w, p.value)
      case "not":
        return !where(w, p.inner, row)
      case "and":
        return p.args.every((e) => where(w, e, row))
      case "or":
        return p.args.some((e) => where(w, e, row))
    }
  }
  const conflict = (a: StoredRow, b: StoredRow): boolean =>
    plan.uniqueKeys.some((tuple) =>
      tuple.every((field) => {
        const column = query.fields.indexOf(field)
        return a.data[column] !== 0 && a.data[column] === b.data[column]
      })
    )
  try {
    const initial: StoredRow = { createdBy: "initial", data: query.fields.map((_, i) => get(`initial_${i}`)) }
    const committed: StoredRow[] = get("initialPresent") === 1 ? [initial] : []
    const trace: string[] = []
    const steps = RACE_WORKERS.flatMap((w) => {
      const idx = get(choiceName(w))
      const taken = query.paths[idx]
      if (taken === undefined || taken.path.unmodeled !== undefined) throw new Error("incomplete replay path")
      const data = query.fields.map((_, i) => get(dataName(w, i)))
      taken.path.create?.forEach((value, field) => {
        if (data[query.fields.indexOf(field)] !== key(w, value)) throw new Error("create value differs")
      })
      return [
        { w, kind: "upsertRead", order: get(`upsert_read_${w}`), taken, data },
        { w, kind: "write", order: get(writeRank(w)), taken, data },
        ...taken.path.reads.map((read) => ({ w, kind: "read", order: get(readRank(w, query.reads.indexOf(read.id))), taken, data, read })),
        ...(plan.transactional ? [{ w, kind: "commit", order: get(commitRank(w)), taken, data }] : []),
      ]
    }).sort((a, b) => a.order - b.order)
    const pending = new Map<RaceWorker, StoredRow>()
    const found = new Map<string, StoredRow | undefined>()
    const conflictRows = new Map<RaceWorker, ReadonlySet<StoredRow>>()
    const upsert = new Map<RaceWorker, boolean>()
    const storedKey = (w: RaceWorker, id: string): string => `${w}:${id}`
    const condition = (w: RaceWorker, b: RaceBool): boolean => {
      switch (b.kind) {
        case "constant":
          return b.value
        case "atom":
          return b.key.startsWith("read:") ? found.get(storedKey(w, b.key.slice(5))) !== undefined : get(query.atomName(w, b.key)) === 1
        case "key-eq":
          return key(w, b.left) === key(w, b.right)
        case "not":
          return !condition(w, b.inner)
        case "and":
          return b.args.every((part) => condition(w, part))
        case "or":
          return b.args.some((part) => condition(w, part))
      }
    }
    for (const step of steps) {
      const { w, kind, taken, data } = step
      const { path, error } = taken
      if (kind === "upsertRead") {
        if (plan.operation === "upsert" && path.where !== undefined)
          upsert.set(
            w,
            committed.some((row) => where(w, path.where!, row))
          )
      } else if (kind === "read" && "read" in step && step.read !== undefined) {
        const read = step.read
        const uncommitted = pending.get(w)
        const visible = [...committed, ...(uncommitted !== undefined ? [uncommitted] : [])]
        const candidates = read.phase === "recovery" && read.inTransaction && plan.abortsOnUniqueError ? [] : visible.filter((row) => where(w, read.where, row))
        const expected = get(readRow(w, query.reads.indexOf(read.id)))
        const selected = expected < 0 ? undefined : candidates.find((row) => expected === (row.createdBy === "initial" ? 0 : row.createdBy === w ? 2 : 1))
        if (selected === undefined && (expected >= 0 || candidates.length !== 0)) return undefined
        found.set(storedKey(w, read.id), selected)
        trace.push(`${w} ${read.phase === "before" ? "find" : "recovery lookup"} ${selected !== undefined ? `finds ${selected.createdBy}'s row` : "finds no row"}`)
      } else if (kind === "write" && path.attempt) {
        const row: StoredRow = { createdBy: w, data }
        const isNative = plan.databaseUpsertKey !== undefined && path.where !== undefined && where(w, path.where, row)
        const hits = isNative ? committed.some((r) => where(w, path.where!, r)) : upsert.get(w) === true
        const collided = committed.filter((r) => conflict(row, r))
        if (hits) {
          if (error) return undefined
          trace.push(`${w} upsert updates existing row`)
        } else if (collided.length > 0) {
          if (!error) {
            // A peer can have a modeled serialization retry. It leaves
            // the table unchanged and is distinct from a P2002 witness.
            const contender = collided.find((item) => item.createdBy !== "initial")
            const before = path.reads.filter((r) => r.phase === "before" && r.inTransaction)
            if (!plan.serializable || contender === undefined || before.length === 0 || !before.some((r) => where(w, r.where, contender))) return undefined
            trace.push(`${w} aborts for serialization retry`)
            continue
          }
          conflictRows.set(w, new Set(collided))
          trace.push(`${w} create receives P2002`)
        } else {
          if (error || [...pending.values()].some((r) => conflict(row, r))) return undefined
          if (plan.transactional) pending.set(w, row)
          else committed.push(row)
          trace.push(`${w} creates row`)
        }
      } else if (kind === "commit") {
        const insert = pending.get(w)
        pending.delete(w)
        if (insert !== undefined && path.outcome !== "threw" && path.outcome !== "unhandled") committed.push(insert)
      }
    }
    let violated = false
    for (const w of RACE_WORKERS) {
      const { path, error } = query.paths[get(choiceName(w))]!
      if (!condition(w, path.test)) return undefined
      if (!error) continue
      const selected = path.returnedLookup !== undefined ? found.get(storedKey(w, path.returnedLookup)) : undefined
      if (plan.abortsOnUniqueError || path.outcome !== "returned" || selected === undefined || conflictRows.get(w)?.has(selected) !== true) {
        violated = true
        trace.push(`${w} ${plan.abortsOnUniqueError ? "has an aborted transaction" : path.outcome === "threw" ? "throws" : "does not return the conflicting row"}`)
      }
    }
    if (!violated && plan.uniqueKeys.length === 0) {
      const a = committed.find((r) => r.createdBy === "A")
      const b = committed.find((r) => r.createdBy === "B")
      const path = query.paths[get(choiceName("A"))]!.path
      const keys = path.reads.filter((r) => r.phase === "before").flatMap((r) => predicateFields(r.where))
      violated = a !== undefined && b !== undefined && keys.length > 0 && keys.every((field) => a.data[query.fields.indexOf(field)] === b.data[query.fields.indexOf(field)])
    }
    return violated ? trace.join("; ") : undefined
  } catch {
    return undefined
  }
}

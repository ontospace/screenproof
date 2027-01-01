// The solver chooses a complete source path for each request and an order for
// its awaited reads, write and commit. Unique checks compare schema tuples, and
// a lookup returns a row only if the entire WHERE matches its actual values.
import { predicateFields, uniqueFieldsOf } from "./race-keys"
import type { KeyObject, KeyPredicate, RaceBool, RaceKey, RaceLookup, RacePath, RacePlan } from "./race-terms"

export const RACE_WORKERS = ["A", "B"] as const
export type RaceWorker = (typeof RACE_WORKERS)[number]
const otherOf = (w: RaceWorker): RaceWorker => (w === "A" ? "B" : "A")
const eq = (a: string, b: string): string => `(= ${a} ${b})`
const not = (p: string): string => `(not ${p})`
const and = (...xs: readonly string[]): string => (xs.length === 0 ? "true" : xs.length === 1 ? xs[0]! : `(and ${xs.join(" ")})`)
const or = (...xs: readonly string[]): string => (xs.length === 0 ? "false" : xs.length === 1 ? xs[0]! : `(or ${xs.join(" ")})`)
const ite = (guard: string, yes: string, no: string): string => `(ite ${guard} ${yes} ${no})`
const lt = (a: string, b: string): string => `(< ${a} ${b})`
const imp = (a: string, b: string): string => `(=> ${a} ${b})`
const compareInitial = (field: number): string => `initial_${field}`
const keyLiteral = (literal: string | number | boolean | null): string => JSON.stringify([typeof literal, literal])
const NULL_LITERAL = keyLiteral(null)
export interface IndexedRacePath {
  readonly path: RacePath
  readonly error: boolean
}
export interface RaceQuery {
  readonly paths: readonly IndexedRacePath[]
  readonly reads: readonly string[]
  readonly fields: readonly string[]
  readonly constants: ReadonlyMap<string, number>
  readonly inputCount: number
  readonly atomCount: number
  readonly inputName: (worker: RaceWorker, key: string) => string
  readonly atomName: (worker: RaceWorker, key: string) => string
  readonly reach: string
  readonly concern: string
  readonly unknown: string
}

const selectedKey = (values: KeyObject | undefined, key: string): RaceKey | undefined => values?.get(key)
export const choiceName = (w: RaceWorker): string => `path_${w}`
export const readRank = (w: RaceWorker, index: number): string => `read_${w}_${index}`
export const readRow = (w: RaceWorker, index: number): string => `row_${w}_${index}`
export const commitRank = (w: RaceWorker): string => `commit_${w}`
export const writeRank = (w: RaceWorker): string => `write_${w}`
export const dataName = (w: RaceWorker, field: number): string => `created_${w}_${field}`
const active = (w: RaceWorker): string => `attempt_${w}`
const inserted = (w: RaceWorker): string => `insert_${w}`
const commits = (w: RaceWorker): string => `visible_${w}`
const native = (w: RaceWorker): string => `native_${w}`
const serializationAbort = (w: RaceWorker): string => `retry_${w}`
const collision = (w: RaceWorker): string => `conflict_${w}`
const discarded = (w: RaceWorker): string => `abort_${w}`
const maybeReadUpsert = (w: RaceWorker): string => `upsert_read_${w}`

export const buildRaceQuery = (plan: RacePlan): RaceQuery => {
  const paths = [
    ...plan.success.map((path) => ({ path, error: false })),
    ...plan.conflict.filter((path) => path.attempt || path.unmodeled !== undefined).map((path) => ({ path, error: true })),
  ]
  const fields = [
    ...new Set([
      ...plan.uniqueKeys.flat(),
      ...paths.flatMap(({ path }) => [
        ...(path.create?.keys() ?? []),
        ...path.reads.flatMap((r) => predicateFields(r.where)),
        ...(path.where !== undefined ? predicateFields(path.where) : []),
      ]),
    ]),
  ]
  const readIds = [...new Set(paths.flatMap(({ path }) => path.reads.map((r) => r.id)))]
  const labels = new Map<string, number>()
  const atoms = new Map<string, number>()
  const constants = new Map<string, number>([[NULL_LITERAL, 0]])
  const replace = (map: Map<string, number>, name: string): number => {
    const old = map.get(name)
    if (old !== undefined) return old
    const id = map.size
    map.set(name, id)
    return id
  }
  const inputName = (w: RaceWorker, key: string): string => `input_${w}_${replace(labels, key)}`
  const atomName = (w: RaceWorker, key: string): string => `atom_${w}_${replace(atoms, key)}`
  const keyTerm = (w: RaceWorker, v: RaceKey): string =>
    v.kind === "undefined" ? "(- 1)" : v.kind === "literal" ? String(replace(constants, keyLiteral(v.value))) : inputName(w, v.key)
  const where = (w: RaceWorker, p: KeyPredicate, get: (field: number) => string): string => {
    switch (p.kind) {
      case "equal":
        return p.value.kind === "undefined" ? "true" : eq(get(fields.indexOf(p.field)), keyTerm(w, p.value))
      case "not":
        return not(where(w, p.inner, get))
      case "and":
        return and(...p.args.map((x) => where(w, x, get)))
      case "or":
        return or(...p.args.map((x) => where(w, x, get)))
    }
  }
  const predicate = (w: RaceWorker, b: RaceBool, replacing?: ReadonlyMap<string, string>): string => {
    switch (b.kind) {
      case "constant":
        return String(b.value)
      case "atom":
        return b.key.startsWith("read:") ? (replacing?.get(b.key.slice(5)) ?? lt("(- 1)", readRow(w, readIds.indexOf(b.key.slice(5))))) : eq(atomName(w, b.key), "1")
      case "key-eq":
        return eq(keyTerm(w, b.left), keyTerm(w, b.right))
      case "not":
        return not(predicate(w, b.inner, replacing))
      case "and":
        return and(...b.args.map((part) => predicate(w, part, replacing)))
      case "or":
        return or(...b.args.map((part) => predicate(w, part, replacing)))
    }
  }
  const decls: string[] = []
  const stmts: string[] = []
  const unknown: string[] = []
  const violations: string[] = []
  const declaration = (name: string, sort = "Int"): void => {
    decls.push(`(declare-const ${name} ${sort})`)
  }
  const enforce = (x: string): void => {
    stmts.push(`(assert ${x})`)
  }
  const define = (name: string, x: string): void => {
    declaration(name, "Bool")
    enforce(eq(name, x))
  }
  const ranked = (name: string): void => {
    declaration(name)
    enforce(and(lt("(- 1)", name), lt(name, String((readIds.length + 3) * 2))))
  }
  declaration("initialPresent")
  enforce(or(eq("initialPresent", "0"), eq("initialPresent", "1")))
  fields.forEach((_, i) => {
    declaration(compareInitial(i))
    enforce(lt("(- 1)", compareInitial(i)))
  })
  const visible = (w: RaceWorker, when: string): readonly { readonly present: string; readonly row: number; readonly values: (i: number) => string }[] => {
    const other = otherOf(w)
    return [
      { present: eq("initialPresent", "1"), row: 0, values: compareInitial },
      { present: and(commits(other), lt(commitRank(other), when)), row: 1, values: (i) => dataName(other, i) },
      { present: and(inserted(w), lt(writeRank(w), when)), row: 2, values: (i) => dataName(w, i) },
    ]
  }
  const sameUnique = (w: RaceWorker, get: (i: number) => string): string =>
    or(
      ...plan.uniqueKeys.map((columns) =>
        and(
          ...columns.map((field) => {
            const i = fields.indexOf(field)
            const value = dataName(w, i)
            return and(not(eq(value, "0")), eq(value, get(i)))
          })
        )
      )
    )
  const readTerms = (w: RaceWorker, read: RaceLookup): readonly { readonly condition: string; readonly row: number }[] => {
    const rank = readRank(w, readIds.indexOf(read.id))
    const rows = visible(w, rank)
    const valid = read.phase === "before" ? rows.slice(0, 2) : rows
    return valid.map(({ present, row, values }) => ({
      row,
      condition: and(present, where(w, read.where, values), read.phase === "recovery" && read.inTransaction && plan.abortsOnUniqueError ? "false" : "true"),
    }))
  }
  // A serialization failure may replace P2002 when both requests are using
  // the same check-before-insert protocol for the actual colliding key.
  // A different key or a path which still creates after seeing a row does
  // not qualify for that protocol.
  const noCreateIfVisible = (w: RaceWorker): string => {
    const other = otherOf(w)
    const routes = paths.filter(({ path, error }) => !error && path.attempt)
    if (routes.some(({ path }) => !path.reads.some((r) => r.phase === "before" && r.inTransaction))) return "false"
    return not(
      or(
        ...routes.map(({ path }) => {
          const virtual = new Map(path.reads.filter((r) => r.phase === "before" && r.inTransaction).map((r) => [r.id, where(w, r.where, (i) => dataName(other, i))]))
          return predicate(w, path.test, virtual)
        })
      )
    )
  }
  for (const w of RACE_WORKERS) {
    const other = otherOf(w)
    ranked(writeRank(w))
    ranked(commitRank(w))
    ranked(maybeReadUpsert(w))
    declaration(choiceName(w))
    enforce(and(lt("(- 1)", choiceName(w)), lt(choiceName(w), String(paths.length))))
    fields.forEach((_, i) => {
      declaration(dataName(w, i))
      enforce(lt("(- 1)", dataName(w, i)))
    })
    readIds.forEach((_, i) => {
      ranked(readRank(w, i))
      declaration(readRow(w, i))
    })
    const choices = paths.map((_, i) => eq(choiceName(w), String(i)))
    define(active(w), or(...paths.flatMap(({ path }, i) => (path.attempt ? [choices[i]!] : []))))
    define(discarded(w), or(...paths.flatMap(({ path }, i) => (plan.transactional && (path.outcome === "threw" || path.outcome === "unhandled") ? [choices[i]!] : []))))
    const ownNative = paths.flatMap(({ path }, i) => {
      if (plan.databaseUpsertKey === undefined || path.where === undefined) return []
      const field = fields.indexOf(plan.databaseUpsertKey)
      const value = selectedKey(path.create, plan.databaseUpsertKey)
      return value !== undefined
        ? [
            and(
              choices[i]!,
              where(w, path.where, (f) => (f === field ? keyTerm(w, value) : dataName(w, f)))
            ),
          ]
        : []
    })
    define(native(w), or(...ownNative))
    const upsertMatches = or(
      ...paths.flatMap(({ path }, i) => {
        if (plan.operation !== "upsert" || path.where === undefined) return []
        const readAt = ite(native(w), writeRank(w), maybeReadUpsert(w))
        return [
          and(
            choices[i]!,
            or(
              ...visible(w, readAt)
                .slice(0, 2)
                .map((row) => and(row.present, where(w, path.where!, row.values)))
            )
          ),
        ]
      })
    )
    enforce(lt(maybeReadUpsert(w), writeRank(w)))
    const collisionRows = visible(w, writeRank(w))
      .slice(0, 2)
      .map((row) => and(row.present, sameUnique(w, row.values)))
    const overlapsRead = or(
      ...paths.flatMap(({ path }, i) =>
        path.reads.filter((r) => r.phase === "before" && r.inTransaction).map((r) => and(choices[i]!, lt(readRank(w, readIds.indexOf(r.id)), commitRank(other))))
      )
    )
    const retries = plan.serializable && plan.operation === "create" ? and(active(w), collisionRows[1]!, overlapsRead, noCreateIfVisible(w), noCreateIfVisible(other)) : "false"
    define(serializationAbort(w), retries)
    define(collision(w), and(active(w), not(upsertMatches), or(...collisionRows), not(serializationAbort(w))))
    define(inserted(w), and(active(w), not(upsertMatches), not(collision(w)), not(serializationAbort(w))))
    define(commits(w), and(inserted(w), not(discarded(w))))
    enforce(plan.transactional ? lt(writeRank(w), commitRank(w)) : eq(writeRank(w), commitRank(w)))
    // A unique check waits for the competing uncommitted insert to finish;
    // two writes cannot both pass while their matching unique keys are live.
    if (plan.transactional)
      enforce(
        not(
          and(
            inserted(other),
            commits(other),
            active(w),
            sameUnique(w, (i) => dataName(other, i)),
            lt(writeRank(other), writeRank(w)),
            lt(writeRank(w), commitRank(other))
          )
        )
      )
    paths.forEach(({ path, error }, idx) => {
      const when = choices[idx]!
      const reads = path.reads.map((r) => ({ read: r, index: readIds.indexOf(r.id) }))
      const ordered = reads.map(({ index }) => readRank(w, index))
      const readPreds = reads.map(({ read, index }, pos) => {
        const rank = ordered[pos]!
        const row = readRow(w, index)
        const matching = readTerms(w, read)
        const permitted = or(
          ...matching.map((possible) => and(eq(row, String(possible.row)), possible.condition)),
          and(eq(row, "(- 1)"), not(or(...matching.map((x) => x.condition))))
        )
        const relative = read.phase === "before" ? lt(rank, writeRank(w)) : lt(writeRank(w), rank)
        const next = ordered[pos + 1]
        return and(permitted, relative, ...(next !== undefined ? [lt(rank, next)] : []))
      })
      const values = [...(path.create ?? [])].map(([field, value]) => eq(dataName(w, fields.indexOf(field)), keyTerm(w, value)))
      const fresh = plan.generatedUniqueFields.flatMap((field) => {
        if (path.create === undefined || path.create.has(field)) return []
        const i = fields.indexOf(field)
        const value = dataName(w, i)
        return [not(eq(value, "0")), not(eq(value, compareInitial(i))), not(eq(value, dataName(other, i)))]
      })
      enforce(imp(when, and(predicate(w, path.test), ...readPreds, ...values, ...fresh)))
      if (path.unmodeled !== undefined) unknown.push(when)
      else if (path.attempt) {
        enforce(imp(when, error ? collision(w) : not(collision(w))))
        if (error) {
          const result = path.reads.find((r) => r.id === path.returnedLookup)
          const index = result !== undefined ? readIds.indexOf(result.id) : -1
          const selected = index !== -1 ? readRow(w, index) : "(- 1)"
          const returnedContender = or(and(eq(selected, "0"), collisionRows[0]!), and(eq(selected, "1"), collisionRows[1]!))
          const success = path.outcome === "returned" && result?.phase === "recovery" ? returnedContender : "false"
          violations.push(and(when, plan.abortsOnUniqueError ? "true" : not(success)))
        }
      }
      if (plan.serializable && reads.some(({ read }) => read.phase === "before" && read.inTransaction)) {
        const overlaps = and(lt(ordered[0] ?? writeRank(w), commitRank(other)), lt(writeRank(other), commitRank(w)))
        const same = sameUnique(w, (i) => dataName(other, i))
        enforce(imp(and(when, overlaps, same, commits(w), commits(other)), "false"))
      }
    })
  }
  const schedules = RACE_WORKERS.flatMap((w) => [writeRank(w), maybeReadUpsert(w), ...(plan.transactional ? [commitRank(w)] : []), ...readIds.map((_, i) => readRank(w, i))])
  enforce(`(distinct ${schedules.join(" ")})`)
  if (plan.uniqueKeys.length === 0) {
    // In the absence of a uniqueness contract, distinguish duplicate rows from
    // two legitimate inserts by the key the pre-create lookup actually uses.
    for (let a = 0; a < paths.length; a += 1) {
      const first = paths[a]!.path
      const keys = first.reads.filter((r) => r.phase === "before").flatMap((r) => uniqueFieldsOf(r.where) ?? [])
      if (keys.length === 0) continue
      violations.push(
        and(eq(choiceName("A"), String(a)), commits("A"), commits("B"), ...keys.map((field) => eq(dataName("A", fields.indexOf(field)), dataName("B", fields.indexOf(field)))))
      )
    }
  }
  for (const w of RACE_WORKERS) {
    plan.inputConstraints.forEach((condition) => enforce(predicate(w, condition)))
    for (const idx of labels.values()) {
      declaration(`input_${w}_${idx}`)
      enforce(lt("0", `input_${w}_${idx}`))
    }
    for (const idx of atoms.values()) {
      const name = `atom_${w}_${idx}`
      declaration(name)
      enforce(or(eq(name, "0"), eq(name, "1")))
    }
  }
  const prefix = ["(set-logic QF_LIA)", ...decls, ...stmts]
  const noUnknown = not(or(...unknown))
  const query = (question: string, model: boolean): string => [...prefix, `(assert ${question})`, "(check-sat)", ...(model ? ["(get-model)"] : [])].join("\n")
  return {
    paths,
    reads: readIds,
    fields,
    constants,
    inputCount: labels.size,
    atomCount: atoms.size,
    inputName,
    atomName,
    reach: query(and(noUnknown, or(...RACE_WORKERS.map(active))), false),
    concern: query(and(noUnknown, or(...violations)), true),
    unknown: query(or(...unknown), false),
  }
}

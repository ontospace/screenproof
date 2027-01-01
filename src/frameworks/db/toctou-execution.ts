// SQL WHERE uses three-valued logic. The same expression IR runs over SMT
// terms for search and concrete integers for replay; replay runs the chosen
// schedule operationally and checks lock ownership and each row update.
import type { ScalarLiteral } from "./source-identity"
import type { SqlComparison } from "./sql-ir"
import type { RelationalSpend, RowPredicate, RowTerm } from "./toctou-relational"

export const ROW_COUNT = 3
export const AUX_ROW_COUNT = 2
export const SQL_NULL = -4_503_599_627_370_496
export const RESOURCE_MAX = 4_503_599_627_370_495
export type Worker = "A" | "B"
export const WORKERS: readonly Worker[] = ["A", "B"]
export const rowIndexes = Array.from({ length: ROW_COUNT }, (_, i) => i)
export const auxIndexes = Array.from({ length: AUX_ROW_COUNT }, (_, i) => i)

export interface RowAlgebra<N, B> {
  readonly int: (n: number) => N
  readonly bool: (b: boolean) => B
  readonly it: (guard: B, yes: N, no: N) => N
  readonly and: (...parts: readonly B[]) => B
  readonly or: (...parts: readonly B[]) => B
  readonly not: (p: B) => B
  readonly cmp: (op: SqlComparison, a: N, b: N) => B
  readonly arithmetic: (op: "+" | "-", a: N, b: N) => N
}

export interface RowEnvironment<N, B> {
  readonly algebra: RowAlgebra<N, B>
  readonly literal: (v: ScalarLiteral) => N
  readonly input: (key: string) => N
  readonly observed: (column: string) => N
  readonly current: (column: string) => N
  readonly auxiliary: (relation: string, index: number, column: string) => N
  readonly present: (relation: string, index: number) => B
}

export const evalRowTerm = <N, B>(env: RowEnvironment<N, B>, term: RowTerm): N => {
  const a = env.algebra
  switch (term.kind) {
    case "constant":
      return env.literal(term.value)
    case "input":
      return env.input(term.key)
    case "column":
      return env.current(term.column)
    case "observed":
      return env.observed(term.column)
    case "arithmetic": {
      const left = evalRowTerm(env, term.left)
      const right = evalRowTerm(env, term.right)
      const nil = a.int(SQL_NULL)
      const missing = a.or(a.cmp("=", left, nil), a.cmp("=", right, nil))
      return a.it(missing, nil, a.arithmetic(term.op, left, right))
    }
  }
}

interface TruthPair<B> {
  readonly yes: B
  readonly no: B
}

const truthPair = <N, B>(env: RowEnvironment<N, B>, pred: RowPredicate): TruthPair<B> => {
  const a = env.algebra
  if (pred.kind === "not") {
    const inner = truthPair(env, pred.inner)
    return { yes: inner.no, no: inner.yes }
  }
  if (pred.kind === "and" || pred.kind === "or") {
    const left = truthPair(env, pred.left)
    const right = truthPair(env, pred.right)
    return pred.kind === "and" ? { yes: a.and(left.yes, right.yes), no: a.or(left.no, right.no) } : { yes: a.or(left.yes, right.yes), no: a.and(left.no, right.no) }
  }
  if (pred.kind === "exists") {
    const yes = a.or(
      ...auxIndexes.map((index) => {
        const scoped = { ...env, current: (col: string) => (col.startsWith("outer.") ? env.current(col.slice("outer.".length)) : env.auxiliary(pred.relation, index, col)) }
        return a.and(env.present(pred.relation, index), truthPair(scoped, pred.condition).yes)
      })
    )
    return { yes, no: a.not(yes) }
  }
  const nil = a.int(SQL_NULL)
  if (pred.kind === "compare") {
    const left = evalRowTerm(env, pred.left)
    const right = evalRowTerm(env, pred.right)
    const known = a.and(a.cmp("!=", left, nil), a.cmp("!=", right, nil))
    const yes = a.cmp(pred.op, left, right)
    return { yes: a.and(known, yes), no: a.and(known, a.not(yes)) }
  }
  if (pred.kind !== "truth" && pred.kind !== "is-null") throw new Error("unknown row predicate")
  const val = evalRowTerm(env, pred.value)
  return pred.kind === "is-null" ? { yes: a.cmp("=", val, nil), no: a.cmp("!=", val, nil) } : { yes: a.cmp("=", val, a.int(1)), no: a.cmp("=", val, a.int(0)) }
}

export const evalRowWhere = <N, B>(env: RowEnvironment<N, B>, pred: RowPredicate | undefined): B => (pred !== undefined ? truthPair(env, pred).yes : env.algebra.bool(true))

export interface SpendFields {
  readonly columns: readonly string[]
  readonly inputs: ReadonlyMap<string, string>
  readonly strings: ReadonlyMap<string, number>
  readonly auxiliary: ReadonlyMap<string, readonly string[]>
}

export const fieldsOf = (spend: RelationalSpend): SpendFields => {
  const columns = new Set([spend.field, "id", ...spend.update.assignments.map(([column]) => column)])
  const inputs = new Map<string, string>()
  const strings = new Map<string, number>()
  const auxiliary = new Map<string, Set<string>>()
  const scalar = (expr: RowTerm, relation?: string): void => {
    if (expr.kind === "column" && relation !== undefined && !expr.column.startsWith("outer.")) auxiliary.get(relation)!.add(expr.column)
    else if (expr.kind === "column" || expr.kind === "observed") columns.add(expr.column.startsWith("outer.") ? expr.column.slice("outer.".length) : expr.column)
    else if (expr.kind === "input") inputs.set(expr.key, expr.label)
    else if (expr.kind === "constant" && typeof expr.value === "string" && !strings.has(expr.value)) strings.set(expr.value, RESOURCE_MAX + 1 + strings.size)
    else if (expr.kind === "arithmetic") {
      scalar(expr.left, relation)
      scalar(expr.right, relation)
    }
  }
  const inspect = (p: RowPredicate, relation?: string): void => {
    if (p.kind === "compare") {
      scalar(p.left, relation)
      scalar(p.right, relation)
    } else if (p.kind === "is-null" || p.kind === "truth") scalar(p.value, relation)
    else if (p.kind === "not") inspect(p.inner, relation)
    else if (p.kind === "exists") {
      if (!auxiliary.has(p.relation)) auxiliary.set(p.relation, new Set())
      inspect(p.condition, p.relation)
    } else if (p.kind === "and" || p.kind === "or") {
      inspect(p.left, relation)
      inspect(p.right, relation)
    }
  }
  if (spend.readWhere !== undefined) inspect(spend.readWhere)
  inspect(spend.check)
  if (spend.update.where !== undefined) inspect(spend.update.where)
  spend.update.assignments.forEach(([, value]) => scalar(value))
  if (spend.limit !== undefined) scalar(spend.limit)
  return { columns: [...columns], inputs, strings, auxiliary: new Map([...auxiliary].map(([name, cols]) => [name, [...cols]])) }
}

export const literalOf = (fields: SpendFields, value: ScalarLiteral): number =>
  value === null ? SQL_NULL : typeof value === "string" ? fields.strings.get(value)! : typeof value === "boolean" ? Number(value) : value

export const initialName = (fields: SpendFields, row: number, field: string): string => `initial_${row}_${fields.columns.indexOf(field)}`
export const inputName = (fields: SpendFields, worker: Worker, key: string): string => `input_${worker}_${[...fields.inputs.keys()].indexOf(key)}`
export const presentName = (fields: SpendFields, relation: string, row: number): string => `auxPresent_${[...fields.auxiliary.keys()].indexOf(relation)}_${row}`
export const auxName = (fields: SpendFields, relation: string, row: number, col: string): string =>
  `aux_${[...fields.auxiliary.keys()].indexOf(relation)}_${row}_${fields.auxiliary.get(relation)!.indexOf(col)}`

const concrete: RowAlgebra<number, boolean> = {
  int: (n) => n,
  bool: (b) => b,
  it: (guard, yes, no) => (guard ? yes : no),
  and: (...parts) => parts.every(Boolean),
  or: (...parts) => parts.some(Boolean),
  not: (p) => !p,
  cmp: (op, a, b) => (op === "=" ? a === b : op === "!=" ? a !== b : op === "<" ? a < b : op === "<=" ? a <= b : op === ">" ? a > b : a >= b),
  arithmetic: (op, a, b) => (op === "+" ? a + b : a - b),
}

export const replaySpend = (spend: RelationalSpend, fields: SpendFields, model: ReadonlyMap<string, number>): string | undefined => {
  const val = (name: string): number => {
    const found = model.get(name)
    if (found === undefined || !Number.isSafeInteger(found)) throw new Error("missing or non-exact model value")
    return found
  }
  try {
    const rows = rowIndexes.map((row) => new Map(fields.columns.map((column) => [column, val(initialName(fields, row, column))])))
    const read = new Map<Worker, ReadonlyMap<string, number>>()
    const locks = new Map<Worker, ReadonlySet<number>>()
    const events = WORKERS.flatMap((worker) => (["read", "write"] as const).map((kind) => ({ kind, worker, order: val(`${kind}_${worker}`) }))).sort((a, b) => a.order - b.order)
    const envAt = (worker: Worker, row: number): RowEnvironment<number, boolean> => ({
      algebra: concrete,
      literal: (v) => literalOf(fields, v),
      input: (key) => val(inputName(fields, worker, key)),
      observed: (field) => read.get(worker)?.get(field) ?? SQL_NULL,
      current: (field) => rows[row]!.get(field)!,
      auxiliary: (relation, i, field) => val(auxName(fields, relation, i, field)),
      present: (relation, i) => val(presentName(fields, relation, i)) === 1,
    })
    if (new Set(events.map((e) => e.order)).size !== events.length) return undefined
    if (spend.serializable && events[0]?.worker !== events[1]?.worker) return undefined
    const trace: string[] = []
    const charged = rowIndexes.map(() => 0)
    const initial = rows.map((row) => row.get(spend.field)!)
    let violates = false
    for (const event of events) {
      const other = event.worker === "A" ? "B" : "A"
      if (event.kind === "read") {
        const selected = rowIndexes.filter((row) => evalRowWhere(envAt(event.worker, row), spend.readWhere))
        if (spend.singleResult && selected.length !== 1) return undefined
        const pick = val(`row_${event.worker}`)
        if (!selected.includes(pick) || (spend.lockRead && selected.some((row) => locks.get(other)?.has(row)))) return undefined
        read.set(event.worker, new Map(rows[pick]))
        if (spend.lockRead) locks.set(event.worker, new Set(selected))
        trace.push(`${event.worker} reads row ${pick} ${spend.field} = ${rows[pick]!.get(spend.field)}`)
        continue
      }
      if (!read.has(event.worker)) return undefined
      const matching = rowIndexes.filter((row) => {
        const env = envAt(event.worker, row)
        return evalRowWhere(env, spend.check) && evalRowWhere(env, spend.update.where)
      })
      if (matching.some((row) => locks.get(other)?.has(row))) return undefined
      for (const row of matching) {
        const env = envAt(event.worker, row)
        const next = spend.update.assignments.map(([field, term]) => [field, evalRowTerm(env, term)] as const)
        const before = rows[row]!.get(spend.field)!
        const limit = spend.limit === undefined ? undefined : evalRowTerm(env, spend.limit)
        const debit = spend.debit !== undefined ? evalRowTerm(env, spend.debit) : undefined
        if (debit !== undefined) {
          if (!Number.isSafeInteger(debit) || debit === SQL_NULL) return undefined
          charged[row] = charged[row]! + debit
          if (!Number.isSafeInteger(charged[row])) return undefined
          if (charged[row]! > initial[row]!) violates = true
        }
        for (const [field, term] of next) rows[row]!.set(field, term)
        const after = rows[row]!.get(spend.field)!
        if (after === SQL_NULL || !Number.isSafeInteger(after)) return undefined
        if (limit === undefined ? after < 0 : before <= limit && after > limit) violates = true
        trace.push(`${event.worker} writes row ${row}: ${before} -> ${after}${debit !== undefined ? ` (debit ${debit})` : ""}`)
      }
      if (matching.length === 0) trace.push(`${event.worker} skips write`)
      locks.delete(event.worker)
    }
    return violates ? trace.join("; ") : undefined
  } catch {
    return undefined
  }
}

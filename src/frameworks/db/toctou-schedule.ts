// Encode two independent reads and two writes ordered by distinct schedule
// ranks. Each write tests its WHERE against the current row and evaluates all
// SET terms against the same pre-write row. The application guard reads the
// snapshot; version comparisons therefore implement CAS without a magic flag.
import type { RelationalSpend } from "./toctou-relational"
import {
  auxIndexes,
  auxName,
  evalRowTerm,
  evalRowWhere,
  fieldsOf,
  initialName,
  inputName,
  literalOf,
  presentName,
  RESOURCE_MAX,
  rowIndexes,
  SQL_NULL,
  WORKERS,
  type RowAlgebra,
  type RowEnvironment,
  type SpendFields,
  type Worker,
} from "./toctou-execution"

const eq = (a: string, b: string): string => `(= ${a} ${b})`
const and = (...xs: readonly string[]): string => (xs.length === 0 ? "true" : xs.length === 1 ? xs[0]! : `(and ${xs.join(" ")})`)
const or = (...xs: readonly string[]): string => (xs.length === 0 ? "false" : xs.length === 1 ? xs[0]! : `(or ${xs.join(" ")})`)
const not = (a: string): string => `(not ${a})`
const ite = (c: string, a: string, b: string): string => `(ite ${c} ${a} ${b})`
const int = (v: number): string => (v < 0 ? `(- ${-v})` : String(v))
const lt = (a: string, b: string): string => `(< ${a} ${b})`
const le = (a: string, b: string): string => `(<= ${a} ${b})`
const implies = (a: string, b: string): string => `(=> ${a} ${b})`
const algebra: RowAlgebra<string, string> = {
  int,
  bool: String,
  it: ite,
  and,
  or,
  not,
  cmp: (op, a, b) => (op === "!=" ? not(eq(a, b)) : `(${op} ${a} ${b})`),
  arithmetic: (op, a, b) => `(${op} ${a} ${b})`,
}

export interface SpendQuery {
  readonly fields: SpendFields
  readonly reachability: string
  readonly violation: string
}

export const buildSpendQuery = (spend: RelationalSpend): SpendQuery => {
  const fields = fieldsOf(spend)
  const declarations: string[] = []
  const constraints: string[] = []
  const writes: string[] = []
  const violations: string[] = []
  const declare = (name: string, sort = "Int"): void => {
    declarations.push(`(declare-const ${name} ${sort})`)
  }
  const constrain = (expr: string): void => {
    constraints.push(`(assert ${expr})`)
  }
  const define = (name: string, expr: string, sort = "Int"): void => {
    declare(name, sort)
    constrain(eq(name, expr))
  }
  const between = (name: string, min: number, max: number): void => constrain(and(le(int(min), name), le(name, int(max))))
  const keyCol = (column: string): number => fields.columns.indexOf(column)
  const current = (w: Worker, row: number, column: string): string => `current_${w}_${row}_${keyCol(column)}`
  const snapshot = (w: Worker, row: number, column: string): string => `snapshot_${w}_${row}_${keyCol(column)}`
  const observed = (w: Worker, column: string): string => `observed_${w}_${keyCol(column)}`
  const after = (w: Worker, row: number, column: string): string => `after_${w}_${row}_${keyCol(column)}`
  const writing = (w: Worker, row: number): string => `writing_${w}_${row}`
  const selected = (w: Worker, row: number): string => `selected_${w}_${row}`
  const envAt = (w: Worker, get: (field: string) => string): RowEnvironment<string, string> => ({
    algebra,
    literal: (val) => int(literalOf(fields, val)),
    input: (key) => inputName(fields, w, key),
    observed: (field) => observed(w, field),
    current: get,
    auxiliary: (relation, index, field) => auxName(fields, relation, index, field),
    present: (relation, index) => eq(presentName(fields, relation, index), "1"),
  })
  for (const row of rowIndexes) {
    for (const column of fields.columns) {
      const name = initialName(fields, row, column)
      declare(name)
      between(name, column === spend.field ? 0 : SQL_NULL, column === spend.field ? RESOURCE_MAX : Number.MAX_SAFE_INTEGER)
      if (column === "id") constrain(not(eq(name, int(SQL_NULL))))
    }
  }
  constrain(`(distinct ${rowIndexes.map((row) => initialName(fields, row, "id")).join(" ")})`)
  for (const [relation, columns] of fields.auxiliary) {
    for (const row of auxIndexes) {
      const present = presentName(fields, relation, row)
      declare(present)
      between(present, 0, 1)
      for (const col of columns) {
        const name = auxName(fields, relation, row, col)
        declare(name)
        between(name, SQL_NULL, Number.MAX_SAFE_INTEGER)
      }
    }
  }
  for (const worker of WORKERS) {
    const other = worker === "A" ? "B" : "A"
    const read = `read_${worker}`
    const write = `write_${worker}`
    const chosen = `row_${worker}`
    declare(read)
    between(read, 0, 3)
    declare(write)
    between(write, 0, 3)
    declare(chosen)
    between(chosen, 0, rowIndexes.length - 1)
    constrain(lt(read, write))
    for (const [input] of fields.inputs) {
      const name = inputName(fields, worker, input)
      declare(name)
      between(name, SQL_NULL + 1, Number.MAX_SAFE_INTEGER)
    }
    for (const column of fields.columns) {
      const select = rowIndexes
        .slice(0, -1)
        .reduceRight((rest, row) => ite(eq(chosen, int(row)), snapshot(worker, row, column), rest), snapshot(worker, rowIndexes.at(-1)!, column))
      define(observed(worker, column), select)
    }
    if (spend.limit !== undefined) {
      const limit = evalRowTerm(
        envAt(worker, (f) => observed(worker, f)),
        spend.limit
      )
      for (const row of rowIndexes) constrain(le(initialName(fields, row, spend.field), limit))
    }
    for (const row of rowIndexes) {
      const snapshotEnv = envAt(worker, (f) => snapshot(worker, row, f))
      const writeEnv = envAt(worker, (f) => current(worker, row, f))
      define(selected(worker, row), evalRowWhere(snapshotEnv, spend.readWhere), "Bool")
      constrain(implies(eq(chosen, int(row)), selected(worker, row)))
      // A successful FindUnique lookup returns its sole matching row. A
      // FindFirst lookup may pick one of several matches and cannot use this.
      if (spend.singleResult) constrain(implies(selected(worker, row), eq(chosen, int(row))))
      define(writing(worker, row), and(evalRowWhere(writeEnv, spend.check), evalRowWhere(writeEnv, spend.update.where)), "Bool")
      if (spend.lockRead) {
        const heldAt = (step: string): string => and(selected(other, row), lt(`read_${other}`, step), lt(step, `write_${other}`))
        constrain(not(and(selected(worker, row), heldAt(read))))
        constrain(not(and(writing(worker, row), heldAt(write))))
      }
      for (const column of fields.columns) {
        const initial = initialName(fields, row, column)
        const updated = after(other, row, column)
        define(current(worker, row, column), ite(lt(`write_${other}`, write), updated, initial))
        define(snapshot(worker, row, column), ite(lt(`write_${other}`, read), updated, initial))
        const assignment = spend.update.assignments.find(([name]) => name === column)?.[1]
        const prior = current(worker, row, column)
        const next = assignment !== undefined ? ite(writing(worker, row), evalRowTerm(writeEnv, assignment), prior) : prior
        define(after(worker, row, column), next)
      }
      const updated = after(worker, row, spend.field)
      const old = current(worker, row, spend.field)
      writes.push(writing(worker, row))
      between(updated, -RESOURCE_MAX, RESOURCE_MAX)
      const limit = spend.limit !== undefined ? evalRowTerm(writeEnv, spend.limit) : undefined
      const resourceViolation = limit === undefined ? lt(updated, "0") : and(le(old, limit), lt(limit, updated))
      if (spend.debit !== undefined) {
        const debit = evalRowTerm(writeEnv, spend.debit)
        const charged = `charged_${worker}_${row}`
        define(charged, ite(writing(worker, row), debit, "0"))
        between(charged, -RESOURCE_MAX, RESOURCE_MAX)
        const previous = ite(lt(`write_${other}`, write), `charged_${other}_${row}`, "0")
        violations.push(and(writing(worker, row), or(resourceViolation, lt(initialName(fields, row, spend.field), `(+ ${charged} ${previous})`))))
      } else violations.push(and(writing(worker, row), resourceViolation))
    }
  }
  constrain("(distinct read_A write_A read_B write_B)")
  if (spend.serializable) constrain(or(lt("write_A", "read_B"), lt("write_B", "read_A")))
  const base = ["(set-logic QF_LIA)", ...declarations, ...constraints]
  return {
    fields,
    reachability: [...base, `(assert ${or(...writes)})`, "(check-sat)"].join("\n"),
    violation: [...base, `(assert ${or(...violations)})`, "(check-sat)", "(get-model)"].join("\n"),
  }
}

import { parseSmtIntModel } from "../../verify/deep/concurrency/interleaving-z3"
import { runZ3Smt2 } from "../../verify/smt"
import { optZ3Fields, type FrameworkComposeOptions } from "../compose-helpers"
import type { KeyPredicate, RaceKey } from "./race-terms"
import type { TenantModel } from "./tenant-model"

const eq = (a: string, b: string): string => `(= ${a} ${b})`
const num = (v: number): string => (v === -1 ? "(- 1)" : String(v))
const and = (xs: readonly string[]): string => (xs.length === 0 ? "true" : xs.length === 1 ? xs[0]! : `(and ${xs.join(" ")})`)
const or = (xs: readonly string[]): string => (xs.length === 0 ? "false" : xs.length === 1 ? xs[0]! : `(or ${xs.join(" ")})`)
const not = (x: string): string => `(not ${x})`

interface Encoding {
  readonly scalar: (v: RaceKey) => string
  readonly keys: ReadonlyMap<string, string>
  readonly minimum: (key: string) => number
  readonly row: (field: string) => string
  readonly owner: string
}
const encode = (model: TenantModel): Encoding => {
  const keys = new Map<string, string>()
  const literals = new Map<string, number>([["null", 0]])
  const scalar = (value: RaceKey): string => {
    if (value.kind === "undefined") return "-1"
    if (value.kind === "literal") {
      const key = JSON.stringify(value.value)
      const previous = literals.get(key)
      if (previous !== undefined) return String(previous)
      const fresh = literals.size
      literals.set(key, fresh)
      return String(fresh)
    }
    const prev = keys.get(value.key)
    if (prev !== undefined) return prev
    const fresh = `input${keys.size}`
    keys.set(value.key, fresh)
    return fresh
  }
  const add = (p: KeyPredicate): void => {
    if (p.kind === "equal") scalar(p.value)
    else if (p.kind === "not") add(p.inner)
    else p.args.forEach(add)
  }
  add(model.where)
  const row = (col: string): string => `column${model.fields.indexOf(col)}`
  return { scalar, keys, row, minimum: (key) => (model.optional.has(key) ? -1 : 1), owner: model.anchor !== undefined ? scalar(model.anchor) : "owner" }
}

const dafnyWhere = (w: KeyPredicate, model: TenantModel, enc: Encoding, lines: string[]): string => {
  let value: string
  if (w.kind === "equal") value = `PrismaWhere(row, FieldEquals(${model.fields.indexOf(w.field)}, ${enc.scalar(w.value)}))`
  else if (w.kind === "not") value = `NotWhereResult(${dafnyWhere(w.inner, model, enc, lines)})`
  else {
    const parts = w.args.map((p) => dafnyWhere(p, model, enc, lines))
    const group = parts.reduce((tail, head) => `CombineWhereResult(${head}, ${tail}, ${w.kind === "or"})`, "Omitted")
    value = w.kind === "or" ? `OrWhereResult(${group})` : group
  }
  const name = `filter${lines.length}`
  lines.push(`    var ${name} := ${value};`)
  return name
}

export const buildTenantMethod = (name: string, model: TenantModel): string => {
  const e = encode(model)
  const inputs = [...e.keys.values(), ...model.fields.map(e.row), ...(model.anchor === undefined ? ["owner"] : [])]
  const data = model.fields.map((field, i) => `${i} := ${e.row(field)}`).join(", ")
  const pre = [...e.keys].map(([key, v]) => `    requires ${v} >= ${e.minimum(key)}`)
  const rowFacts = model.fields.map((f) => `    requires ${e.row(f)} >= ${f === model.ownerField ? 1 : 0}`)
  const fragments: string[] = []
  const root = dafnyWhere(model.where, model, e, fragments)
  return [
    `  method ${name}(${inputs.map((v) => `${v}: int`).join(", ")}) returns (foreignAffected: bool)`,
    ...pre,
    ...rowFacts,
    ...(model.anchor === undefined ? ["    requires owner > 0"] : []),
    "    ensures !foreignAffected",
    "  {",
    `    var row: map<nat, int> := map[${data}];`,
    ...fragments,
    `    foreignAffected := ${e.row(model.ownerField)} != ${e.owner} && !${root}.Rejected?;`,
    "  }",
  ].join("\n")
}

interface Logic {
  readonly test: string
  readonly active: string
}
const filter = (where: KeyPredicate, e: Encoding): Logic => {
  if (where.kind === "equal") {
    const raw = e.scalar(where.value)
    const value = raw === "-1" ? num(-1) : raw
    return { test: eq(e.row(where.field), value), active: not(eq(value, num(-1))) }
  }
  if (where.kind === "not") {
    const item = filter(where.inner, e)
    return { test: not(item.test), active: item.active }
  }
  const children = where.args.map((p) => filter(p, e))
  const active = or(children.map((x) => x.active))
  return where.kind === "or" ? { test: or(children.map((x) => and([x.active, x.test]))), active: "true" } : { test: and(children.map((x) => or([not(x.active), x.test]))), active }
}

const evalWhere = (model: TenantModel, e: Encoding, inputs: ReadonlyMap<string, number>, w: KeyPredicate): boolean | undefined => {
  const read = (name: string): number => (/^-?\d+$/.test(name) ? Number(name) : inputs.get(name)!)
  if (w.kind === "equal") {
    const wanted = read(e.scalar(w.value))
    return wanted === -1 ? undefined : wanted === read(e.row(w.field))
  }
  if (w.kind === "not") {
    const answer = evalWhere(model, e, inputs, w.inner)
    return answer !== undefined ? !answer : undefined
  }
  const results = w.args.map((p) => evalWhere(model, e, inputs, p)).filter((v) => v !== undefined)
  return w.kind === "or" ? results.some(Boolean) : results.length > 0 ? results.every(Boolean) : undefined
}

export const confirmTenant = async (model: TenantModel, ruleId: string, opts: FrameworkComposeOptions, witness: boolean): Promise<{ status: string; trace?: string }> => {
  const e = encode(model)
  const where = filter(model.where, e)
  const inputDecls = [...e.keys].flatMap(([key, name]) => [`(declare-const ${name} Int)`, `(assert (>= ${name} ${num(e.minimum(key))}))`])
  for (const col of model.fields) inputDecls.push(`(declare-const ${e.row(col)} Int)`, `(assert (>= ${e.row(col)} ${col === model.ownerField ? 1 : 0}))`)
  if (model.anchor === undefined) inputDecls.push("(declare-const owner Int)", "(assert (> owner 0))")
  const body = [
    "(set-logic QF_LIA)",
    ...inputDecls,
    `(assert ${or([not(where.active), where.test])})`,
    ...(witness ? [`(assert ${not(eq(e.row(model.ownerField), e.owner === "-1" ? "(- 1)" : e.owner))})`] : []),
    "(check-sat)",
    ...(witness ? ["(get-model)"] : []),
  ].join("\n")
  const checked = await runZ3Smt2(body, { logic: "QF_LIA", ruleId, ...optZ3Fields(opts) })
  const values = parseSmtIntModel(checked.model)
  const answer = witness && checked.status === "sat" ? evalWhere(model, e, values, model.where) : false
  const owner = /^-?\d+$/.test(e.owner) ? Number(e.owner) : values.get(e.owner)
  const foreign = values.get(e.row(model.ownerField))
  return {
    status: checked.status,
    ...(answer !== false && owner !== undefined && foreign !== undefined && foreign !== owner
      ? {
          trace: `The WHERE matches a row with ${model.ownerField}=${foreign} for a request scoped to ${owner === -1 ? "an undefined tenant value" : `tenant ${owner}`}.`,
        }
      : {}),
  }
}

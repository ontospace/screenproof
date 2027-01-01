import type { EngineReceipt } from "../../receipt"
import { runZ3Smt2 } from "../smt"
import { resolveTypeAlias } from "./lower-type-aliases"
import { instDecl, typeKey } from "./lower-type-shapes"
import type { IrExpr, IrFunction, IrModule, IrType, TrustBoundaryNote, TsDafnyVerifyOptions } from "./types"

interface Test {
  // Necessary conditions for true and false. An unmodeled atom may have
  // either value. Negation must swap the two approximations.
  yes: string
  no: string
}
const unknown: Test = { yes: "true", no: "true" }
const neg = (a: Test): Test => ({ yes: a.no, no: a.yes })
const exact = (p: string): Test => ({ yes: p, no: "(not " + p + ")" })
const and = (a: Test, b: Test): Test => ({ yes: `(and ${a.yes} ${b.yes})`, no: `(or ${a.no} ${b.no})` })
const or = (a: Test, b: Test): Test => neg(and(neg(a), neg(b)))
interface Sequence {
  len: string
  slots: string
}
const exists = (xs: Sequence, k: string) => `(and (<= 0 ${k}) (< ${k} ${xs.len}) (select ${xs.slots} ${k}))`

/** Universal instantiation at one arbitrary missing key. Each true
 * precondition must be true at that key. The converse is not required.
 * Keep lengths and presence bits symbolic across all input arrays. */
const necessary = (requirements: readonly IrExpr[], arrays: ReadonlyMap<string, Sequence>) => {
  const bound = new Set<string>()
  const subject = (e: IrExpr) => (e.kind === "var" && !bound.has(e.name) ? arrays.get(e.name) : undefined)
  const integer = (e: IrExpr): string | undefined => {
    if (e.kind === "int" && e.raw === undefined && Number.isSafeInteger(e.value) && e.value >= 0) return String(e.value)
    if (e.kind === "len") return subject(e.target)?.len
    if (e.kind === "var" && bound.has(e.name)) return "key"
    return undefined
  }
  // For equality against a definitely present value, and for the ordered
  // numeric relations, a missing read cannot make the comparison true.
  const occupied = (e: IrExpr): string | undefined => {
    if (e.kind === "call" && e.name === "Some" && e.args.length === 1) return occupied(e.args[0]!)
    if (e.kind !== "index") return undefined
    const array = subject(e.target)
    const key = integer(e.index)
    return array && key !== undefined ? exists(array, key) : undefined
  }
  const known = (e: IrExpr) => ["int", "real", "string", "bool"].includes(e.kind) || integer(e) !== undefined
  const go = (e: IrExpr): Test => {
    if (e.kind === "bool") return exact(String(e.value))
    if (e.kind === "quant" && !e.elementRefinement && e.vars.every((v) => !bound.has(v.name) && (!v.type || (v.type.kind === "prim" && ["int", "nat"].includes(v.type.name))))) {
      for (const v of e.vars) bound.add(v.name)
      const result = go(e.body)
      for (const v of e.vars) bound.delete(v.name)
      return e.quantifier === "forall" ? { ...unknown, yes: result.yes } : { ...unknown, no: result.no }
    }
    if (e.kind === "unop" && e.op === "!") return neg(go(e.expr))
    if (e.kind === "isVariant") {
      const here = occupied(e.target)
      if (here) {
        if (e.ctorName === "None") return { ...unknown, no: here }
        if (e.ctorName === "Some" || e.ctorName === "Null") return { ...unknown, yes: here }
      }
    }
    if (e.kind === "call" && ["OptionIsSome", "IsFinite", "IsInteger", "IsSafeInt"].includes(e.name) && e.args.length === 1)
      return { ...unknown, yes: occupied(e.args[0]!) ?? "true" }
    if (e.kind !== "binop") return unknown
    const { left, right, op } = e
    if (op === "&&") return and(go(left), go(right))
    if (op === "||") return or(go(left), go(right))
    if (op === "==>") return or(neg(go(left)), go(right))
    const l = integer(left),
      r = integer(right)
    const ordered = op === "<" || op === ">" || op === "<=" || op === ">="
    if (l !== undefined && r !== undefined && (ordered || op === "==" || op === "!=")) return exact(`(${op === "==" ? "=" : op === "!=" ? "distinct" : op} ${l} ${r})`)
    const x = occupied(left),
      y = occupied(right)
    if (ordered && (x || y)) return { ...unknown, yes: `(and ${x ?? "true"} ${y ?? "true"})` }
    if (op === "==" || op === "!=") {
      const present = known(left) ? y : known(right) ? x : undefined
      if (present) return op === "==" ? { ...unknown, yes: present } : { ...unknown, no: present }
    }
    return unknown
  }
  return requirements.map((e) => go(e).yes).filter((p) => p !== "true")
}

interface Coverage {
  readonly receipt?: EngineReceipt
}

/** A sequence carrier is sound for array reads only after discharging the
 * hole case. Store writes, bounds and call preconditions are still checked
 * on every native path. Missing objects cannot be inferred from TS '!'. */
export const proveArrayCoverage = async (mod: IrModule, fn: IrFunction, notes: readonly TrustBoundaryNote[], opts: TsDafnyVerifyOptions): Promise<Coverage | undefined> => {
  const source = mod.sourceFunctions?.get(fn.dafnyName) ?? fn
  const decls = new Map(mod.types.map((t) => [t.name, t]))
  const arrays = new Map<string, Sequence>()
  const reads = notes
    .filter((n) => n.check === "array-presence")
    .flatMap((n) => mod.sourceFunctions?.get(n.dafnyName ?? n.name)?.arrayElementReads ?? [{ kind: "unknown" } as const])
  const family = (t: IrType): string => {
    const type = resolveTypeAlias(t, decls)
    if (type.kind === "option") return family(type.inner)
    if (type.kind === "prim") return type.name === "bool" ? "boolean" : type.name === "string" ? "string" : type.name === "unit" ? "unknown" : "number"
    if (type.kind === "literal") return typeof type.value
    if (type.kind === "unknown") return "unknown"
    if (type.kind === "named" && !instDecl(type, decls)) return "unknown"
    return "object"
  }
  const families = new Set(reads.map(family))
  const relevant = (t: IrType) => families.has("unknown") || family(t) === "unknown" || families.has(family(t))
  // Do not project the occupancy of a nested input onto the outer array.
  // Unobserved payload families (for example Boolean flags stored inside
  // records whose outer array is read) need no occupancy hypothesis.
  const seen = new Set<string>()
  const nested = (t: IrType): boolean => {
    const type = resolveTypeAlias(t, decls)
    if (type.kind === "seq") return relevant(type.elem) || nested(type.elem)
    if (type.kind === "option") return nested(type.inner)
    if (type.kind === "tuple") return type.elems.some(nested)
    if (type.kind === "set") return nested(type.elem)
    if (type.kind === "map") return nested(type.key) || nested(type.value)
    if (type.kind === "result") return nested(type.ok) || nested(type.err)
    if (type.kind === "named") {
      const key = typeKey(type)
      if (seen.has(key)) return false
      if (seen.size >= 128) return true
      seen.add(key)
      const def = instDecl(type, decls)
      if (def?.kind === "record") return def.fields.some((f) => nested(f.type))
      if (def?.kind === "datatype") return def.variants.some((v) => v.fields.some((f) => nested(f.type)))
      return true
    }
    return type.kind === "unknown"
  }
  for (const { name, type } of source.params) {
    const t = resolveTypeAlias(type, decls)
    if (t.kind === "seq") {
      if (nested(t.elem)) return undefined
      if (relevant(t.elem)) arrays.set(name, { len: "size" + arrays.size, slots: "owns" + arrays.size })
    } else if (nested(t)) return undefined
  }
  if (arrays.size === 0) return {}
  const facts = necessary(source.requires, arrays)
  if (!facts.length) return undefined
  const seqs = [...arrays.values()]
  const script = [
    "(set-logic QF_AUFLIA)",
    "(declare-const key Int)",
    ...seqs.flatMap((xs) => [`(declare-const ${xs.len} Int)`, `(declare-const ${xs.slots} (Array Int Bool))`]),
    "(assert (<= 0 key))",
    ...seqs.map((xs) => `(assert (and (<= 0 ${xs.len}) (<= ${xs.len} 4294967295)))`),
    ...facts.map((f) => `(assert ${f})`),
    `(assert (not (and ${seqs.map((xs) => `(=> (< key ${xs.len}) (select ${xs.slots} key))`).join(" ")})))`,
    "(check-sat)",
  ].join("\n")
  const result = await runZ3Smt2(script, {
    logic: "QF_AUFLIA",
    seed: opts.seeds?.[0] ?? 0,
    ruleId: "ts-dafny/contract",
    timeoutMs: opts.timeoutMs,
    signal: opts.signal,
    z3Path: opts.z3Path,
    cache: opts.cache,
  })
  return result.status === "unsat" && result.receipt ? { receipt: result.receipt } : undefined
}

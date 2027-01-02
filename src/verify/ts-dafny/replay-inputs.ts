import { flatMapAsync, mapAsync } from "../../lang/ts/async"
import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness"
import { instDecl } from "./lower-type-shapes"
import { createTypeEnv, finiteTypeValues, resolveTypeAlias } from "./lower-types"
import { logicalFields } from "./record-own-properties"
import type { Value } from "./replay-values"
import type { IrExpr, IrField, IrFunction, IrModule, IrType } from "./types"

// Model names and version numbers are suggestions for replay, never evidence
// of a source binding. In particular method outputs can have several versions.
const modelScalars = (raw: string | undefined): (number | bigint)[] => {
  const values: (number | bigint)[] = []
  for (const line of raw?.split(/\r?\n/) ?? []) {
    const m = /^\s*\w+\s*=\s*(?:\(-\s+(\d+)\)|(-?\d+))\s*$/.exec(line)
    if (!m || line.length > 512) continue
    const x = BigInt(m[1] === undefined ? m[2]! : "-" + m[1])
    values.push(x)
    if (Number.isSafeInteger(Number(x))) values.push(Number(x))
  }
  return values
}

// A diagonal samples equal values for two numeric cursors. Before the
// Cartesian tail, try each sampled string/array with a single cursor at
// its end and other parameters at their base values. Keep the original
// domains and shared budget. Replay checks every source precondition.
const lengthBoundaries = function* (sets: readonly Value[][], base: Value[]): Generator<Value[]> {
  for (const [i, domain] of sets.entries()) {
    const tried = new Set<number>()
    for (const value of domain) {
      if (typeof value !== "string" && !Array.isArray(value)) continue
      const n = value.length
      if (!n || tried.has(n)) continue
      tried.add(n)
      for (const [j, other] of sets.entries()) {
        if (i === j || !other.includes(n)) continue
        const tuple = [...base]
        tuple[i] = value
        tuple[j] = n
        yield tuple
      }
    }
  }
}

// Keep the same product budget, but pair nonempty record collections
// with each finite selector and a nonzero numeric point. Otherwise all
// booleans can advance in lockstep while a required amount stays zero.
const collectionSelectors = function* (sets: readonly Value[][], finite: ReadonlySet<number>) {
  const selectors = new Set(finite)
  for (const [i, values] of sets.entries()) if (values.every((v) => typeof v === "boolean")) selectors.add(i)
  if (!selectors.size) return
  const base = sets.map((values) => (values.includes(1) ? 1 : values[0]))
  for (const [i, domain] of sets.entries()) {
    for (const value of domain) {
      if (!Array.isArray(value) || !value.some((item) => item !== null && typeof item === "object")) continue
      const row = base.with(i, value)
      yield row
      for (const j of selectors) if (i !== j) for (const selector of sets[j]!) if (!Object.is(row[j], selector)) yield row.with(j, selector)
    }
  }
}

/** Diagonal enumeration ensures that a large last domain cannot hide a
 * single-parameter counterexample. Incomplete search never establishes safety. */
const products = function* (sets: readonly Value[][], limit: number, finite: ReadonlySet<number> = new Set(), alignLengths = false): Generator<Value[]> {
  if (sets.some((s) => s.length === 0)) return
  const base = sets.map((s) => s[0])
  yield base
  if (!sets.length) return
  const sizes = sets.map((s) => s.length)
  let budget = limit - 1
  for (let i = 1; i < Math.max(...sizes); i++) {
    if (sets.length > 1) {
      if (--budget < 0) return
      yield sets.map((s) => s[i % s.length])
    }
    for (const [j, s] of sets.entries()) {
      if (i >= s.length) continue
      if (--budget < 0) return
      yield base.map((v, k) => (k === j ? s[i] : v))
    }
  }
  if (alignLengths) {
    for (const pair of lengthBoundaries(sets, base)) {
      if (--budget < 0) return
      yield pair
    }
  }
  for (const tuple of collectionSelectors(sets, finite)) {
    if (--budget < 0) return
    yield tuple
  }
  // Cycle finite selectors before advancing a large numeric domain. Otherwise
  // several integer parameters can exhaust the product before the second
  // enum value is paired with a feasible numeric tuple.
  const order = sizes.map((_, i) => i).sort((a, b) => Number(finite.has(b)) - Number(finite.has(a)))
  const digits = sizes.map(() => 0)
  while (budget > 0) {
    let pos = 0
    while (pos < sizes.length && digits[order[pos]!]! + 1 === sizes[order[pos]!]) {
      digits[order[pos]!] = 0
      pos++
    }
    if (pos === sizes.length) return
    const index = order[pos]!
    digits[index] = digits[index]! + 1
    if (digits.filter((n) => n > 0).length < 2) continue
    budget--
    yield sets.map((s, i) => s[digits[i]!])
  }
}

export const replayInputs = async (mod: IrModule, fn: IrFunction, raw?: string): Promise<Iterable<Value[]>> => {
  const env = createTypeEnv()
  for (const d of mod.sourceTypes ?? mod.types) env.decls.set(d.name, d)
  const literals = new Set<Value>(modelScalars(raw))
  const lengths = new Set<number>()
  const seen = new Set<IrExpr>()
  const collect = (e: IrExpr): void => {
    if (seen.has(e)) return
    seen.add(e)
    if (e.kind === "call" && e.name === "SpUtf16NumberFromInt" && e.args[0]?.kind === "int") {
      // Probe the boundary and adjacent UTF-16 code units. A range guard
      // on charCodeAt need not contain a literal string.
      const unit = e.args[0].value
      for (const code of [unit, unit - 1, unit + 1]) if (code >= 0 && code <= 65535) literals.add(String.fromCharCode(code))
    }
    if (e.kind === "int" && e.raw !== undefined) literals.add(BigInt(e.raw))
    else if (e.kind === "int" || e.kind === "real" || e.kind === "string") literals.add(e.value)
    if (e.kind === "binop" && (e.left.kind === "len" || e.right.kind === "len")) {
      const other = e.left.kind === "len" ? e.right : e.left
      if (other.kind === "int" && other.value >= 0 && other.value < 256) lengths.add(other.value)
    }
    for (const child of childrenOf(e)) collect(child)
  }
  for (const expr of fn.requires) collect(expr)
  const lengthGuard = [...seen].some((e) => e.kind === "len")
  for (const expr of [...fn.ensures, ...collectExprsFromStmts(fn.body)]) collect(expr)
  // A forwarding caller may not mention the boundary at which its
  // callee throws. Include the reachable exception predicates as source
  // input hints. Replay still evaluates the actual arguments and body.
  if (mod.sourceFunctions && [...mod.sourceFunctions.values()].some((f) => f.exceptional)) {
    const pending = new Set([fn])
    for (const f of pending) {
      if (f.exceptional) {
        collect(f.exceptional.allowed)
        collect(f.exceptional.normal)
      }
      const expressions = new Set(collectExprsFromStmts(f.body))
      for (const e of expressions) {
        if (e.kind === "call") {
          const callee = mod.sourceFunctions.get(e.name)
          if (callee) pending.add(callee)
        }
        for (const part of childrenOf(e)) expressions.add(part)
      }
    }
  }
  const signedZero = [...seen].some((e) => e.kind === "call" && e.name === "JsSameValue")
  const numbers = new Set<number>([0, 1, -1, 2])
  for (const x of [NaN, Infinity, -Infinity, -0.5, 0.5, -0, Number.MAX_SAFE_INTEGER, Number.MAX_VALUE, Number.MIN_VALUE]) numbers.add(x)
  const bigints = new Set<bigint>([0n, 1n, -1n, 2n])
  const strings = new Set<string>()
  for (const literal of literals) {
    if (typeof literal === "string") strings.add(literal)
    if (typeof literal === "number" && Number.isFinite(literal)) {
      numbers.add(literal)
      const data = new DataView(new ArrayBuffer(8))
      data.setFloat64(0, literal)
      const bits = data.getBigUint64(0)
      for (const delta of [-1n, 1n]) {
        data.setBigUint64(0, bits + delta)
        numbers.add(data.getFloat64(0))
      }
    }
    if (typeof literal === "number" && Number.isSafeInteger(literal)) {
      for (const n of [literal, -literal, literal + 1, literal - 1]) if (Number.isSafeInteger(n)) numbers.add(n)
    }
    if (typeof literal === "bigint") for (const n of [literal, -literal, literal + 1n, literal - 1n]) bigints.add(n)
  }
  strings.add("")
  strings.add("a")
  for (const n of lengths) for (const size of [n, n + 1, Math.max(n - 1, 0)]) strings.add("a".repeat(size))
  for (const str of ["x", "0", " ", "ß", "😀", "\u0000"]) strings.add(str)
  const fieldRows = async (fields: readonly IrField[], depth: number): Promise<Value[]> => {
    const absentProperty = Object.freeze({})
    const source = logicalFields(fields)
    const fieldsByType = await mapAsync(source, async (f) => (f.optional ? [absentProperty, ...(await samples(f.type, depth))] : await samples(f.type, depth)))
    const rows = Array.from(products(fieldsByType, 32))
    // A wide record exhausts a short array-element sample on variations
    // of its first fields. Include the diagonal IEEE boundaries without
    // changing the record or array budgets.
    const numeric = fieldsByType.find((values) => values.includes(NaN))
    if (numeric && rows.length > 2) {
      let pos = 2
      for (const n of [2, NaN, Infinity, -Infinity, Number.MIN_VALUE, Number.MAX_VALUE]) {
        const i = numeric.findIndex((v) => Object.is(v, n))
        if (i < 0) continue
        const edge = fieldsByType.map((values) => (values.includes(n) ? n : values[i % values.length]))
        const existing = rows.findIndex((values) => values.every((v, j) => Object.is(v, edge[j])))
        if (existing >= 0 && existing < pos) continue
        if (existing >= 0) rows.splice(existing, 1)
        rows.splice(pos++, 0, edge)
      }
    }
    return rows.slice(0, 32).map((values) => Object.fromEntries(source.flatMap((f, i) => (values[i] === absentProperty ? [] : [[f.name, values[i]]]))))
  }
  const requiredConstructors = new Map<string, string>()
  const collectConstructor = (requirement: IrExpr): void => {
    if (requirement.kind === "binop" && requirement.op === "&&") {
      collectConstructor(requirement.left)
      collectConstructor(requirement.right)
    } else if (requirement.kind === "isVariant" && requirement.target.kind === "var") {
      requiredConstructors.set(requirement.target.name, requirement.ctorName)
    }
  }
  fn.requires.forEach(collectConstructor)
  const memo = new Map<string, Value[]>()
  const samples = async (t: IrType, depth: number): Promise<Value[]> => {
    if (depth > 7) return []
    const element = t.kind === "seq" ? resolveTypeAlias(t.elem, env.decls) : undefined
    const holes = element?.kind === "option" && element.holeOnly
    // Slot presence belongs to the source domain even in nested arrays.
    const key = JSON.stringify(t)
    const cached = memo.get(key)
    if (cached) return cached
    const finite = await finiteTypeValues(t, env)
    if (finite !== undefined) return [...finite]
    const type = resolveTypeAlias(t, env.decls)
    const down = async (v: IrType) => await samples(v, depth + 1)
    memo.set(key, [])
    let values: Value[] = []
    switch (type.kind) {
      case "prim":
        if (type.runtime === "bigint") values = [...bigints]
        else if (type.name === "bool") values = [false, true]
        else if (type.name === "string") values = [...strings]
        else if (type.name === "nat") values = [...numbers].filter((n) => Number.isSafeInteger(n) && n >= 0)
        // Set uses SameValueZero. Keep the distinct -0 input available
        // for source clauses that observe the sign with Object.is.
        else if (type.name !== "unit") values = signedZero ? [...numbers, -0] : [...numbers]
        break
      case "option":
        if (type.absence !== "null") values.push(undefined)
        if (type.absence === "both" || type.absence === "null") values.push(null)
        if (!type.absentOnly) values.push(...(await down(type.inner)))
        break
      case "literal":
        values = [type.value]
        break
      case "tuple":
        values = [...products(await mapAsync(type.elems, down), 32)]
        break
      case "seq": {
        // A lifted slot's None stands for an absent own property.
        // Replaying it as a present undefined would change every/some/map.
        const payload = holes ? element.inner : type.elem
        const domain = (await down(payload)).filter((item) => !holes || !element.inputDefined || item !== undefined).slice(0, 16)
        values = [[], ...domain.map((v) => [v]), ...products([domain, domain], 128)]
        const sizes = new Set([1, 3, 4, ...lengths])
        for (const n of sizes) {
          if (n > 1 && domain.length)
            values.push(
              Array.from({ length: n }, () => domain[0]),
              Array.from({ length: n }, (_, i) => domain[i % domain.length])
            )
        }
        for (const n of sizes) {
          values.push(new Array<Value>(n))
          if (n > 1 && domain.length) {
            const first = new Array<Value>(n),
              last = new Array<Value>(n)
            first[0] = domain[0]
            last[n - 1] = domain[0]
            values.push(first, last)
          }
        }
        break
      }
      case "set":
        values = [new Set<Value>(), ...(await down(type.elem)).slice(0, 8).map((v) => new Set([v]))]
        break
      case "map": {
        if (type.objectProperties) {
          const keys = (await down(type.key)).filter((key): key is string => typeof key === "string")
          const items = await down(type.value)
          values = [{}, ...Array.from(products([keys, items], 32), ([k, v]) => Object.fromEntries([[k, v]]))]
          if (items.length && keys.length > 1) values.push(Object.fromEntries(keys.map((k) => [k, items[0]])))
          break
        }
        const keys = (await down(type.key)).slice(0, 16)
        const items = (await down(type.value)).slice(0, 12)
        const pairs = products([keys, items], 32)
        values = [new Map<Value, Value>(), ...Array.from(pairs, ([k, v]) => new Map([[k, v]]))]
        // A delete can preserve another key and two entries can own the
        // same object. Single-entry examples cannot replay either effect.
        if (items.length) {
          for (const [i, key] of keys.entries()) {
            for (const other of keys.slice(i + 1)) {
              const shared = new Map([
                [key, items[0]],
                [other, items[0]],
              ])
              if (shared.size !== 2) continue
              values.push(shared)
              if (items.length > 1)
                values.push(
                  new Map([
                    [key, items[0]],
                    [other, items[1]],
                  ])
                )
            }
          }
        }
        break
      }
      case "named": {
        if (type.name === "SpJsObject") values = [{}, [], {}]
        if (type.name === "SpTextOrObject") values = ["", "a"]
        if (type.name === "SpJsPayload") values = [Number.NaN, 0, -0, false, "", 0n, "ok", 1, {}, [], {}]
        const decl = instDecl(type, env.decls)
        if (decl?.kind === "record") values = await fieldRows(decl.fields, depth + 1)
        if (decl?.kind === "datatype" && decl.tagField) {
          const tag = decl.tagField
          for (const variant of decl.variants) {
            if (variant.tag === undefined) continue
            for (const v of await fieldRows(variant.fields, depth + 1)) values.push({ ...(v as object), [tag]: variant.tag })
          }
        }
        break
      }
    }
    memo.set(key, values)
    return values
  }
  return products(
    await mapAsync(fn.params, async (param) => {
      const values = await samples(param.type, 0)
      const required = requiredConstructors.get(param.name)
      const decl = required && instDecl(param.type, env.decls)
      if (!decl || decl.kind !== "datatype" || !decl.tagField) return values
      const variant = decl.variants.find(({ name }) => name === required)
      if (variant?.tag === undefined) return values
      const preferred: Value[] = []
      const others: Value[] = []
      for (const value of values) {
        const key = value !== null && typeof value === "object" ? (value as Record<string, Value>)[decl.tagField] : undefined
        if (key === variant.tag) preferred.push(value)
        else others.push(value)
      }
      // Order candidates only. The source evaluator still checks every requirement.
      return [...preferred, ...others]
    }),
    2048,
    new Set(await flatMapAsync(fn.params, async (p, i) => ((await finiteTypeValues(p.type, env)) !== undefined ? [i] : []))),
    lengthGuard
  )
}

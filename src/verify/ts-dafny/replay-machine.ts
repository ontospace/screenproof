import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { replayHeap } from "./replay-heap"
import { replayQuantifier, type Scope } from "./replay-quantifiers"
import { array, boundedLength, noReplay, numberOperand, numeric, replayArrayEdit, replayBinary, replayBuiltin, row, truth, lengthOf, type Value } from "./replay-values"
import type { ContractDirective, IrExpr, IrFunction, IrModule, IrRecordProperty, IrStmt } from "./types"

type Flow = { kind: "return"; value: Value } | { kind: "continue" | "break" | "assertion" } | { kind: "invariant"; clause: ContractDirective; iteration: number }
export interface Refutation {
  readonly kind: "postcondition" | "assertion" | "invariant" | "precondition" | "cycle" | "progress" | "recursive-progress" | "definedness"
  readonly detail?: string
  readonly completion?: "normal" | "throw"
  readonly before?: readonly number[]
  readonly after?: readonly number[]
  readonly previousIteration?: number
  readonly callee?: string
  readonly requirement?: string
  readonly clause?: ContractDirective
  readonly iteration?: number
  readonly index?: number
  readonly value?: Value
}

class FailedCall {
  constructor(readonly refutation: Refutation) {}
}
class AbruptCompletion {
  constructor(readonly callee: string) {}
}
// For scalar-only frames this key covers the complete mutable store. String
// encoding includes type tags and distinguishes NaN, signed zero and infinity.
const scalarState = (vars: Scope): string | undefined => {
  const entries = []
  for (const [name, value] of vars) {
    if (typeof value === "object" && value !== null) return
    entries.push([name, typeof value, Object.is(value, -0) ? "-0" : String(value)])
  }
  return JSON.stringify(entries)
}
const readsOld = (e: IrExpr): boolean => e.kind === "old" || childrenOf(e).some(readsOld)
const lookup = (scope: Scope, name: string) => (scope.has(name) ? scope.get(name) : noReplay())
const indexInto = (target: Value, index: Value): Value => {
  if (typeof target === "string" || Array.isArray(target)) return target[numeric(index)]
  if (target instanceof Map) return target.get(index)
  if (typeof index === "string" && Object.hasOwn(row(target), index)) return row(target)[index]
  return noReplay()
}

/** Execute only the typed IR, independently of the solver's assignments to
 * outputs or ghost variables. Never regard exhausting a budget as a verdict. */
export const createReplay = (mod: IrModule) => {
  const recursiveFrames = new Set(mod.functions.filter((f) => f.recursiveMap && f.hasReferenceModel).map((f) => f.dafnyName))
  const functions = new Map([...mod.functions, ...(mod.helperFunctions ?? [])].map((f) => [f.dafnyName, mod.sourceFunctions?.get(f.dafnyName) ?? f]))
  for (const [name, source] of mod.sourceFunctions ?? []) functions.set(name, source)
  const savedState = new WeakMap<IrFunction, boolean>()
  const needsHistory = (fn: IrFunction) => {
    const cached = savedState.get(fn)
    if (cached !== undefined) return cached
    const needed = fn.ensures.some(readsOld) || fn.requires.some(readsOld) || collectExprsFromStmts(fn.body).some(readsOld) || !!(fn.bodyExpr && readsOld(fn.bodyExpr))
    savedState.set(fn, needed)
    return needed
  }
  const constants = new Map((mod.sourceConsts ?? mod.consts).map((c) => [c.name, c.value]))
  const tags = new Map<string, { key: string; value: Value }>()
  for (const d of mod.sourceTypes ?? mod.types)
    if (d.kind === "datatype" && d.tagField) {
      for (const v of d.variants) if (v.tag !== undefined) tags.set(v.name, { key: d.tagField, value: v.tag })
    }
  let remaining = 300_000
  const attempt = (root: IrFunction, inputs: Value[], feasibilityOnly = false, detectCycles = false, detectDefinedness = false): Refutation | undefined => {
    const { identity, snapshot, equivalentKey } = replayHeap()
    const moduleValues = new Map<string, Value>()
    let domainEstablished = false
    let steps = 16_384
    const tick = () => {
      if (--steps < 0 || --remaining < 0) noReplay()
    }
    const call = (fn: IrFunction, args: Value[], depth: number, previous?: number): { value: Value; failure?: Refutation } => {
      if (depth > 64 || args.length !== fn.params.length || fn.isExtern) return noReplay()
      tick()
      const bindings: Scope = new Map(fn.params.map((p, i) => [p.name, args[i]]))
      const initial = new Map(bindings)
      let output: Value
      let distance: number | undefined
      let returned = false
      const before = needsHistory(fn) ? snapshot(initial) : undefined
      const receiver = (value: Value, operation: string): Value => {
        if (value != null) return value
        if (!detectDefinedness || !domainEstablished || feasibilityOnly) return noReplay()
        const where = returned ? " in the postcondition" : ""
        throw new FailedCall({ kind: "definedness", detail: operation + " on " + String(value) + where, ...(depth ? { callee: fn.name } : {}) })
      }
      const evalExpr = (e: IrExpr, vars: Scope = bindings): Value => {
        tick()
        const val = (expr: IrExpr) => evalExpr(expr, vars)
        const properties = (members: readonly IrRecordProperty[], base: Record<string, Value> = {}): Record<string, Value> => {
          const entries = members.map(({ name, value, ownKey }) => ({ name, value: val(value), ownKey }))
          const result = { ...base, ...Object.fromEntries(entries.filter(({ ownKey }) => ownKey === undefined).map(({ name, value }) => [name, value])) }
          for (const entry of entries) {
            if (entry.ownKey !== undefined && !truth(entry.value)) delete result[entry.ownKey]
          }
          return result
        }
        switch (e.kind) {
          case "bool":
          case "real":
          case "string":
            return e.value
          case "int":
            return e.raw === undefined ? e.value : BigInt(e.raw)
          case "null":
            return e.isUndefined === false ? null : undefined
          case "var": {
            if (vars.has(e.name)) return vars.get(e.name)
            if (moduleValues.has(e.name)) return moduleValues.get(e.name)
            const c = constants.get(e.name)
            if (!c) return noReplay()
            const value = val(c)
            moduleValues.set(e.name, value)
            return value
          }
          case "old":
            return before ? evalExpr(e.expr, new Map([...vars, ...before])) : noReplay()
          case "result":
            return returned ? output : noReplay()
          case "unop": {
            const arg = val(e.expr)
            if (e.op === "!") return !arg
            if (typeof arg === "bigint") return -arg
            return -numberOperand(arg)
          }
          case "binop": {
            const a = val(e.left)
            if (e.op === "&&") return a && val(e.right)
            if (e.op === "||") return a || val(e.right)
            if (e.op === "==>") return !truth(a) || truth(val(e.right))
            const b = val(e.right)
            if (e.snapshotEquality) return Object.is(identity(a), identity(b))
            if (e.op === "==" || e.op === "!=") return replayBinary(e.op, identity(a), identity(b), e.strict === true)
            if (e.op === "in" || e.op === "!in") return replayBinary(e.op, equivalentKey(b, a), b, e.strict === true)
            return replayBinary(e.op, a, b, e.strict === true)
          }
          case "ternary":
            return val(e.cond) ? val(e.thenExpr) : val(e.elseExpr)
          case "let": {
            const v = val(e.value)
            const inner = new Map(vars).set(e.name, v)
            for (const check of e.checks ?? []) {
              if (truth(evalExpr(check, inner))) continue
              if (!domainEstablished || feasibilityOnly || inPreconditions) return noReplay()
              throw new FailedCall({ kind: "assertion", ...(depth ? { callee: fn.name } : {}) })
            }
            if (e.structuralView) return v
            return evalExpr(e.body, inner)
          }
          case "quant":
            return replayQuantifier(e, vars, evalExpr)
          case "call": {
            const helper = functions.get(e.name)
            const values = e.args.map((arg, i) => (i === 0 && e.sourceMethod ? receiver(val(arg), "." + e.sourceMethod + "()") : val(arg)))
            if (e.name === "SpObjectKeys" || e.name === "SpFromEntries") receiver(values[0], e.name === "SpObjectKeys" ? "Object.keys" : "Object.fromEntries")
            if (e.materializeHoles) values[0] = [...array(receiver(values[0], "array iteration"))]
            if (e.ownSlotTest) {
              const [items, key] = values
              receiver(items, "own property lookup")
              return Array.isArray(items) && typeof key === "number" ? Object.hasOwn(items, key) : noReplay()
            }
            if (e.arrayEdit) return replayArrayEdit(e.arrayEdit, values)
            if (!helper) {
              if (e.name === "StrRepeat" && typeof values[0] === "string" && typeof values[1] === "number") {
                // ToIntegerOrInfinity runs before the range checks. Do not
                // treat the smaller replay allocation budget as a JS limit.
                const count = Math.trunc(values[1]) || 0
                if (count < 0 || !Number.isFinite(count) || values[0].length * count > Number.MAX_SAFE_INTEGER) {
                  if (!detectDefinedness || !domainEstablished || feasibilityOnly) return noReplay()
                  throw new FailedCall({ kind: "definedness", detail: "String.repeat throws RangeError", ...(depth ? { callee: fn.name } : {}) })
                }
                values[1] = count
              }
              if (e.name === "JsSameValue") return Object.is(identity(values[0]), identity(values[1]))
              if (["MapGet", "MapGetOption", "SeqIncludes", "SeqIncludesFrom", "SeqIndexOf", "SeqIndexOfClamp", "SeqLastIndexOf", "SeqLastIndexOfClamp"].includes(e.name))
                values[1] = equivalentKey(values[0], values[1])
              return replayBuiltin(e.name, values)
            }
            const sameDeclaration = helper.dafnyName === fn.dafnyName && helper.filePath === fn.filePath && helper.line === fn.line
            const result = call(helper, values, depth + 1, sameDeclaration ? distance : undefined)
            if (!result.failure) return result.value
            if (!domainEstablished) return noReplay()
            throw new FailedCall({ ...result.failure, callee: helper.name })
          }
          case "len":
            return lengthOf(receiver(val(e.target), "collection length"))
          case "field": {
            const v = val(e.target)
            if (e.unwrapOption) return v
            if (v == null && e.access === "optional") return undefined
            if (e.field === "Keys" && v instanceof Map) return new Set(v.keys())
            if (e.field === "Values" && v instanceof Map) return new Set(v.values())
            const obj = row(receiver(v, "property ." + e.field))
            if (e.ownKey !== undefined) return Object.hasOwn(obj, e.ownKey)
            return Object.hasOwn(obj, e.field) || obj[e.field] === undefined ? obj[e.field] : noReplay()
          }
          case "tupleItem":
            return array(receiver(val(e.target), "tuple access"))[e.position]
          case "index": {
            const target = val(e.target)
            if (target == null && e.access === "optional") return undefined
            const index = val(e.index)
            return indexInto(receiver(target, "indexed access"), target instanceof Map ? equivalentKey(target, index) : index)
          }
          case "indexUpdate": {
            const base = val(e.target),
              key = val(e.index),
              value = val(e.value)
            if (base instanceof Map) return new Map(base).set(key, value)
            const result = array(base).slice()
            result[boundedLength(numeric(key))] = value
            return result
          }
          case "seq":
          case "tuple":
            return e.elems.map(val)
          case "seqInit": {
            const len = boundedLength(numeric(val(e.len)))
            const input = e.mapSlots && e.len.kind === "len" ? array(val(e.len.target)) : undefined
            const output = new Array<ReturnType<typeof evalExpr>>(len)
            for (let i = 0; i < len; i++) {
              if (input && !(i in input)) continue
              const inner = new Map(vars).set(e.name, i)
              if (!truth(evalExpr(e.guard, inner))) return noReplay()
              output[i] = evalExpr(e.body, inner)
            }
            return output
          }
          case "mapInit": {
            const source = val(e.target)
            if (!(source instanceof Map)) return noReplay()
            return new Map(Array.from(source.keys(), (key) => [key, evalExpr(e.body, new Map(vars).set(e.name, key))]))
          }
          case "set":
            return new Set(e.elems.map(val))
          case "map":
            return new Map(e.entries.map(({ key, value }) => [val(key), val(value)]))
          case "record":
            return properties(e.fields)
          case "recordUpdate":
            return properties(e.updates, row(val(e.base)))
          case "datatypeCtor": {
            const tag = tags.get(e.ctorName)
            return tag ? { ...properties(e.args), [tag.key]: tag.value } : noReplay()
          }
          case "isVariant": {
            const obj = val(e.target)
            if (e.ctorName === "None") return obj === undefined
            if (e.ctorName === "Null") return obj === null
            if (e.ctorName === "Some") return obj !== undefined && obj !== null
            const tag = tags.get(e.ctorName)
            return tag ? row(obj)[tag.key] === tag.value : noReplay()
          }
          case "raw":
            return noReplay()
        }
      }
      const assign = (s: Extract<IrStmt, { kind: "assign" }>) => {
        const base = s.referenceTarget ? evalExpr(s.referenceTarget) : lookup(bindings, s.target)
        const edit = s.mutatesReference ?? s.collectionEdit
        if (edit === "set-edit") {
          if (!(base instanceof Set)) return noReplay()
          if (s.value.kind === "set" && s.value.elems.length === 0) {
            base.clear()
            return
          }
          if (s.value.kind !== "binop" || s.value.right.kind !== "set") return noReplay()
          for (const item of s.value.right.elems) {
            const value = evalExpr(item)
            if (s.value.op === "+") base.add(value)
            else if (s.value.op === "-") base.delete(value)
            else return noReplay()
          }
          return
        }
        if (edit === "map-edit") {
          if (!(base instanceof Map)) return noReplay()
          if (s.value.kind === "map" && s.value.entries.length === 0) {
            base.clear()
            return
          }
          if (s.value.kind !== "binop" || s.value.op !== "-" || s.value.right.kind !== "set") return noReplay()
          for (const key of s.value.right.elems) base.delete(evalExpr(key))
          return
        }
        const index = s.index ? evalExpr(s.index) : undefined
        const value = evalExpr(s.value)
        if (s.mutatesReference === "array-edit") {
          const a = array(base)
          const changed = array(value).slice()
          a.length = 0
          a.length = changed.length
          for (let i = 0; i < changed.length; i++) if (Object.hasOwn(changed, i)) a[i] = changed[i]
        } else if (s.mutatesReference === "record-field") {
          for (const [key, v] of Object.entries(row(value))) Object.defineProperty(row(base), key, { value: v, writable: true, enumerable: true, configurable: true })
        } else if (s.index) {
          if (base instanceof Map) base.set(index, value)
          else array(base)[boundedLength(numeric(index))] = value
        } else bindings.set(s.target, value)
      }
      const run = (stmts: readonly IrStmt[]): Flow | undefined => {
        for (const s of stmts) {
          tick()
          switch (s.kind) {
            case "varDecl":
              bindings.set(s.name, s.init ? evalExpr(s.init) : undefined)
              break
            case "ghost":
              bindings.set(s.name, evalExpr(s.expr))
              break
            case "expr":
              evalExpr(s.expr)
              break
            case "assert":
              if (!truth(evalExpr(s.expr))) return { kind: "assertion" }
              break
            case "assign":
              assign(s)
              break
            case "throw":
              throw new AbruptCompletion(fn.name)
            case "return":
              return { kind: "return", value: s.value ? evalExpr(s.value) : undefined }
            case "continue":
            case "break":
              return { kind: s.kind }
            case "if":
            case "block": {
              const branch = s.kind === "block" ? s.stmts : evalExpr(s.cond) ? s.thenBranch : (s.elseBranch ?? [])
              const flow = run(branch)
              if (flow) return flow
              break
            }
            case "while": {
              const clauses = s.invariantClauses ?? []
              const shift = s.invariants.length - clauses.length
              const visits = detectCycles && depth === 0 ? new Map<string, number>() : undefined
              let previousRank: number[] | undefined
              // At loop entry and after each back edge, including the one
              // that makes the guard false. Break and return bypass it.
              for (let iteration = 0; ; iteration++) {
                if (domainEstablished)
                  for (const [i, clause] of clauses.entries()) {
                    if (!truth(evalExpr(s.invariants[i + shift]!))) return { kind: "invariant", clause, iteration }
                  }
                if (!evalExpr(s.cond)) break
                if (visits && s.explicitDecreases) {
                  const after = s.decreases.map((item) => numeric(evalExpr(item)))
                  if (previousRank) {
                    const before = previousRank
                    const i = after.findIndex((v, k) => v !== before[k])
                    if (i < 0 || !(after[i]! < before[i]!)) throw new FailedCall({ kind: "progress", iteration, before, after })
                  }
                  previousRank = after
                }
                if (visits) {
                  const state = scalarState(bindings)
                  if (state !== undefined) {
                    const previousIteration = visits.get(state)
                    if (previousIteration !== undefined) throw new FailedCall({ kind: "cycle", iteration, previousIteration })
                    visits.set(state, iteration)
                  }
                }
                const flow = run(s.body)
                if (flow?.kind === "break") break
                if (flow && flow.kind !== "continue") return flow
                const step = run(s.step ?? [])
                if (step) return step
              }
              break
            }
            case "havoc":
              return noReplay()
          }
        }
        return undefined
      }
      let inPreconditions = true
      for (const [i, r] of fn.requires.entries()) {
        if (truth(evalExpr(r))) continue
        if (!domainEstablished || depth === 0) return noReplay()
        const offset = fn.requires.length - (fn.requiresText?.length ?? 0)
        const requirement = fn.requiresText?.[i - offset]
        throw new FailedCall({ kind: "precondition", callee: fn.name, index: i, ...(requirement ? { requirement } : {}) })
      }
      inPreconditions = false
      if (depth === 0) domainEstablished = true
      if (depth === 0 && feasibilityOnly) {
        if (fn.exceptional && !truth(evalExpr(fn.exceptional.normal, initial))) return noReplay()
        return { value: undefined }
      }
      // Compare the source expressions after the actual argument evaluation
      // and preconditions. The caller's value was saved at method entry,
      // before its body could mutate anything through an alias.
      if (domainEstablished && recursiveFrames.has(fn.dafnyName) && fn.decreases.length === 1) {
        distance = numeric(evalExpr(fn.decreases[0]!))
        if (previous !== undefined && !(distance < previous)) throw new FailedCall({ kind: "recursive-progress", callee: fn.name, before: [previous], after: [distance] })
      }
      if (fn.abruptOnly) throw new AbruptCompletion(fn.name)
      const execute = () => (fn.body.length || !fn.bodyExpr ? run(fn.body) : { kind: "return" as const, value: evalExpr(fn.bodyExpr) })
      let flow
      try {
        flow = execute()
      } catch (error) {
        if (!(error instanceof AbruptCompletion) || depth !== 0 || !domainEstablished) throw error
        if (fn.exceptional && truth(evalExpr(fn.exceptional.allowed, initial)) && !truth(evalExpr(fn.exceptional.normal, initial))) return { value: undefined }
        throw new FailedCall({ kind: "definedness", completion: "throw", detail: "uncaught throw from " + error.callee })
      }
      if (flow?.kind === "invariant") return { value: undefined, failure: flow }
      if (flow?.kind === "assertion") return { value: undefined, failure: { kind: "assertion" } }
      if (flow?.kind !== "return" && !(fn.returnType.kind === "prim" && fn.returnType.name === "unit")) return noReplay()
      output = flow?.kind === "return" ? flow.value : undefined
      returned = true
      if (depth !== 0) return { value: output }
      if (fn.exceptional?.exact && truth(evalExpr(fn.exceptional.allowed, initial)))
        throw new FailedCall({ kind: "definedness", completion: "normal", detail: "returned normally when a throw was required" })
      // Parameter rebinding is local. Externally visible writes are reflected
      // in the same objects the caller passed in.
      const post = new Map([...bindings, ...initial])
      for (const [i, e] of fn.ensures.entries()) {
        if (truth(evalExpr(e, post))) continue
        const offset = fn.ensures.length - (fn.ensuresText?.length ?? 0)
        return { value: output, failure: { kind: "postcondition", index: i - offset, value: output } }
      }
      return { value: output }
    }
    try {
      return call(root, inputs, 0).failure
    } catch (error) {
      if (error instanceof FailedCall) return error.refutation
      if (error instanceof AbruptCompletion && domainEstablished && !feasibilityOnly) return { kind: "definedness", detail: "contract expression threw in " + error.callee }
      throw error
    }
  }
  return { attempt, exhausted: () => remaining <= 0 }
}

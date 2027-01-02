import { PRIM_INT, PRIM_STRING } from "./lower-types"
import { bin, cannotEncode, orderOperators, term, type Term } from "./number-order"
import { functionExpressions, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import type { IrExpr, IrModule, IrParam } from "./types"

// An immutable proof input must follow all resolved calls, including
// constants, recursive calls and calls inside pre- and postconditions.
// Reserve its name across the whole closure before adding any parameter.
const inputsFor = (mod: IrModule, definition: IrParam, matches: (e: IrExpr) => boolean) => {
  const bindings = new Map<string, IrParam>()
  const constants = new Map(mod.consts.map((c) => [c.name, c.value]))
  const functions = [...mod.functions, ...(mod.helperFunctions ?? [])]
  const names = new Set([...constants.keys(), ...functions.map((fn) => fn.dafnyName), ...mod.types.map((t) => t.name)])
  const users = new Set<string>()
  const callers = new Map<string, Set<string>>()
  for (const fn of functions) {
    const owner = fn.dafnyName
    for (const p of [...fn.params, ...(fn.postStateOutputs ?? [])]) names.add(p.name)
    if (fn.resultIdentity) names.add(fn.resultIdentity)
    visitStatements(fn.body, (s) => {
      if (s.kind === "varDecl" || s.kind === "ghost") names.add(s.name)
      if (s.kind === "havoc" || s.kind === "assign") names.add(s.target)
    })
    const seen = new Set<string>()
    const visit = (e: IrExpr): void => {
      if (e.kind === "quant") for (const v of e.vars) names.add(v.name)
      if (e.kind === "let" || e.kind === "seqInit" || e.kind === "mapInit") names.add(e.name)
      if (e.kind === "var" && !seen.has(e.name)) {
        seen.add(e.name)
        const c = constants.get(e.name)
        if (c) visitDistinctExpressions(c, visit)
      }
      if (matches(e)) users.add(owner)
      if (e.kind !== "call") return
      const incoming = callers.get(e.name) ?? new Set()
      incoming.add(owner)
      callers.set(e.name, incoming)
    }
    for (const expression of functionExpressions(fn)) visitDistinctExpressions(expression, visit)
  }
  // The set iterator includes newly discovered callers. Cycles terminate
  // because each resolved function enters the set at most once.
  for (const callee of users) for (const caller of callers.get(callee) ?? []) users.add(caller)
  let name = definition.name
  while (names.has(name)) name += "_"
  const param = { ...definition, name }
  for (const key of users) bindings.set(key, param)
  return bindings
}

// All binary64 inputs form a finite set. One map from order codes to
// strings can therefore contain the actual Number spellings on every
// non-integral and large finite input. Prove the module for *every* such
// map instead of assuming anything about its entries. Preserve the same
// map through calls, including recursion and calls from postconditions.
const textInput: IrParam = { name: "spNumberSpellings", type: { kind: "map", key: PRIM_INT, value: PRIM_STRING } }
const sumInput: IrParam = { name: "spNumberSum", type: { kind: "map", key: { kind: "tuple", elems: [PRIM_INT, PRIM_INT] }, value: PRIM_INT } }

export const orderTables = (mod: IrModule, arbitrarySums: boolean) => {
  const text = mod.preludeHelpers.includes("IntToString") ? inputsFor(mod, textInput, (e) => e.kind === "call" && !!e.numberToString) : new Map<string, IrParam>()
  const sums = arbitrarySums ? inputsFor(mod, sumInput, (e) => e.kind === "binop" && e.op === "+") : new Map<string, IrParam>()
  const tables = [text, sums]
  const used = new Set<string>()
  const parameters = (name: string) => tables.flatMap((m) => (m.has(name) ? [m.get(name)!] : []))
  const argumentsFor = (owner: string, callee: string): IrExpr[] => {
    if (used.has(callee)) used.add(owner)
    return tables.flatMap((m) => {
      if (!m.has(callee)) return []
      const binding = m.get(owner)
      return binding ? [{ kind: "var", name: binding.name }] : cannotEncode()
    })
  }
  // The graph of rounded addition on all pairs of binary64 values is
  // finite. It is one of the arbitrary maps checked here. No algebraic
  // property of addition is assumed. Repeated calls with the same signed
  // ranks must yield the same rank, including infinities, NaN and -0.
  const sum = (owner: string, x: Term, y: Term): Term => {
    const input = sums.get(owner)
    if (!input) return cannotEncode()
    used.add(owner)
    const target: IrExpr = { kind: "var", name: input.name }
    const key: IrExpr = { kind: "tuple", elems: [orderOperators.rank(x), orderOperators.rank(y)] }
    return term({ kind: "ternary", cond: bin("in", key, target), thenExpr: { kind: "index", target, index: key }, elseExpr: { kind: "int", value: 0 } }, "rank", PRIM_INT)
  }
  return { text, parameters, argumentsFor, sum, used }
}

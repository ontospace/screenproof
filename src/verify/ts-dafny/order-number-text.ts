import { PRIM_INT, PRIM_STRING } from "./lower-types"
import { cannotEncode, orderOperators, term, type Term } from "./number-order"
import { numericRank } from "./order-signed"
import { functionExpressions, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import type { IrExpr, IrModule, IrParam } from "./types"

// All binary64 inputs form a finite set. One map from order codes to
// strings can therefore contain the actual Number spellings on every
// non-integral and large finite input. Prove the module for *every* such
// map instead of assuming anything about its entries. Preserve the same
// map through calls, including recursion and calls from postconditions.
export const numberTextInputs = (mod: IrModule) => {
  const bindings = new Map<string, IrParam>()
  if (!mod.preludeHelpers.includes("IntToString")) return bindings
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
      if (e.kind !== "call") return
      if (e.numberToString) users.add(owner)
      const incoming = callers.get(e.name) ?? new Set()
      incoming.add(owner)
      callers.set(e.name, incoming)
    }
    for (const expression of functionExpressions(fn)) visitDistinctExpressions(expression, visit)
  }
  // The set iterator includes newly discovered callers. Cycles terminate
  // because each resolved function enters the set at most once.
  for (const callee of users) for (const caller of callers.get(callee) ?? []) users.add(caller)
  let name = "spNumberSpellings"
  while (names.has(name)) name += "_"
  const param: IrParam = { name, type: { kind: "map", key: PRIM_INT, value: PRIM_STRING } }
  for (const key of users) bindings.set(key, param)
  return bindings
}

export const numberText = (operand: Term, input: IrParam | undefined, fp: boolean, signedZero: boolean): Term => {
  if (!input || fp) return cannotEncode()
  const key: IrExpr =
    operand.type?.kind === "named" && operand.type.name === "SpUtf16Number"
      ? { kind: "call", name: "SpUtf16NumberRank", args: [operand.expr] }
      : orderOperators.rank(signedZero ? numericRank(operand) : operand)
  return term({ kind: "call", name: "SpNumberText", args: [key, { kind: "var", name: input.name }], returnType: PRIM_STRING }, "other", PRIM_STRING)
}

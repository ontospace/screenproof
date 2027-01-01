/** A small, typed first-order language shared by the Z3 and Bayleaf adapters.
 * Terms are mathematical integers and Booleans. Source lowering must account
 * for the narrower domain and evaluation order of JavaScript operations.
 */
export type Sort = "Int" | "Bool"
type Binary = "+" | "-" | "*" | "<" | ">" | "<=" | ">=" | "=" | "and" | "or" | "=>"
type Expression =
  | { readonly kind: "integer"; readonly value: bigint }
  | { readonly kind: "binding"; readonly name: string; readonly value: Integer }
  | { readonly kind: "symbol"; readonly name: string }
  | { readonly kind: "binary"; readonly op: Binary; readonly left: Term; readonly right: Term }
  | { readonly kind: "not"; readonly inner: Predicate }
  | { readonly kind: "ite"; readonly test: Predicate; readonly yes: Term; readonly no: Term }
  | { readonly kind: "unsupported"; readonly reason: string }

export interface Term<S extends Sort = Sort> {
  readonly sort: S
  readonly expr: Expression
}
export type Integer = Term<"Int">
export type Predicate = Term<"Bool">
export type IntLike = Integer | number | bigint
export interface Obligation {
  readonly assume?: readonly Predicate[]
  readonly ensure: Predicate
}

const node = <S extends Sort>(sort: S, expr: Expression): Term<S> => Object.freeze({ sort, expr: Object.freeze(expr) })
export const unsupported = <S extends Sort>(sort: S, reason: string): Term<S> => node(sort, { kind: "unsupported", reason })
export const int = (value: IntLike): Integer => {
  if (typeof value === "object") return value
  if (typeof value === "number" && !Number.isSafeInteger(value)) return unsupported("Int", "Use a bigint or an exact safe integer.")
  return node("Int", { kind: "integer", value: BigInt(value) })
}
/** Give a source expression a name in the generated verification condition. */
export const bind = (name: string, value: IntLike): Integer => node("Int", { kind: "binding", name, value: int(value) })
export const variable = (name: string): Integer => node("Int", { kind: "symbol", name })
export const flag = (name: string): Predicate => node("Bool", { kind: "symbol", name })
const arithmetic =
  (op: "+" | "-" | "*") =>
  (a: IntLike, b: IntLike): Integer =>
    node("Int", { kind: "binary", op, left: int(a), right: int(b) })
export const add = arithmetic("+")
export const sub = arithmetic("-")
export const mul = arithmetic("*")
const compare =
  (op: "<" | "<=" | ">" | ">=" | "=") =>
  (a: IntLike, b: IntLike): Predicate =>
    node("Bool", { kind: "binary", op, left: int(a), right: int(b) })
export const lt = compare("<")
export const le = compare("<=")
export const gt = compare(">")
export const ge = compare(">=")
export const eq = compare("=")
export const not = (inner: Predicate): Predicate => node("Bool", { kind: "not", inner })
const connective =
  (op: "and" | "or" | "=>") =>
  (left: Predicate, right: Predicate): Predicate =>
    node("Bool", { kind: "binary", op, left, right })
export const and = connective("and")
export const or = connective("or")
export const implies = connective("=>")
export const choose = (test: Predicate, yes: IntLike, no: IntLike): Integer => node("Int", { kind: "ite", test, yes: int(yes), no: int(no) })

export type CompiledObligation =
  | { readonly ok: false; readonly reason: string }
  | {
      readonly ok: true
      readonly smt2: string
      readonly logic: "QF_LIA" | "QF_NIA"
      readonly dafny: string
      readonly symbols: ReadonlyMap<string, string>
    }

const DAFNY_OP: Readonly<Partial<Record<Binary, string>>> = { and: "&&", or: "||", "=": "==", "=>": "==>" }
interface Pair {
  readonly smt: string
  readonly dfy: string
}
const both = (text: string): Pair => ({ smt: text, dfy: text })

/** Declare symbols by identity, never by interpolating plugin or user text. */
export const compileObligation = (goal: Obligation): CompiledObligation => {
  const symbols = new Map<string, string>()
  const bound = new Map<string, { id: string; sort: Sort }>()
  const bindings: Pair[] = []
  const identities = new WeakMap<Expression & object, string>()
  let error: string | undefined
  let nonlinear = false
  let size = 0
  const emit = (term: Term, depth = 0): Pair => {
    if (error !== undefined) return both("")
    if (++size > 8192 || depth > 256) {
      error = "Term exceeds the expression budget."
      return both("")
    }
    const expr = term.expr
    switch (expr.kind) {
      case "unsupported":
        error = expr.reason
        return both("")
      case "integer":
        return expr.value < 0n ? { smt: "(- " + String(-expr.value) + ")", dfy: "(" + expr.value + ")" } : both(String(expr.value))
      case "binding": {
        const hit = identities.get(expr)
        if (hit) return both(hit)
        const value = emit(expr.value, depth + 1)
        const id = "spb" + bindings.length
        identities.set(expr, id)
        symbols.set(id, expr.name)
        bindings.push({ smt: "(= " + id + " " + value.smt + ")", dfy: id + " == " + value.dfy })
        return both(id)
      }
      case "symbol": {
        const old = bound.get(expr.name)
        if (old && old.sort !== term.sort) error = "Conflicting sorts for " + expr.name
        const id = old?.id ?? "spv" + bound.size
        bound.set(expr.name, { id, sort: term.sort })
        symbols.set(id, expr.name)
        return both(id)
      }
      case "not": {
        const x = emit(expr.inner, depth + 1)
        return { smt: "(not " + x.smt + ")", dfy: "(!" + x.dfy + ")" }
      }
      case "ite": {
        const p = emit(expr.test, depth + 1)
        const x = emit(expr.yes, depth + 1)
        const y = emit(expr.no, depth + 1)
        return { smt: "(ite " + p.smt + " " + x.smt + " " + y.smt + ")", dfy: "(if " + p.dfy + " then " + x.dfy + " else " + y.dfy + ")" }
      }
      case "binary": {
        const l = emit(expr.left, depth + 1)
        const r = emit(expr.right, depth + 1)
        const op = expr.op
        if (op === "*" && expr.left.expr.kind !== "integer" && expr.right.expr.kind !== "integer") nonlinear = true
        return { smt: "(" + op + " " + l.smt + " " + r.smt + ")", dfy: "(" + l.dfy + " " + (DAFNY_OP[op] ?? op) + " " + r.dfy + ")" }
      }
    }
  }
  const assumptions = (goal.assume ?? []).map((term) => emit(term))
  const obligation = emit(goal.ensure)
  if (error !== undefined) return { ok: false, reason: error }
  const names = [...bound.values(), ...bindings.map((_, i) => ({ id: "spb" + i, sort: "Int" }))]
  const preconditions = [...bindings, ...assumptions]
  const logic = nonlinear ? "QF_NIA" : "QF_LIA"
  const smt2 = [
    "(set-logic " + logic + ")",
    ...names.map(({ id, sort }) => "(declare-const " + id + " " + sort + ")"),
    ...preconditions.map((term) => "(assert " + term.smt + ")"),
    "(assert (not " + obligation.smt + "))",
    "(check-sat)",
    "(get-model)",
  ].join("\n")
  const dafny = [
    "lemma ScreenproofCheck(" + names.map(({ id, sort }) => id + ": " + sort.toLowerCase()).join(", ") + ")",
    ...preconditions.map((term) => "  requires " + term.dfy),
    "  ensures " + obligation.dfy,
    "{}",
  ].join("\n")
  return { ok: true, smt2, logic, dafny, symbols }
}

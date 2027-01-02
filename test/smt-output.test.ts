import { describe, expect, test } from "bun:test"
import { decodeWitness } from "../src/frameworks/web/js/numeric"
import { runZ3Smt2 } from "../src/verify/smt"
import {
  isSmtError,
  readSmtInteger,
  readSmtModel,
  readSmtNodes,
  readSmtString,
  readSmtTerm,
  smtBits,
  smtBoolean,
  smtFloat64,
  smtInteger,
  smtRational,
  smtReal,
  smtString,
} from "../src/verify/smt-output"
import { parseSmtIntModel } from "../src/verify/deep/concurrency/interleaving-z3"
import { extractModelNum } from "../src/verify/deep/systems/schema-refinement-smt"
import { roleNameFromModel } from "../src/verify/deep/security/permission-xsleak-smt"
import { readFloatBindings } from "../src/verify/float-bindings"

// Captured from Z3 5.4.1.
const MODEL = String.raw`(
  (define-fun f () (_ FloatingPoint 11 53) (fp #b0 #b01111111011 #x999999999999a))
  (define-fun s () String "a""b\u{e9})(")
  (define-fun n () Int (- 5))
  (define-fun |odd name) (x| () Int 3)
  (define-fun u () (Seq (_ BitVec 16)) (seq.++ (seq.unit #x0061) (seq.unit #xd800)))
  (define-fun b () Bool true)
  (define-fun d () Real (/ 5.0 2.0))
  (define-fun q () Real (/ 1.0 3.0))
  (define-fun g () (_ FloatingPoint 11 53) (_ -oo 11 53))
  (define-fun nq () Real (- (/ 2.0 3.0)))
  (define-fun h ((x!0 Int)) Int
    (ite (= x!0 2) 9 4))
)`

describe("SMT solver output reader", () => {
  test("reads every value kind of a captured model", () => {
    const model = readSmtModel(MODEL)!
    const value = (name: string) => model.get(name)?.value
    expect([...model.keys()]).toEqual(["f", "s", "n", "odd name) (x", "u", "b", "d", "q", "g", "nq"])
    expect(smtFloat64(value("f"))).toBe(0.1)
    expect(smtFloat64(value("g"))).toBe(-Infinity)
    expect(smtString(value("s"))).toBe('a"bé)(')
    expect(smtInteger(value("n"))).toBe(-5n)
    expect(smtInteger(value("odd name) (x"))).toBe(3n)
    expect(smtBoolean(value("b"))).toBe(true)
    expect(smtRational(value("d"))).toEqual([5n, 2n])
    expect(smtRational(value("nq"))).toEqual([-2n, 3n])
    expect(model.get("u")?.sort).toBe("(Seq (_ BitVec 16))")
  })

  test("a live solver model uses the same format", async () => {
    const res = await runZ3Smt2(`(set-logic ALL)(declare-const r Real)(declare-const |a b| Int)(assert (and (= (* 4 r) (- 3)) (= |a b| (- 2))))(check-sat)(get-model)`, {
      logic: "ALL",
    })
    expect(res.status).toBe("sat")
    const model = readSmtModel(res.model)
    expect(smtRational(model?.get("r")?.value)).toEqual([-3n, 4n])
    expect(smtInteger(model?.get("a b")?.value)).toBe(-2n)
  })

  test("every truncated prefix is unknown, not a partial model", () => {
    for (let end = 0; end < MODEL.length; end += 1) expect(readSmtModel(MODEL.slice(0, end))).toBeUndefined()
    const cut = MODEL.slice(0, -2)
    expect(parseSmtIntModel(cut).size).toBe(0)
    expect(readFloatBindings(cut, "").size).toBe(0)
    expect(extractModelNum(cut, "d")).toBeUndefined()
    expect(extractModelNum(MODEL, "d")).toBe(2.5)
  })

  test("malformed and contradictory responses are unknown", () => {
    for (const text of [
      undefined,
      "",
      ")",
      "sat",
      '(error "model is not available")',
      "((define-fun x () Int))",
      "((define-fun x () Int 1 2))",
      "((define-fun x () Int 1) (define-fun x () Int 2))",
      "((define-fun x () Int 1)))",
      '((define-fun x () String "open))',
      "((define-fun x () Int (let ((a 1)) a b)))",
    ])
      expect(readSmtModel(text)).toBeUndefined()
    expect(isSmtError('(error "line 3: model is not available")')).toBe(true)
    expect(isSmtError("((define-fun x () Int 1))")).toBe(false)
  })

  test("accepts the older model form, bare definitions, comments and get-value pairs", () => {
    for (const text of ["(model (define-fun x () Int 7))", "(define-fun x () Int 7)", "(;; universe\n (declare-fun e () U) (define-fun x () Int 7))", "((x 7))"])
      expect(readSmtInteger(text, "x")).toBe(7n)
  })

  test("expands let bindings in parallel and with shadowing", () => {
    const value = (text: string) => smtRational(readSmtTerm(text))
    expect(value("(let ((a 3.0) (b (- 4.0))) (/ b a))")).toEqual([-4n, 3n])
    expect(value("(let ((a 1)) (let ((a 2) (b a)) (/ a b)))")).toEqual([2n, 1n])
    expect(smtFloat64(readSmtTerm("(let ((e #b01111111111)) (fp #b1 e #x0000000000000))"))).toBe(-1)
    expect(readSmtModel("((define-fun x () Int (let ((a!1 (- 9))) a!1)))")?.get("x")?.value).toEqual(readSmtTerm("(- 9)")!)
  })

  test("numbers without an exact printed value are undecoded", () => {
    const term = (text: string) => readSmtTerm(text)
    expect(smtReal(term("0.5"))).toBe(0.5)
    expect(smtReal(term("(- 0.5)"))).toBe(-0.5)
    expect(smtReal(term("(/ (- 1) 4)"))).toBe(-0.25)
    for (const text of ["1.4142?", "(/ 1 0)", "(+ 1 2)", "(- 1 2)", "x", "(root-obj (+ (^ x 2) (- 2)) 1)"]) expect(smtRational(term(text))).toBeUndefined()
    expect(smtInteger(term("2.0"))).toBe(2n)
    expect(smtInteger(term("2.5"))).toBeUndefined()
  })

  test("checks bit-vector widths and string escapes", () => {
    const term = (text: string) => readSmtTerm(text)
    expect(smtBits(term("(_ bv5 11)"), 11)).toBe(5n)
    expect(smtBits(term("(_ bv2048 11)"), 11)).toBeUndefined()
    expect(smtBits(term("#x1"), 11)).toBeUndefined()
    expect(smtFloat64(term("((_ to_fp 11 53) #x8000000000000000)"))).toBe(-0)
    expect(smtFloat64(term("(_ NaN 8 24)"))).toBeUndefined()
    expect(smtString(term(String.raw`"\u{5c}\u0041\u{1f600}\n"`))).toBe("\\A😀\\n")
    expect(smtString(term(String.raw`"\u{2ffff0}"`))).toBe(String.raw`\u{2ffff0}`)
    expect(smtString(term("abc"))).toBeUndefined()
    expect(readSmtString('((define-fun k () String "(define-fun k () String ""x"")"))', "k")).toBe('(define-fun k () String "x")')
    expect(readSmtNodes("(a ; )\n b)")).toHaveLength(1)
  })

  test("consumers report unknown for an unreadable model and keep a complete one", () => {
    expect(roleNameFromModel("((define-fun r () Int 3))", "viewer")).toBe("admin")
    expect(roleNameFromModel("((define-fun other () Int 3))", "viewer")).toBe("viewer")
    expect(roleNameFromModel("((define-fun r () Int 3)", "viewer")).toBe("unknown")
    expect(decodeWitness("((x true)", { inputs: new Map([["x", { sort: "bool" }]]) } as never)).toBeUndefined()
    expect(decodeWitness("((x true))", { inputs: new Map([["x", { sort: "bool" }]]) } as never)).toEqual(new Map([["x", true]]))
  })
})

import { expect, test } from "bun:test"
import { Terms, equalTerms, literal, op, type Term } from "../src/verify/hydration/terms"

test("term comparison preserves independent worlds, IEEE zeros and operand order", () => {
  const source = new Terms()
  const input = source.variable("Float64", "argument")
  const other = new Terms().variable("Float64", "other")
  expect(input.id).toBe(other.id)
  expect(equalTerms(input, other)).toBe(false)
  expect(equalTerms(input, source.variable("Float64", "argument"))).toBe(true)
  expect(equalTerms(literal(0), literal(-0))).toBe(false)
  expect(equalTerms(literal(NaN), literal(NaN))).toBe(true)
  const diff = (a: Term, b: Term) => op("Float64", "fp.sub", (x, y) => Number(x) - Number(y), a, b)
  expect(equalTerms(diff(input, other), diff(other, input))).toBe(false)
})

test("term comparison follows shared computation without unfolding the render graph", () => {
  const guard = new Terms().variable("Bool", "visible")
  const grow = (v: Term): Term => op("Bool", "and", (x, y) => Boolean(x && y), v, v)
  const chain = (leaf: Term) => {
    let result = leaf
    for (let i = 0; i < 70; i++) result = grow(result)
    return result
  }
  expect(equalTerms(chain(guard), chain(guard))).toBe(true)
  expect(equalTerms(chain(guard), chain(op("Bool", "not", (x) => !x, guard)))).toBe(false)
})

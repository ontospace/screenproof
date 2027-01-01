// Finite scalar quotient for JavaScript truthiness, nullishness, and strict comparison to literals.
import type { Input, Scalar, Test } from "./types"

export const AUTHENTICATED_OBJECT = Symbol("authenticated object")
export type Sample = Scalar | typeof AUTHENTICATED_OBJECT

const BASE_SCALARS: readonly Scalar[] = [undefined, null, false, true, "", "example", 0, 1, NaN, 0n, 1n]

export const accepts = (test: Test, v: Sample): boolean => {
  const result =
    test.kind === "prefix"
      ? typeof v === "string" && v.startsWith(test.prefix)
      : test.kind === "truthy"
        ? Boolean(v)
        : test.kind === "nullish"
          ? v === undefined || v === null
          : test.kind === "equal" && v === test.literal
  return result === test.positive
}

/**
 * Abstraction by observations. Values other than the source literals can be represented by a
 * falsy or a truthy value outside that set. Objects and symbols contribute no additional classes
 * for these predicates. Strict comparison to NaN is false, and signed zeros compare equal.
 */
export const domain = (input: Input, tests: readonly Test[]): readonly Sample[] => {
  if (input.boolean === true) return [false, true]
  if (input.identity !== undefined) {
    return [
      input.identityBoolean === true ? true : AUTHENTICATED_OBJECT,
      ...input.identity.map((absence) => (absence === "null" ? null : absence === "undefined" ? undefined : false)),
    ]
  }
  const literals = tests.flatMap((t) => (t.kind === "equal" ? [t.literal] : []))
  const prefixes = tests.flatMap((t) => (t.kind === "prefix" ? [t.prefix] : []))
  // A fresh escape unit separates each exact prefix class from its extensions.
  const alphabet = new Set([...prefixes, ...literals.filter((v): v is string => typeof v === "string")].flatMap((v) => v.split("")))
  let unit = 0
  while (unit < 65536 && alphabet.has(String.fromCharCode(unit))) unit++
  const fresh = String.fromCharCode(unit)
  const representatives = ["", ...prefixes].flatMap((prefix) => [prefix, prefix + fresh])
  const values = [...new Set([...BASE_SCALARS, ...literals, ...representatives])]
  if (input.string !== true) return values
  return values.filter((v) => typeof v === "string" || (input.nullish === true && (v === null || v === undefined)))
}

export const pushTest = <S extends { readonly tests: readonly Test[] }>(state: S, test: Test): S | undefined => {
  const related = [...state.tests.filter((t) => t.input.id === test.input.id), test]
  return domain(test.input, related).some((sample) => related.every((t) => accepts(t, sample))) ? { ...state, tests: [...state.tests, test] } : undefined
}

export const describeTest = (test: Test): string => {
  const arg = test.input.label
  if (test.kind === "truthy") return `${test.at} (${arg} is ${test.positive ? "truthy" : "falsy"})`
  if (test.kind === "nullish") return `${test.at} (${arg} is ${test.positive ? "nullish" : "present"})`
  if (test.kind === "prefix") return `${test.at} (${arg} ${test.positive ? "starts with" : "does not start with"} ${JSON.stringify(test.prefix)})`
  const literal = typeof test.literal === "string" ? JSON.stringify(test.literal) : String(test.literal)
  return `${test.at} (${arg} ${test.positive ? "===" : "!=="} ${literal})`
}

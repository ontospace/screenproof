import { evalExactTerm, type ExactParameter, type ExactTerm } from "./terms"
import type { Primitive } from "../expo/source-values"

const constants = (term: ExactTerm): Primitive[] => {
  switch (term.kind) {
    case "scalar":
      return [term.value]
    case "input":
      return []
    case "not":
    case "truth":
    case "nullish":
      return constants(term.operand)
    case "logic":
      return term.operands.flatMap(constants)
    case "compare":
      return [...constants(term.left), ...constants(term.right)]
  }
}

const sampleDomain = (p: ExactParameter, values: readonly Primitive[]): Primitive[] => {
  if (p.literals !== undefined) return [...p.literals]
  const ordered = [false, true, "", "value", "other", 0, 1, -1, 0.5, -0, NaN, Infinity, -Infinity, 0n, 1n, -1n, null, undefined, ...values]
  return [...new Set(ordered)].filter((v) => p.types.includes(v === null ? "null" : (typeof v as ExactParameter["types"][number])))
}

export const exactWitness = (
  parameters: readonly ExactParameter[],
  terms: readonly ExactTerm[],
  pass: (values: ReadonlyMap<string, Primitive>) => boolean
): ReadonlyMap<string, Primitive> | undefined => {
  const values = terms.flatMap(constants)
  const domains = parameters.map((p) => sampleDomain(p, values))
  const assignment = new Map<string, Primitive>()
  let attempts = 0
  const enumerate = (index: number): ReadonlyMap<string, Primitive> | undefined => {
    if (++attempts > 65_536) return undefined
    if (index >= parameters.length) return pass(assignment) ? new Map(assignment) : undefined
    for (const value of domains[index]!) {
      assignment.set(parameters[index]!.key, value)
      const match = enumerate(index + 1)
      if (match !== undefined) return match
      if (attempts > 65_536) break
    }
    assignment.delete(parameters[index]!.key)
    return undefined
  }
  return enumerate(0)
}

export const encodeWitness = (ids: readonly string[], from: string, event: string, parameters: readonly ExactParameter[], input: ReadonlyMap<string, Primitive>): string =>
  JSON.stringify({
    transitions: ids,
    state: from,
    event,
    inputs: Object.fromEntries(
      parameters.map(({ key, label }) => {
        const value = input.get(key)
        const encoded = value === undefined || typeof value === "bigint" || (typeof value === "number" && !Number.isFinite(value)) ? String(value) : value
        return [label, encoded]
      })
    ),
  })

export const holds = (term: ExactTerm, values: ReadonlyMap<string, Primitive>): boolean => Boolean(evalExactTerm(term, values))

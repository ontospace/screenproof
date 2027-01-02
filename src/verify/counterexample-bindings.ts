// Reads the constants of a Bayleaf counterexample. Each line is `name = value`, and the value is an SMT-LIB term.
import { readSmtTerm, smtScalarText } from "./smt-output"

/** Boolean and integer constants by name. Text inside a string value is never a constant. */
export const readCounterexampleBindings = (raw: string | undefined): ReadonlyMap<string, string> => {
  const out = new Map<string, string>()
  for (const line of raw?.split("\n") ?? []) {
    const [name, ...rest] = line.split(" = ")
    const value = rest.length > 0 ? smtScalarText(readSmtTerm(rest.join(" = "))) : undefined
    if (value !== undefined) out.set(name!.trim(), value)
  }
  return out
}

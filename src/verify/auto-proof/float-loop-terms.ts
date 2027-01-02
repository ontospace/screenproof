import { type Term } from "./float-terms"
import { symbolsOf } from "./float-loop"

export const symbolsIn = (all: readonly Term[]): Set<string> => {
  const seen = new Set<Term>()
  const symbols = new Set<string>()
  const visit = (t: Term): void => {
    if (seen.has(t)) return
    seen.add(t)
    if (t.kind === "symbol") symbols.add(t.id)
    else if (t.kind === "op") for (const c of t.args) visit(c)
  }
  for (const t of all) visit(t)
  return symbols
}

export const connectedTerms = (terms: Iterable<Term>, used: Set<string>): readonly Term[] => {
  const domains = Array.from(terms, (term) => ({ term, ids: symbolsOf(term) }))
  const chosen = new Set<Term>()
  let changed = true
  while (changed) {
    changed = false
    for (const { term, ids } of domains) {
      if (chosen.has(term)) continue
      for (const id of ids) {
        if (!used.has(id)) continue
        chosen.add(term)
        for (const dependent of ids) used.add(dependent)
        changed = true
        break
      }
    }
  }
  return [...chosen]
}

import { DomainHistory } from "./float-domain-history"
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
  const domains = terms instanceof DomainHistory ? [...terms.entries()] : [...terms]
  const chosen = new Set<Term>()
  let changed = true
  while (changed) {
    changed = false
    for (const term of domains) {
      if (term.kind === "length-domain") {
        // Select at the original position on this fixed-point pass.
        // Another domain can make this symbol live on the next pass.
        if (used.has(term.length.id)) chosen.add(term.expand())
        continue
      }
      if (chosen.has(term)) continue
      const ids = symbolsOf(term)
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

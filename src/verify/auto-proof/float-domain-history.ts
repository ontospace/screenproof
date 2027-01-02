import type { Term } from "./float-terms"
import { lengthDomain } from "./float-types"

// This specific domain mentions exactly one symbol. Keeping the symbol
// and its actual bound lets connectivity analysis defer constructing
// the comparison tree, even when many effects replace an array length.
// Sharing is by occurrence, just as for eager Boolean expressions.
class LengthConstraint {
  readonly kind = "length-domain"
  term?: Term
  constructor(
    readonly length: Extract<Term, { kind: "symbol" }>,
    readonly limit?: number
  ) {}
  expand(): Term {
    return (this.term ??= lengthDomain(this.length, this.limit))
  }
}
type Entry = Term | LengthConstraint
const same = (a: Entry, b: Entry | undefined) => a === b || (a.kind === "length-domain" ? !!b && a.term === b : b?.kind === "length-domain" && b.term === a)

interface Segment {
  readonly parent: Segment | undefined
  readonly terms: readonly Entry[]
  readonly length: number
}

const ancestor = (left: Segment | undefined, right: Segment | undefined): Segment | undefined => {
  while (left && right && left !== right) {
    const a = left.length
    const b = right.length
    if (a >= b) left = left.parent
    if (b >= a) right = right.parent
  }
  return left === right ? left : undefined
}

// Domain constraints are append-only. A proof snapshot keeps its prefix
// by reference even when later effects append thousands of constraints.
export class DomainHistory implements Iterable<Term> {
  #head: Segment | undefined
  #tail: Entry[] = []

  push(...terms: readonly Term[]): void {
    this.#tail.push(...terms)
  }

  pushLength(length: Term, limit?: number): void {
    this.#tail.push(length.kind === "symbol" ? new LengthConstraint(length, limit) : lengthDomain(length, limit))
  }
  fork(): DomainHistory {
    if (this.#tail.length) {
      this.#head = { parent: this.#head, terms: this.#tail, length: (this.#head?.length ?? 0) + this.#tail.length }
      this.#tail = []
    }
    const next = new DomainHistory()
    next.#head = this.#head
    return next
  }

  *#after(prefix: Segment | undefined): IterableIterator<Entry> {
    const segments: Segment[] = []
    for (let part = this.#head; part && part !== prefix; part = part.parent) segments.push(part)
    for (const part of segments.reverse()) yield* part.terms
    yield* this.#tail
  }

  entries(): IterableIterator<Entry> {
    return this.#after(undefined)
  }
  *[Symbol.iterator](): IterableIterator<Term> {
    for (const entry of this.entries()) yield entry.kind === "length-domain" ? entry.expand() : entry
  }

  // Demand at a later use combines the read and use domains. Match
  // the original identity test even if a delayed fact has been expanded
  // and reinserted through the ordinary Term interface. Keep duplicate
  // occurrences in the incoming suffix if absent in the original use.
  includeMissing(other: DomainHistory): void {
    if (this === other) return
    const identity = (e: Entry) => (e.kind === "length-domain" ? (e.term ?? e) : e)
    const prior = new Set<Entry>()
    for (const e of this.entries()) prior.add(identity(e))
    for (const e of other.entries()) if (!prior.has(identity(e))) this.#tail.push(e)
  }

  sameAs(other: DomainHistory): boolean {
    if (this === other) return true
    if ((this.#head?.length ?? 0) + this.#tail.length !== (other.#head?.length ?? 0) + other.#tail.length) return false
    const prefix = ancestor(this.#head, other.#head)
    const right = other.#after(prefix)
    for (const fact of this.#after(prefix)) if (!same(fact, right.next().value)) return false
    return true
  }

  static common(histories: readonly DomainHistory[]): DomainHistory {
    const first = histories[0]!
    let prefix = first.#head
    for (const history of histories.slice(1)) prefix = ancestor(prefix, history.#head)
    const result = new DomainHistory()
    result.#head = prefix
    const remaining = histories.slice(1).map((history) => history.#after(prefix))
    for (const fact of first.#after(prefix)) {
      if (!remaining.every((r) => same(fact, r.next().value))) break
      result.#tail.push(fact)
    }
    return result
  }
}

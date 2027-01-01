import type { Term } from "./float-terms"

interface Segment {
  readonly parent: Segment | undefined
  readonly terms: readonly Term[]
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
  #tail: Term[] = []

  push(...terms: readonly Term[]): void {
    this.#tail.push(...terms)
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

  *#after(prefix: Segment | undefined): IterableIterator<Term> {
    const segments: Segment[] = []
    for (let part = this.#head; part && part !== prefix; part = part.parent) segments.push(part)
    for (const part of segments.reverse()) yield* part.terms
    yield* this.#tail
  }

  [Symbol.iterator](): IterableIterator<Term> {
    return this.#after(undefined)
  }

  sameAs(other: DomainHistory): boolean {
    if (this === other) return true
    if ((this.#head?.length ?? 0) + this.#tail.length !== (other.#head?.length ?? 0) + other.#tail.length) return false
    const prefix = ancestor(this.#head, other.#head)
    const right = other.#after(prefix)
    for (const fact of this.#after(prefix)) if (fact !== right.next().value) return false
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
      if (!remaining.every((r) => r.next().value === fact)) break
      result.#tail.push(fact)
    }
    return result
  }
}

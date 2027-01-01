import type { Value } from "../../react/model"
import { concrete, valueKey } from "../../react/values"

/** Preserve aliases and SameValue on a finite observation. For symbolic
 * values only use this encoding when all relevant equalities are known.
 * An undecided pair must go to the floating-point / string solver. */
export class ProjectionValues {
  private readonly names = new Map<string, number>()
  id(key: string): number {
    const found = this.names.get(key)
    if (found !== undefined) return found
    const id = this.names.size
    this.names.set(key, id)
    return id
  }
  token(value: Value): number {
    return this.id(valueKey(concrete(value)))
  }
  slot(value: Value): string {
    const v = concrete(value)
    if (v.kind === "literal" && typeof v.value === "number") {
      if (Number.isNaN(v.value)) return "NaN"
      if (v.value === 0) return Object.is(v.value, -0) ? "NegZero" : "PosZero"
      // Num is used here only for equality, so its payload is an injective
      // label. No arithmetic is performed on that label.
      return "Num(" + this.token(v) + ")"
    }
    return "Ref(" + this.token(v) + ")"
  }
}

import { encodeFloat64Smt as fp, fpPredicate } from "./fp-numeric"
import type { FpNum } from "./fp-terms"

type Edge = { readonly op: string; readonly x: string; readonly y?: string; readonly out: string }
const safe = (v: string) => fpPredicate.IsSafeInt!.smt(v)
const le = (a: string, b: string) => `(fp.leq ${a} ${b})`
const lt = (a: string, b: string) => `(fp.lt ${a} ${b})`
const eq = (a: string, b: string) => `(= ${a} ${b})`
const zero = fp(0)
const one = fp(1)
const rule = (guards: string[], facts: string[]) => `(assert (=> (and ${guards.join(" ")}) (and ${facts.join(" ")})))`

/** Additional consequences of IEEE operations on closed integer intervals.
 * These are guarded implications over lowered values, including both signs
 * of zero. Only the proof over-approximation consumes them. */
export class FpGrid {
  private readonly edges = new Map<string, Edge>()
  private readonly splits = new Map<string, readonly [string, string]>()
  get hasSplit() {
    return this.splits.size !== 0
  }
  track(op: string, x: FpNum, y: FpNum | undefined, out: string) {
    this.edges.set(out, { op, x: x.text, y: y?.text, out })
    if (op !== "+" || !y) return
    for (const [base, offset] of [
      [x, y],
      [y, x],
    ] as const) {
      const round = this.edges.get(offset.text)
      if (round?.op !== "MathFloor") continue
      const half = this.edges.get(round.x)
      if (half?.op !== "/" || half.y !== fp(2)) continue
      const span = this.edges.get(half.x)
      if (span?.op !== "-" || span.y !== base.text) continue
      this.splits.set(out, [base.text, span.x])
    }
  }
  relations(live: ReadonlySet<string>): string[] {
    if (!this.hasSplit) return []
    const result: string[] = []
    const active = [...this.edges.values()].filter((edge) => live.has(edge.out))
    const diffs = active.filter((e): e is Edge & { y: string } => e.op === "-" && e.y !== undefined)
    for (const [mid, [lo, hi]] of this.splits) {
      if (!live.has(mid)) continue
      // Nonnegative safe endpoints make hi-lo exact. Division by two
      // and addition of the floored offset are then exact as well.
      const interior = [safe(lo), safe(hi), le(zero, lo), lt(lo, hi)]
      result.push(rule(interior, [safe(mid), le(lo, mid), lt(mid, hi)]))
      for (const { op, x, y, out } of active) {
        if (op !== "+" || !((x === mid && y === one) || (y === mid && x === one))) continue
        result.push(rule(interior, [safe(out), lt(mid, out), le(out, hi)]))
        // Skip a possible -0 midpoint when using SMT equality.
        for (const d of diffs) if (d.y === one) result.push(rule([...interior, lt(zero, mid), eq(d.x, out)], [eq(d.out, mid)]))
      }
      // A strict subinterval of an integral nonnegative safe interval
      // has a smaller exactly represented width.
      const width = diffs.find((e) => e.x === hi && e.y === lo)
      if (width)
        for (const d of diffs) {
          if (d === width) continue
          result.push(rule([...interior, safe(d.x), safe(d.y), le(lo, d.y), le(d.y, d.x), le(d.x, hi), `(or ${lt(lo, d.y)} ${lt(d.x, hi)})`], [lt(d.out, width.out)]))
        }
    }
    return result
  }
  /** Preserve congruence on repeated uses without quadratic pairwise
   * equalities. SMT equality distinguishes +0 and -0, unlike fp.eq. */
  operation(name: string): { readonly fn: string; readonly args: readonly string[] } | undefined {
    const edge = this.edges.get(name)
    if (!edge) return
    if (edge.op === "MathFloor") return { fn: "gridFloor", args: [edge.x] }
    if (edge.y && (edge.op === "-" || edge.op === "/")) return { fn: edge.op === "-" ? "gridSubtract" : "gridDivide", args: [edge.x, edge.y] }
    return
  }
}

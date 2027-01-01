import type { CycleDecision } from "./symbolic-reactive-cycle"
import type { ReactiveFunction, ReactiveProgram, ReactiveStatement, Term } from "./symbolic-reactive-program"

// Forward data flow through the finite, loop-free nextTick fragment. A copied
// value ceases to be live upon suspension, including through local aliases.
// Branches are over-approximated. A stale condition after the tick, an
// unknown call or any unsupported operation defers to the general engine.
type Age = "live" | "captured" | "constant"
interface State {
  readonly suspended: boolean
  readonly locals: ReadonlyMap<string, Age>
  readonly written: ReadonlySet<string>
}
class Unsupported {}
const stop = (): never => {
  throw new Unsupported()
}

export const currentTickWrites = (program: ReactiveProgram, fn: ReactiveFunction): CycleDecision | undefined => {
  const live = (s: State, id: string): Age => (s.suspended && !s.written.has(id) ? "live" : "captured")
  const age = (s: State, t: Term): Age => {
    switch (t.kind) {
      case "literal":
        return "constant"
      case "signal":
        return live(s, t.id)
      case "slot":
        return s.locals.get(t.id) ?? (program.external.has(t.id) && t.id.endsWith(".value") ? live(s, t.id) : stop())
      case "property":
        if (t.key.kind !== "literal") return stop()
        return age(s, t.object)
      case "unary":
        return age(s, t.value)
      default:
        return stop()
    }
  }
  let budget = 512
  const targets = new Set<string>()
  const block = (initial: State, body: readonly ReactiveStatement[]): State[] => {
    let active = [initial]
    for (const step of body)
      active = active.flatMap((s): State[] => {
        if (--budget < 0) return stop()
        if (step.kind === "if") {
          if (age(s, step.test) === "captured" && s.suspended) return stop()
          return [...block(s, step.yes), ...block(s, step.no)]
        }
        if (step.kind === "return" && step.value.kind === "literal") return []
        if (step.kind === "local") return [{ ...s, locals: new Map(s.locals).set(step.id, age(s, step.value)) }]
        if (step.kind !== "expr") return stop()
        const t = step.value
        if (t.kind === "await" && t.value.kind === "operation" && t.value.operation === "promise" && t.value.name === "nextTick") {
          const locals = new Map(s.locals)
          for (const [id, a] of locals) if (a === "live") locals.set(id, "captured")
          return [{ ...s, suspended: true, locals }]
        }
        let target: string
        let rhs: Term
        if (t.kind === "assign" && t.signal) {
          target = t.id
          rhs = t.value
        } else if (
          t.kind === "mutate" &&
          t.op === "=" &&
          t.receiver.kind === "slot" &&
          program.external.has(t.receiver.id) &&
          t.args[0]?.kind === "literal" &&
          t.args[0].value === "value" &&
          t.args[1]
        ) {
          target = t.receiver.id + ".value"
          rhs = t.args[1]
        } else return stop()
        const value = age(s, rhs)
        if (s.suspended) {
          if (value !== "live") return stop()
          targets.add(program.cells.get(target)?.subject ?? target.split(":").at(-1)!)
        }
        return [{ ...s, written: new Set(s.written).add(target) }]
      })
    return active
  }
  try {
    block({ suspended: false, locals: new Map(fn.params.map((id) => [id, "captured" as const])), written: new Set() }, fn.body)
  } catch (e) {
    if (e instanceof Unsupported) return undefined
    throw e
  }
  if (!targets.size) return undefined
  return {
    status: "proved",
    level: "static-ir-proved",
    detail: "After Vue nextTick, every direct assignment to " + [...targets].join(", ") + " reads current values. External .value accesses are modeled as live slots.",
  }
}

import type { CycleDecision } from "../../verify/symbolic-reactive-cycle"
import type { ReactiveFootprint } from "../../verify/symbolic-reactive-effects"
import type { ReactiveFunction, ReactiveObject, ReactiveProgram, ReactiveValue } from "../../verify/symbolic-reactive-program"
import { evaluate, executeReactiveFunction, isReactiveObject, isReactiveThrow, OpaqueReactiveExecution, reactiveRuntime } from "../../verify/symbolic-reactive-runtime"

const display = (v: ReactiveValue): string => (isReactiveObject(v) ? "reference " + v.identity : typeof v === "string" ? JSON.stringify(v) : Object.is(v, -0) ? "-0" : String(v))
const snapshot = (v: ReactiveValue): unknown => (isReactiveObject(v) ? [v.identity, [...v.fields].map(([k, child]) => [k, snapshot(child)])] : [typeof v, display(v)])

// A concrete input is useful only for refutation. Keep every unmodeled
// prop unbound instead of silently filling it with undefined.
const sampleProps = async (p: ReactiveProgram) => {
  const {
    ts,
    sf,
    api,
    key,
    program: { checker },
  } = p.bindings
  const inputs = new Map<string, ReactiveValue>()
  for (const stmt of sf.statements) {
    if (!ts.isVariableStatement(stmt)) continue
    for (const d of stmt.declarationList.declarations) {
      if (!ts.isObjectBindingPattern(d.name) || !d.initializer || !ts.isCallExpression(d.initializer) || (await api(d.initializer.expression)) !== "$props") continue
      for (const b of d.name.elements) {
        if (!ts.isIdentifier(b.name!) || b.dotDotDotToken || b.initializer) continue
        const id = await key(b.name!)
        if (!id) continue
        const type = await checker.getTypeAtLocation(b.name!)
        const alternatives = type.isUnion() ? type.types : [type]
        if (alternatives.some((t) => t.flags & ts.TypeFlags.String)) inputs.set(id, "input")
        else if (alternatives.some((t) => t.flags & ts.TypeFlags.Undefined)) inputs.set(id, undefined)
      }
    }
  }
  return inputs
}

// Replay the original statements. A changing field only schedules an
// effect subscribed to that field on the same proxy. Reading the containing
// reference or writing a raw object does not establish a field dependency.
export const replayFeedback = async (p: ReactiveProgram, fn: ReactiveFunction, access: ReactiveFootprint): Promise<CycleDecision | undefined> => {
  if (fn.async || access.hasAwait || access.operations.size) return
  const { ts, key } = p.bindings
  const inputs = await sampleProps(p)
  const ctx = reactiveRuntime(p, inputs)
  const labels = new Map<string, string>()
  // Search this finite domain only for concrete witnesses. Arithmetic and
  // string growth still require the full scheduler or a separate proof.
  const domain = new Set<ReactiveValue>([true, false, null, undefined, ...inputs.values()])
  const owner = (obj: ReactiveObject, field: string) => {
    const roots = [...ctx.values].filter(([, v]) => v === obj)
    if (roots.length !== 1 || obj.array || !obj.fields.has(field)) throw new OpaqueReactiveExecution("Unresolved property owner")
    const [id] = roots[0]!
    const cell = p.cells.get(id)
    if (!cell || cell.referenceRule) return
    const target = JSON.stringify([id, field])
    labels.set(target, cell.subject + "." + field)
    return target
  }
  ctx.properties = {
    read(obj, field) {
      const id = owner(obj, field)
      if (id) ctx.events.push({ kind: "read", id, tracked: ctx.tracking, value: obj.fields.get(field) })
    },
    write(obj, field, value) {
      const id = owner(obj, field)
      const previous = obj.fields.get(field)
      if (!(obj.fields instanceof Map) || isReactiveObject(value) || isReactiveObject(previous)) throw new OpaqueReactiveExecution("Unsupported property conversion")
      obj.fields.set(field, value)
      if (id) ctx.events.push({ kind: "write", id, previous, value, changed: previous !== value })
    },
    async absent(n) {
      const source = p.lower.origins.get(n)
      if (!source || !ts.isCallExpression(source) || !source.questionDotToken || !ts.isIdentifier(source.expression)) return false
      const id = await key(source.expression)
      return id !== undefined && inputs.has(id) && inputs.get(id) === undefined
    },
  }
  try {
    for (const [id, c] of p.cells) {
      if (!access.reads.has(id) && !access.writes.has(id)) continue
      ctx.values.set(id, await evaluate(c.initial, ctx))
      const value = ctx.values.get(id)
      if (isReactiveObject(value)) for (const field of value.fields.values()) domain.add(field)
      else domain.add(value)
      labels.set(id, c.subject)
    }
    const visited = new Set<string>()
    const trace: string[] = []
    for (;;) {
      // Every entry was pending at registration or enqueued by the
      // previous execution. No outside update occurs during this run.
      const state = JSON.stringify([...ctx.values].map(([id, v]) => [id, snapshot(v)]))
      if (visited.has(state)) {
        const props = [...inputs].map(([id, v]) => (id.split(":").at(-1) ?? id) + " = " + display(v))
        return { status: "refuted", level: "model-checked", detail: "The same local state recurs with a pending effect.", counterexample: [...props, ...trace].join(", ") }
      }
      visited.add(state)
      ctx.events.length = 0
      await executeReactiveFunction(ctx, fn, [])
      const reads = new Set<string>()
      let pending = false
      for (const e of ctx.events) {
        if (e.kind === "read" && e.tracked) reads.add(e.id)
        if (e.kind === "write" && e.changed) {
          if (!domain.has(e.value) || isReactiveObject(e.value)) return
          if (reads.has(e.id)) pending = true
          trace.push(labels.get(e.id) + " " + display(e.previous) + " → " + display(e.value))
        }
      }
      if (!pending) return
    }
  } catch (error) {
    if (error instanceof OpaqueReactiveExecution || isReactiveThrow(error)) return
    throw error
  }
}

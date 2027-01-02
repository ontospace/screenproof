// Relational abstract interpreter for a private string cursor. The
// concrete offset is either at the end or strictly before it. Local
// variables retain values read at their own program point, so testing a
// stale character cannot re-establish the current cursor's validity.
import type { CallExpression, WhileStatement } from "../../lang/ts"
import type { Atom, Expr, Statement, CursorProgram } from "./float-cursor-ir"
import type { Fn } from "./float-model"
import type { RecGroup } from "./float-program"

type State = {
  readonly end: boolean
  readonly consumed: boolean
  readonly locals: ReadonlyMap<string, Atom>
  readonly value: Atom
  readonly exit: "next" | "return" | "continue" | "break"
}
const key = (s: State) => JSON.stringify([s.end, s.consumed, s.value, s.exit, [...s.locals]])
const unique = (xs: State[]) => [...new Map(xs.map((x) => [key(x), x])).values()]
const value = (s: State, v: Atom): State => ({ ...s, value: v })
const bool = (p: boolean): Atom => (p ? "yes" : "no")
const truth = (v: Atom) => (v === "unknown" ? undefined : v === "yes" || v === "char")
const eq = (a: Atom, b: Atom): Atom => (a === "unknown" || b === "unknown" || (a === "char" && b === "char") ? "unknown" : bool(a === b))

export const cursorTransfer = (program: CursorProgram, group: RecGroup, signal?: AbortSignal) => {
  const calls = new Map<CallExpression, boolean>()
  const loops = new Set<WhileStatement>()
  const steps = new Map<number, Set<boolean>>()
  const active = new Set<Fn>()
  let valid = true

  const invoke = (fn: Fn, args: Atom[], s: State): State[] => {
    const f = program.bodies.get(fn)
    if (!f || f.args.length !== args.length || active.has(fn)) {
      valid = false
      return []
    }
    active.add(fn)
    const returns = run(f.body, [{ ...s, locals: new Map(f.args.map((name, i) => [name, args[i]!])) }])
    active.delete(fn)
    return returns.map((r) => ({ ...r, locals: s.locals, exit: "next", value: r.exit === "return" ? r.value : "missing" }))
  }

  const evaluate = (e: Expr, s: State): State[] => {
    if (!valid || signal?.aborted) {
      valid = false
      return []
    }
    switch (e.op) {
      case "const":
        return [value(s, e.value)]
      case "read":
        return [value(s, s.locals.get(e.cell) ?? "unknown")]
      case "write":
        return evaluate(e.expr, s).map((r) => ({ ...r, locals: new Map(r.locals).set(e.cell, r.value) }))
      case "seq":
        return e.items.reduce((xs, a) => unique(xs.flatMap((x) => evaluate(a, x))), [s])
      case "char":
        return [value(s, s.end ? "missing" : "char")]
      case "end":
        return [value(s, bool(s.end))]
      case "not":
        return evaluate(e.expr, s).map((r) => value(r, truth(r.value) === undefined ? "unknown" : bool(!truth(r.value))))
      case "eq":
        return evaluate(e.left, s).flatMap((a) => evaluate(e.right, a).map((b) => value(b, eq(a.value, b.value))))
      case "select":
        return evaluate(e.cond, s).flatMap((r) => [...(truth(r.value) === false ? [] : evaluate(e.yes, r)), ...(truth(r.value) === true ? [] : evaluate(e.no, r))])
      case "and":
      case "or":
      case "coalesce":
        return evaluate(e.left, s).flatMap((r) => {
          const a = r.value
          const rhs = a === "unknown" ? undefined : e.op === "coalesce" ? a === "null" || a === "missing" : e.op === "and" ? truth(a) : !truth(a)
          return [...(rhs === true ? [] : [r]), ...(rhs === false ? [] : evaluate(e.right, r))]
        })
      case "advance": {
        // A transfer may mark consumption only if all generated arithmetic
        // obligations for this operation and its incoming end states hold.
        let at = steps.get(e.amount)
        if (!at) steps.set(e.amount, (at = new Set()))
        at.add(s.end)
        return [true, false].map((end) => ({ ...s, end, value: "unknown", consumed: true }))
      }
      case "call": {
        let packets: { path: State; args: Atom[] }[] = [{ path: s, args: [] }]
        for (const arg of e.args) packets = packets.flatMap(({ path, args }) => evaluate(arg, path).map((r) => ({ path: r, args: [...args, r.value] })))
        return unique(
          packets.flatMap(({ path, args }) => {
            if (!group.functions.includes(e.fn)) return invoke(e.fn, args, path)
            if (!group.calls.some((c) => c.call === e.site && c.to === e.fn)) {
              valid = false
              return []
            }
            calls.set(e.site, (calls.get(e.site) ?? true) && path.consumed)
            // Inductive postcondition of a normally returning invocation:
            // the offset cannot decrease or pass the end. Its return value is
            // arbitrary. No strict progress is assumed for the recursive call.
            const result = value(path, "unknown")
            return path.end ? [result] : [result, { ...result, end: true }]
          })
        )
      }
    }
  }

  const run = (body: Statement[], initial: State[]): State[] => {
    let states = initial
    for (const op of body) {
      if (!valid || signal?.aborted) {
        valid = false
        return []
      }
      states = unique(
        states.flatMap((s): State[] => {
          if (s.exit !== "next") return [s]
          if (op.kind === "do") return evaluate(op.expr, s)
          if (op.kind === "throw") {
            evaluate(op.expr, s)
            return []
          }
          if (op.kind === "return") return evaluate(op.expr, s).map((r) => ({ ...r, exit: "return" }))
          if (op.kind === "if")
            return evaluate(op.cond, s).flatMap((r) => [...(truth(r.value) === false ? [] : run(op.yes, [r])), ...(truth(r.value) === true ? [] : run(op.no, [r]))])
          if (op.kind === "while") {
            const exits: State[] = []
            const heads = new Map([[key(s), s]])
            for (const head of heads.values()) {
              for (const test of evaluate(op.cond, { ...head, consumed: false })) {
                const restore = (x: State): State => ({ ...x, consumed: head.consumed || x.consumed })
                if (truth(test.value) !== true) exits.push(restore(test))
                if (truth(test.value) === false) continue
                for (const step of run(op.body, [test])) {
                  if (step.exit === "return") exits.push(restore(step))
                  else if (step.exit === "break") exits.push(restore({ ...step, exit: "next" }))
                  else {
                    if (!step.consumed) {
                      valid = false
                      return []
                    }
                    loops.add(op.site)
                    const next: State = { ...step, exit: "next", value: "unknown" }
                    heads.set(key(next), next)
                  }
                }
              }
            }
            return exits
          }
          return [{ ...s, exit: op.kind }]
        })
      )
    }
    return states
  }

  for (const fn of group.functions)
    for (const end of [true, false]) {
      const args: Atom[] = fn.parameters.slice(1).map(() => "unknown")
      invoke(fn, args, { end, consumed: false, value: "unknown", locals: new Map(), exit: "next" })
    }
  if (!valid || !steps.size || group.calls.some((c) => !calls.has(c.call))) return

  // A sequence of non-consuming calls must descend a finite topological
  // order. Every other edge reduces the number of remaining UTF-16 units.
  const rank = new Map<Fn, number>()
  const stack = new Set<Fn>()
  const height = (fn: Fn): number => {
    const known = rank.get(fn)
    if (known !== undefined) return known
    if (stack.has(fn)) return Infinity
    stack.add(fn)
    let distance = 0
    for (const c of group.calls) if (c.from === fn && !calls.get(c.call)) distance = Math.max(distance, 1 + height(c.to))
    stack.delete(fn)
    rank.set(fn, distance)
    return distance
  }
  if (!group.functions.every((f) => Number.isFinite(height(f)))) return
  return { calls, loops, steps, rank }
}

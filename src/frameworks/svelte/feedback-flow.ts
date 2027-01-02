import { flatMapAsync } from "../../lang/ts/async"
import { all, any, constOf, not, term, type Term as Predicate } from "../../verify/auto-proof/float-terms"
import type { ReactiveFunction, ReactiveProgram, ReactiveStatement, Term } from "../../verify/symbolic-reactive-program"
import { bool, constant, feedbackValues, type Value } from "./feedback-values"

interface State {
  slots: Map<string, Value>
  gates: Predicate[]
  updates: Predicate[]
  epoch: number
}
interface Flow {
  state: State
  value: Value
  stop?: "return" | "throw" | "suspend" | "unresolved"
}
export interface FeedbackStore {
  readonly line: number
  readonly name: string
  readonly host?: string
  readonly guards: readonly Predicate[]
}
export interface FeedbackGraph {
  readonly stores: readonly FeedbackStore[]
  readonly incomplete: readonly { reason: string; guards: readonly Predicate[] }[]
  readonly pairs: readonly Predicate[]
  readonly paths: number
  readonly resumed: boolean
}
const next = (state: State, value = constant(undefined)): Flow => ({ state, value })
const copy = (s: State): State => ({ ...s, slots: new Map(s.slots), gates: s.gates.slice(), updates: s.updates.slice() })
const bind = async (paths: Flow[], then: (s: State, value: Value) => Flow[] | Promise<Flow[]>): Promise<Flow[]> =>
  await flatMapAsync(paths, async (f) => (f.stop ? [f] : await then(f.state, f.value)))

// A symbolic transition of the synchronous part of an effect. Unknown
// predicates fork both ways. Each branch includes the relation between the
// actual condition and its control edge. Only UNSAT can certify convergence.
export const feedbackGraph = async (p: ReactiveProgram, fn: ReactiveFunction, dom: ReadonlyMap<string, string>): Promise<FeedbackGraph> => {
  const { ts, sf } = p.bindings
  const values = feedbackValues(p)
  const { fresh, arbitrary, strict } = values
  const initial: State = { slots: new Map(), gates: [], updates: [], epoch: 0 }
  const stores: FeedbackStore[] = []
  const incomplete: { reason: string; guards: Predicate[] }[] = []
  const pairs: Predicate[] = []
  let resumed = false
  for (const [id, c] of p.cells) {
    const v = arbitrary(c.subject)
    initial.slots.set(id, dom.has(id) ? { ...v, host: "element", through: id } : { ...v, refs: new Set([id]) })
  }
  const gap = (s: State, reason: string): Flow[] => {
    incomplete.push({ reason, guards: s.gates.slice() })
    return [{ ...next(s), stop: "unresolved" }]
  }
  const location = (n: Term) => {
    const expr = p.lower.origins.get(n)
    return expr ? sf.getLineAndCharacterOfPosition(expr.getStart()).line + 1 : undefined
  }
  const branch = async (s: State, predicate: Predicate, yes: (q: State) => Flow[] | Promise<Flow[]>, no: (q: State) => Flow[] | Promise<Flow[]>) => {
    const gate = fresh("branch taken")
    const fork = (positive: boolean) => {
      const child = copy(s)
      child.gates.push(term("same", gate, predicate), positive ? gate : not(gate))
      return child
    }
    if (constOf(predicate) === true) return await yes(s)
    if (constOf(predicate) === false) return await no(s)
    return [...(await yes(fork(true))), ...(await no(fork(false)))]
  }
  const argumentsOf = async (s: State, args: readonly Term[], after: (st: State, vals: Value[]) => Flow[] | Promise<Flow[]>, at = 0, vals: Value[] = []): Promise<Flow[]> => {
    const arg = args[at]
    if (!arg) return await after(s, vals)
    return await bind(await evaluate(s, arg), async (st, value) => await argumentsOf(st, args, after, at + 1, [...vals, value]))
  }
  const call = async (s: State, callee: ReactiveFunction, args: Value[], deferred = false): Promise<Flow[]> => {
    const params = callee.params.map((id, i) => [id, args[i] ?? constant(undefined)] as const)
    for (const [id, v] of params) s.slots.set(id, v)
    return (await block([next(s)], callee.body)).map((f) => {
      if (deferred && f.stop === "suspend") {
        resumed = true
        return next(f.state, arbitrary("pending continuation"))
      }
      if (f.stop === "return") return next(f.state, f.value)
      return f
    })
  }
  const external = async (s: State, n: Extract<Term, { kind: "opaque" }>): Promise<Flow[]> => {
    const origin = p.lower.origins.get(n)
    if (!origin || !ts.isCallExpression(origin)) return gap(s, n.reason)
    const target = origin.expression
    const recv = p.lower.receivers.get(n)
    const prefix = recv ? await evaluate(s, recv) : [next(s)]
    return await bind(prefix, async (st, receiver) => {
      const invoke = async (q: State) =>
        await argumentsOf(q, n.args ?? [], async (out, args) => {
          const method = ts.isPropertyAccessExpression(target) ? target.name.text : undefined
          if (receiver.host) {
            const result = arbitrary("host result")
            if (receiver.host === "element" && method === "getContext" && args[0]?.constant?.value === "2d") return [next(out, { ...result, host: "context" })]
            if (receiver.host === "context" && method === "createImageData") return [next(out, { ...result, host: "pixels" })]
            if ((receiver.host === "context" && method === "putImageData") || (receiver.host === "bytes" && method === "set")) return [next(out)]
            return gap(out, n.reason)
          }
          let root = target
          while (ts.isPropertyAccessExpression(root)) root = root.expression
          if (!(await values.imported(root)) && !(await values.propRoot(root))) return gap(out, n.reason)
          // An external call can change dependencies observed by a later
          // read. It cannot assign a private lexical binding by value.
          // Objects reachable through its arguments may also be mutated.
          out.epoch++
          for (const arg of [receiver, ...args])
            for (const id of arg.refs ?? []) {
              out.updates.push(fresh("external mutation"))
              out.slots.set(id, { ...arbitrary("modified storage"), refs: new Set([id]) })
            }
          return [next(out, arbitrary("external result"))]
        })
      const optional = origin.questionDotToken || (ts.isPropertyAccessExpression(target) && target.questionDotToken)
      return optional ? await branch(st, fresh("callee present"), invoke, async (other) => [next(other)]) : await invoke(st)
    })
  }
  const active = new Set<string>()
  const evaluate = async (s: State, n: Term): Promise<Flow[]> => {
    switch (n.kind) {
      case "literal":
        return [next(s, constant(n.value))]
      case "slot":
      case "shared":
      case "signal":
        return [next(s, s.slots.get(n.id) ?? (await values.input(n, s.epoch)))]
      case "derive": {
        const target = p.derived.get(n.id)
        if (!target || active.has(n.id)) return gap(s, "Unresolved derived input")
        active.add(n.id)
        const paths = await call(s, target, [])
        active.delete(n.id)
        return paths
      }
      case "untrack":
        return await evaluate(s, n.value)
      case "unary":
        return await bind(await evaluate(s, n.value), async (out, v) => [
          next(out, n.op === "!" ? bool(not(v.truth)) : n.op === "void" ? constant(undefined) : arbitrary("converted value")),
        ])
      case "binary":
        return await bind(await evaluate(s, n.left), async (st, left) => {
          const rhs = async (q: State) => await evaluate(q, n.right)
          const old = async (q: State) => [next(q, left)]
          if (n.op === "&&") return await branch(st, left.truth, rhs, old)
          if (n.op === "||") return await branch(st, left.truth, old, rhs)
          if (n.op === "??") return await branch(st, any([left.undef, left.nil]), rhs, old)
          return await bind(await rhs(st), async (q, right) => {
            if (n.op === "===" || n.op === "!==") {
              const equal = strict(left, right)
              return [next(q, bool(n.op === "===" ? equal : not(equal)))]
            }
            return [next(q, n.op === "," ? right : arbitrary("expression result"))]
          })
        })
      case "choose":
        return await bind(
          await evaluate(s, n.test),
          async (q, test) =>
            await branch(
              q,
              test.truth,
              async (a) => await evaluate(a, n.yes),
              async (b) => await evaluate(b, n.no)
            )
        )
      case "property":
        return await bind(await evaluate(s, n.object), async (st, object) => {
          const read = async (q: State) =>
            await bind(await evaluate(q, n.key), async (out, key) => {
              if (!key.constant) return gap(out, "A computed field can alias reactive storage")
              return [next(out, await values.field(object, String(key.constant.value)))]
            })
          return n.optional ? await branch(st, any([object.nil, object.undef]), async (a) => [next(a)], read) : await read(st)
        })
      case "assign":
        return await bind(await evaluate(s, n.value), async (out, value) => {
          if (!n.signal) {
            out.slots.set(n.id, value)
            return [next(out, value)]
          }
          const cell = p.cells.get(n.id),
            previous = out.slots.get(n.id)
          const line = location(n)
          if (!cell || !previous || !line || cell.mode !== "strict") return gap(out, "Unresolved signal store")
          stores.push({ line, name: cell.subject, guards: out.gates.slice() })
          out.updates.push(not(strict(previous, value)))
          out.slots.set(n.id, { ...value, refs: new Set([...(value.refs ?? []), n.id]) })
          return [next(out, value)]
        })
      case "mutate":
        return await bind(
          await evaluate(s, n.receiver),
          async (out, base) =>
            await argumentsOf(out, n.args, async (q, args) => {
              const id = base.through,
                line = location(n)
              const host = id && dom.get(id)
              if (!host || !id || base.host !== "element" || !line || n.op !== "=" || !args[0]?.constant) return gap(q, "The receiver of a property write may be a reactive proxy")
              const field = String(args[0].constant.value)
              stores.push({ line, name: p.cells.get(id)!.subject + "." + field, host, guards: q.gates.slice() })
              return [next(q, args[1])]
            })
        )
      case "record":
        return await argumentsOf(
          s,
          n.fields.map((f) => f.value),
          async (out, fields) => [next(out, { ...arbitrary("record"), refs: new Set(fields.flatMap((v) => [...(v.refs ?? [])])) })]
        )
      case "opaque":
        return await external(s, n)
      case "call":
        return await argumentsOf(s, n.args, async (out, args) => await call(out, n.fn, args))
      case "await":
        return await bind(await evaluate(s, n.value), async (out, v) => [{ ...next(out, v), stop: "suspend" }])
      case "operation": {
        const [cb, ...args] = n.args
        if (n.operation === "defer" && cb?.kind === "closure" && cb.fn.async) return await argumentsOf(s, args, async (out, vals) => await call(out, cb.fn, vals, true))
        if (n.operation === "promise") return await argumentsOf(s, n.args, async (out) => [next(out, arbitrary("promise"))])
        return gap(s, "Unmodeled lifecycle operation " + n.name)
      }
      default:
        return gap(s, "Incomplete synchronous effect instruction " + n.kind)
    }
  }
  const block = async (paths: Flow[], body: readonly ReactiveStatement[]): Promise<Flow[]> => {
    for (const stmt of body)
      paths = await bind(paths, async (s) => {
        if (stmt.kind === "if")
          return await bind(
            await evaluate(s, stmt.test),
            async (st, v) =>
              await branch(
                st,
                v.truth,
                async (a) => await block([next(a)], stmt.yes),
                async (b) => await block([next(b)], stmt.no)
              )
          )
        if (stmt.kind === "loop" || stmt.kind === "try" || stmt.kind === "break") return gap(s, "Unsupported synchronous control flow")
        return await bind(await evaluate(s, stmt.value), async (out, v) => {
          if (stmt.kind === "return" || stmt.kind === "throw") return [{ ...next(out, v), stop: stmt.kind }]
          if (stmt.kind === "local") out.slots.set(stmt.id, v)
          return [next(out)]
        })
      })
    return paths
  }
  const first = await call(initial, fn, [])
  for (const f of first) {
    if (f.stop === "suspend") gap(f.state, "An effect suspended its own callback")
    if (f.stop || !f.state.updates.length) continue
    const state = copy(f.state)
    state.gates.push(any(state.updates))
    state.updates = []
    for (const second of await call(state, fn, [])) {
      if (second.stop === "suspend") gap(second.state, "An effect suspended its own callback")
      if (!second.stop) pairs.push(all([...second.state.gates, any(second.state.updates)]))
    }
  }
  return { stores, incomplete, pairs, paths: first.length, resumed }
}

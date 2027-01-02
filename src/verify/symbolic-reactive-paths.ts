import { all, choose, constOf, not, type Term as FpTerm } from "./auto-proof/float-terms"
import type { ReactiveFunction, ReactiveProgram, ReactiveStatement, Term } from "./symbolic-reactive-program"
import { mutatePathHeap } from "./symbolic-reactive-path-heap"
import { applyReactivePathOperation, reactivePathProperty } from "./symbolic-reactive-path-ops"
import { copyPath, externalValue, newPath, symbol, unresolved, type Flow, type PathModel, type PathState } from "./symbolic-reactive-path-state"
import {
  compareIdentity,
  constantValue,
  pathBinary,
  pathIntrinsic,
  pathUnary,
  pathValue,
  scalar,
  truthy,
  unknown,
  valueNullish,
  type PathFrame,
  type PathValue,
  type ValueEnv,
} from "./symbolic-reactive-path-values"

const envOf = (m: PathModel, s: PathState): ValueEnv => ({ symbols: m.symbols, state: s })

const hasControlArg = (args: readonly PathValue[], heap: PathState["heap"], seen = new Set<number>()): boolean =>
  args.some((arg) => {
    if (arg.kind === "closure" || arg.kind === "cleanup-argument" || arg.kind === "signal" || arg.kind === "controller") return true
    if (arg.kind === "record" && !seen.has(arg.id)) {
      seen.add(arg.id)
      return hasControlArg([...(heap.get(arg.id) ?? arg.fields).values()], heap, seen)
    }
    return false
  })

const PATH_LIMIT = 256
const OP_LIMIT = 40_000
const next = (state: PathState, value = pathValue(undefined)): Flow => ({ state, value })
const frameAddress = (frame: PathFrame, id: string): string => `${frame.id}:${id}`

const expressionList = (
  items: readonly Term[],
  m: PathModel,
  s: PathState,
  frame: PathFrame,
  use: (state: PathState, args: readonly PathValue[]) => readonly Flow[]
): readonly Flow[] => {
  const go = (index: number, state: PathState, args: readonly PathValue[]): readonly Flow[] => {
    const item = items[index]
    if (item === undefined) return use(state, args)
    return evalPath(item, m, state, frame).flatMap((r) => (r.completion !== undefined ? [r] : go(index + 1, r.state, [...args, r.value])))
  }
  return go(0, s, [])
}

const addressOfSlot = (s: PathState, frame: PathFrame, id: string): string | undefined => {
  for (let f: PathFrame | undefined = frame; f !== undefined; f = f.parent) {
    const addr = frameAddress(f, id)
    if (s.slots.has(addr)) return addr
  }
  return undefined
}

const select = (v: PathValue, s: PathState, yes: (s: PathState) => readonly Flow[], no: (s: PathState) => readonly Flow[], m?: PathModel): readonly Flow[] => {
  const test = truthy(v, m !== undefined ? envOf(m, s) : undefined)
  if (test === undefined) return [unresolved(s, v.kind === "unknown" ? v.reason : "Branch predicate is not modeled")]
  // Retain the equations for each symbolic arm. A write under an
  // inconsistent interval still needs an UNSAT decision in decideIssues.
  // all() below only eliminates a guard and its identical negation.
  const known = constOf(test)
  if (known !== undefined) return known ? yes(s) : no(s)
  const fork = (fact: FpTerm, arm: (state: PathState) => readonly Flow[]): readonly Flow[] => {
    const facts = [...s.facts, fact]
    return constOf(all(facts)) === false ? [] : arm(copyPath(s, facts))
  }
  return [...fork(test, yes), ...fork(not(test), no)]
}

const signalValue = (m: PathModel, s: PathState, id: string): PathValue => {
  s.events.push({ kind: "read", target: id, deliberatelyUntracked: s.trackingDisabled })
  return s.signals.get(id) ?? unknown("Reactive cell read before initialization")
}
const writeValue = (m: PathModel, s: PathState, frame: PathFrame, id: string, signal: boolean, v: PathValue, shared = false): Flow => {
  if (signal) {
    if (!s.signals.has(id)) return unresolved(s, "Signal write targets unmodeled storage")
    const previous = s.signals.get(id)!
    const mode = m.program.cells.get(id)?.mode
    const same = mode === "always" ? undefined : compareIdentity(previous, v, mode === "strict", envOf(m, s))
    if (v.kind === "record" && previous.kind === "record" && constOf(same) === false) s.events.push({ kind: "notify", target: id, object: v.id })
    if (constOf(same) !== true) {
      const assigned =
        same !== undefined && constOf(same) === undefined && previous.kind === "scalar" && v.kind === "scalar" && previous.term.sort === v.term.sort
          ? scalar(choose(same, previous.term, v.term))
          : v
      s.signals.set(id, assigned)
    }
    s.events.push({ kind: "write", target: id, value: v, previous })
    if (s.stale) s.events.push({ kind: "stale-write", target: id })
  } else if (shared && s.shared.has(id)) {
    s.shared.set(id, v)
    s.events.push({ kind: "state-write", target: id, value: v })
  } else {
    const addr = addressOfSlot(s, frame, id)
    if (addr === undefined) return unresolved(s, "Mutation of unmodeled storage")
    s.slots.set(addr, v)
  }
  return next(s, v)
}

const evaluateBinary = (n: Extract<Term, { kind: "binary" }>, m: PathModel, s: PathState, f: PathFrame): readonly Flow[] =>
  evalPath(n.left, m, s, f).flatMap((r) => {
    if (r.completion !== undefined) return [r]
    const rhs = (branch: PathState) => evalPath(n.right, m, branch, f)
    const lhs = (branch: PathState) => [next(branch, r.value)]
    if (n.op === "&&") return select(r.value, r.state, rhs, lhs, m)
    if (n.op === "||") return select(r.value, r.state, lhs, rhs, m)
    if (n.op === "??") {
      if (r.value.kind === "unknown") {
        if (r.value.stringId !== undefined) return [r]
        if (r.value.valueId !== undefined) {
          const isNullish = valueNullish(envOf(m, r.state), r.value.valueId, false)
          return select(scalar(isNullish), r.state, rhs, lhs, m)
        }
        return [unresolved(r.state, r.value.reason)]
      }
      return r.value.kind === "literal" && r.value.value == null ? rhs(r.state) : [r]
    }
    return rhs(r.state).map((b) => (b.completion !== undefined ? b : next(b.state, pathBinary(n.op, r.value, b.value, envOf(m, b.state)))))
  })

const buildRecord = (n: Extract<Term, { kind: "record" }>, args: readonly PathValue[], m: PathModel, state: PathState): readonly Flow[] => {
  const fields = new Map<string, PathValue>()
  let length = 0
  for (const [i, field] of n.fields.entries()) {
    const val = args[i]!
    if (field.hole && n.array) {
      length++
      continue
    }
    if (!field.spread) fields.set(n.array ? String(length++) : field.key, val)
    else if (val.kind === "record" && (!n.array || val.array)) {
      for (const [k, item] of state.heap.get(val.id) ?? val.fields) if (k !== "length" || !val.array) fields.set(n.array ? String(length++) : k, item)
    } else return [unresolved(state, "Unmodeled spread in reactive callback")]
  }
  if (n.array) fields.set("length", pathValue(length))
  return [next(state, { kind: "record", id: m.nextId++, array: n.array, fields })]
}

const awaitValue = (m: PathModel, value: PathValue, state: PathState): readonly Flow[] => {
  state.suspended = true
  state.events.push({ kind: "await" })
  if (value.kind === "promise" && value.rejected) return [{ state, value: value.value, completion: "throw" }]
  if (m.onAwait !== undefined) return m.onAwait(value, state)
  if (value.kind === "promise") {
    if (value.controller !== undefined && state.aborted.has(value.controller)) return [{ state, value: unknown("AbortError"), completion: "throw" }]
    // Native fetch can reject independently of cancellation. Await follows one
    // successful edge and one throw edge through catch/finally.
    const rejected = value.value.kind === "response" ? [{ state: copyPath(state), value: unknown("Fetch failed"), completion: "throw" as const }] : []
    return [next(state, value.value), ...rejected]
  }
  if (value.kind === "unknown") return [unresolved(state, "Awaited thenable is not modeled")]
  return [next(state, value)]
}

const evalPath = (n: Term, m: PathModel, s: PathState, frame: PathFrame): readonly Flow[] => {
  if (++m.operations > OP_LIMIT) return [unresolved(s, "Reactive callback path budget exhausted")]
  switch (n.kind) {
    case "literal":
      return [next(s, pathValue(n.value))]
    case "slot": {
      const addr = addressOfSlot(s, frame, n.id)
      return [next(s, addr === undefined ? externalValue(m, n.id) : s.slots.get(addr)!)]
    }
    case "signal":
      return [next(s, signalValue(m, s, n.id))]
    case "shared":
      return [next(s, s.shared.get(n.id) ?? unknown("Uninitialized shared slot"))]
    case "derive": {
      if (m.directDeriveReads) {
        s.events.push({ kind: "read", target: n.id, deliberatelyUntracked: s.trackingDisabled })
        return [next(s, unknown("Derived value used as an opaque input to dependency extraction"))]
      }
      const fn = m.program.derived.get(n.id)
      return fn !== undefined ? invokePath(m, s, fn, [], frame) : [unresolved(s, "Unresolved derived callback")]
    }
    case "unary":
      return evalPath(n.value, m, s, frame).map((r) => (r.completion !== undefined ? r : next(r.state, pathUnary(n.op, r.value, envOf(m, r.state)))))
    case "binary":
      return evaluateBinary(n, m, s, frame)
    case "choose":
      return evalPath(n.test, m, s, frame).flatMap((r) =>
        r.completion !== undefined
          ? [r]
          : select(
              r.value,
              r.state,
              (st) => evalPath(n.yes, m, st, frame),
              (st) => evalPath(n.no, m, st, frame),
              m
            )
      )
    case "assign":
      return evalPath(n.value, m, s, frame).map((r) => (r.completion !== undefined ? r : writeValue(m, r.state, frame, n.id, n.signal, r.value, n.shared)))
    case "increment": {
      const addr = addressOfSlot(s, frame, n.id)
      const old = pathUnary(
        "+",
        n.signal
          ? signalValue(m, s, n.id)
          : n.shared
            ? (s.shared.get(n.id) ?? unknown("Unknown shared increment target"))
            : addr === undefined
              ? unknown("Unknown increment target")
              : s.slots.get(addr)!
      )
      const res = writeValue(m, s, frame, n.id, n.signal, pathBinary("+", old, pathValue(n.delta)), n.shared)
      return [n.prefix || res.completion !== undefined ? res : next(res.state, old)]
    }
    case "property":
      return expressionList([n.object, n.key], m, s, frame, (st, args) => {
        const base = args[0]!
        if (base.kind === "literal" && base.value == null)
          return n.optional ? [next(st)] : [{ state: st, completion: "throw", value: unknown("Property access on null or undefined") }]
        if (n.optional && base.kind === "unknown" && base.valueId !== undefined && base.stringId === undefined) {
          const isNullish = valueNullish(envOf(m, st), base.valueId, false)
          return select(
            scalar(isNullish),
            st,
            (sNull) => [next(sNull)],
            (sVal) => [next(sVal, reactivePathProperty(m, base, args[1]!, sVal))],
            m
          )
        }
        return [next(st, reactivePathProperty(m, base, args[1]!, st))]
      })
    case "mutate":
      return expressionList([n.receiver, ...n.args], m, s, frame, (st, args) => [mutatePathHeap(st, args[0]!, n.op, args.slice(1))])
    case "record":
      return expressionList(
        n.fields.map(({ value }) => value),
        m,
        s,
        frame,
        (st, args) => buildRecord(n, args, m, st)
      )
    case "await":
      return evalPath(n.value, m, s, frame).flatMap((r) => (r.completion !== undefined ? [r] : awaitValue(m, r.value, r.state)))
    case "call":
      return expressionList(n.args, m, s, frame, (st, args) => invokePath(m, st, n.fn, args, frame))
    case "invoke":
      return expressionList([n.target, ...n.args], m, s, frame, (st, args) => {
        const target = args[0]
        if (target?.kind === "closure") return invokePath(m, st, target.fn, args.slice(1), target.frame)
        if (target?.kind === "cleanup-argument") {
          const cb = args[1]
          if (cb?.kind !== "closure") return [unresolved(st, "Watcher teardown callback is unresolved")]
          if (!st.stale) st.cleanups.push(cb)
          return [next(st)]
        }
        return [unresolved(st, "Indirect callback binding is unresolved")]
      })
    case "closure":
      return [next(s, { kind: "closure", token: m.nextId++, fn: n.fn, frame })]
    case "intrinsic":
      return expressionList(n.args, m, s, frame, (st, args) => {
        if (n.name === "Object.getPrototypeOf") {
          const target = args[0] ?? pathValue(undefined)
          if (target.kind === "literal" && target.value == null) return [{ state: st, completion: "throw", value: unknown("TypeError") }]
          if (target.kind === "unknown" && target.valueId !== undefined && target.stringId === undefined && target.typeofOf === undefined) {
            const isNullish = valueNullish(envOf(m, st), target.valueId, false)
            return select(
              scalar(isNullish),
              st,
              (sNull) => [{ state: sNull, completion: "throw", value: unknown("TypeError") }],
              (sVal) => [next(sVal, pathIntrinsic(n.name, args, envOf(m, sVal)))],
              m
            )
          }
        }
        if (n.name !== "encodeURIComponent") return [next(st, pathIntrinsic(n.name, args, envOf(m, st)))]
        const arg = args[0] ?? pathValue(undefined)
        const value = constantValue(arg)
        const malformed = (state: PathState): readonly Flow[] => [{ state, completion: "throw", value: unknown("URIError") }]
        if (value !== undefined) {
          try {
            return [next(st, pathValue(encodeURIComponent(String(value.value))))]
          } catch {
            return malformed(st)
          }
        }
        if (arg.kind !== "unknown" || arg.stringId === undefined) return [unresolved(st, "Unmodeled URI coercion")]
        const valid = symbol(m, `utf16:${arg.stringId}`, "Bool", "well-formed UTF-16 input")
        return select(valid, st, (state) => [next(state, unknown("Encoded URI component"))], malformed, m)
      })
    case "untrack": {
      const was = s.trackingDisabled
      s.trackingDisabled = true
      return evalPath(n.value, m, s, frame).map((entry) => {
        entry.state.trackingDisabled = was
        return entry
      })
    }
    case "operation":
      return expressionList(n.args, m, s, frame, (st, args) => applyReactivePathOperation(m, n, args, st, (st, fn, params, parent) => invokePath(m, st, fn, params, parent)))
    case "opaque":
      return expressionList(n.args ?? [], m, s, frame, (st, args) => {
        if (m.allowOpaqueAwait && n.isCall && !hasControlArg(args, st.heap)) {
          st.unknown.push(n.reason)
          return [next(st, unknown(n.reason))]
        }
        return [unresolved(st, n.reason)]
      })
  }
}

const limit = (states: readonly Flow[], original: PathState): readonly Flow[] =>
  states.length > PATH_LIMIT ? [...states.slice(0, PATH_LIMIT), unresolved(copyPath(original), "Reactive callback exceeded the path count limit")] : states

const execBlock = (body: readonly ReactiveStatement[], m: PathModel, s: PathState, frame: PathFrame): readonly Flow[] => {
  let out: readonly Flow[] = [next(s)]
  for (const statement of body) {
    out = limit(
      out.flatMap((flow) => (flow.completion !== undefined ? [flow] : execStatement(statement, m, flow.state, frame))),
      s
    )
  }
  return out
}

const execLoop = (n: Extract<ReactiveStatement, { kind: "loop" }>, m: PathModel, s: PathState, f: PathFrame, i: number): readonly Flow[] =>
  i >= 64
    ? [unresolved(s, "Loop did not establish a finite exit within 64 iterations")]
    : evalPath(n.test, m, s, f).flatMap((r) =>
        r.completion !== undefined
          ? [r]
          : select(
              r.value,
              r.state,
              (st) =>
                execBlock([...n.body, ...n.after], m, st, f).flatMap((b) =>
                  b.completion === "break" ? [next(b.state)] : b.completion !== undefined ? [b] : execLoop(n, m, b.state, f, i + 1)
                ),
              (st) => [next(st)],
              m
            )
      )

const execTry = (n: Extract<ReactiveStatement, { kind: "try" }>, m: PathModel, s: PathState, f: PathFrame): readonly Flow[] => {
  const initial = execBlock(n.body, m, s, f)
  const caught =
    n.catchBody === undefined
      ? initial
      : initial.flatMap((flow) => {
          if (flow.completion !== "throw") return [flow]
          if (n.catchId !== undefined) flow.state.slots.set(frameAddress(f, n.catchId), flow.value)
          return execBlock(n.catchBody!, m, flow.state, f)
        })
  if (n.finallyBody === undefined) return caught
  return caught.flatMap((flow) =>
    flow.completion === "stop" ? [flow] : execBlock(n.finallyBody!, m, flow.state, f).map((fin) => (fin.completion !== undefined ? fin : { ...flow, state: fin.state }))
  )
}

const execStatement = (n: ReactiveStatement, m: PathModel, s: PathState, f: PathFrame): readonly Flow[] => {
  switch (n.kind) {
    case "break":
      return [{ state: s, value: pathValue(undefined), completion: "break" }]
    case "if":
      return evalPath(n.test, m, s, f).flatMap((r) =>
        r.completion !== undefined
          ? [r]
          : select(
              r.value,
              r.state,
              (st) => execBlock(n.yes, m, st, f),
              (st) => execBlock(n.no, m, st, f),
              m
            )
      )
    case "loop":
      return execLoop(n, m, s, f, 0)
    case "try":
      return execTry(n, m, s, f)
    default:
      return evalPath(n.value, m, s, f).map((r) => {
        if (r.completion !== undefined) return r
        if (n.kind === "return" || n.kind === "throw") return { ...r, completion: n.kind }
        if (n.kind === "local") r.state.slots.set(frameAddress(f, n.id), r.value)
        return next(r.state)
      })
  }
}

export const invokePath = (m: PathModel, s: PathState, fn: ReactiveFunction, args: readonly PathValue[], parent?: PathFrame): readonly Flow[] => {
  if (s.depth >= 32) return [unresolved(s, "Reactive call stack exceeds 32 frames")]
  const f: PathFrame = { id: m.nextId++, ...(parent !== undefined ? { parent } : {}) }
  fn.params.forEach((p, i) => s.slots.set(frameAddress(f, p), args[i] ?? pathValue(undefined)))
  s.depth++
  return execBlock(fn.body, m, s, f).map((r) => {
    r.state.depth--
    return r.completion === "return" ? next(r.state, r.value) : r
  })
}

export const createPathModel = (program: ReactiveProgram, arbitrarySignals = true): PathModel => ({ program, nextId: 1, operations: 0, symbols: new Map(), arbitrarySignals })

export const initializePath = (m: PathModel): PathState => {
  let s = newPath()
  for (const [id, init] of m.program.shared) {
    const initial = copyPath(s)
    const out = evalPath(init, m, initial, { id: 0 })
    const settled = out.length === 1 && out[0]?.completion === undefined ? out[0] : undefined
    if (settled !== undefined) s = settled.state
    else if (s.unknown.length < 8) s.unknown.push(out[0]?.state.unknown.at(-1) ?? "Unmodeled shared initializer")
    let value = settled?.value ?? unknown("Unmodeled shared initializer")
    if (m.arbitrarySignals && value.kind === "scalar") value = symbol(m, `shared:${id}`, value.term.sort, id.split(":").at(-1) ?? id)
    s.shared.set(id, value)
  }
  for (const [id, cell] of m.program.cells) {
    const out = evalPath(cell.initial, m, copyPath(s), { id: 0 })
    let value = out.length === 1 && out[0]?.completion === undefined ? out[0]!.value : unknown(`No scalar initial value for ${cell.subject}`)
    if (m.arbitrarySignals && value.kind === "scalar") value = symbol(m, `cell:${id}`, value.term.sort, cell.subject)
    else if (m.arbitrarySignals && value.kind === "literal" && typeof value.value === "string")
      value = { kind: "unknown", stringId: id, valueId: id, reason: `Symbolic string signal ${cell.subject}` }
    else if (m.arbitrarySignals && value.kind === "record" && value.array) value = { ...value, mutableLength: true }
    s.signals.set(id, value)
  }
  return s
}

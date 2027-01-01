import { snapshotObligation } from "./float-values"
import { demand, observe } from "./float-demand"
import { effectiveLength, loopSource, typedIterator } from "./float-enumeration"
import { slotCases } from "./float-slots"
import { loopStores } from "./float-alias"
import { bindPattern } from "./float-binding"
// Loop lowering separates immediately executable paths from an arbitrary inductive head.
import { evaluate, type ExprHost } from "./float-expr"
import { readIndexed } from "./float-collections"
import { cloneFlow, fork, lengthsOf, nullish, OBJECT, num, truthOf, type Flow, type FlowState, type Frame, type LoopFacts, type Value } from "./float-model"
import { scanWrites, widenLoop, type TrackedValue } from "./float-loop-state"
import { normal, runDeclarations, runStatement, summarizeMissing, type LoopNode, type StatementHost } from "./float-stmt"
import { any, constOf, literal, not, ONE, term, ZERO, type Term } from "./float-terms"
import type { JsPropertyKey } from "./float-symbols"

interface Iteration {
  readonly taken: readonly FlowState[]
  readonly back: readonly FlowState[]
  readonly exits: readonly Flow[]
}
export interface LoopStudy {
  readonly node: LoopNode
  readonly initial: FlowState
  readonly first: Iteration
  readonly prefix: readonly { readonly entry: FlowState; readonly iteration: Iteration }[]
  readonly prefixComplete: boolean
  readonly head: FlowState
  readonly step: Iteration
  readonly facts: LoopFacts
  readonly nested: readonly LoopFacts[]
  readonly cursor?: string
  readonly tracked: readonly TrackedValue[]
  readonly writes: ReturnType<typeof scanWrites>
  readonly frame?: Frame
}

export type Induction = Pick<LoopStudy, "initial" | "facts" | "tracked" | "writes"> & { readonly step: Pick<Iteration, "back" | "exits"> }

// Retain only the transition relation for safety analysis. A projected
// backedge stores the successor of each tracked component, including
// missing successors. It cannot be used for ranking or recurrence replay.
const induction = ({ initial, facts, step, tracked, writes }: LoopStudy): Induction => {
  const back = step.back.map(snapshotObligation)
  const exits = step.exits.map((e) => ({ state: snapshotObligation(e.state), completion: e.completion }))
  return {
    initial: snapshotObligation(initial),
    facts,
    writes,
    step: { back, exits },
    tracked: tracked.map((component) => {
      const values = new Map(back.map((state, i) => [state, component.get(step.back[i]!)]))
      return { ...component, get: (s: FlowState) => values.get(s) }
    }),
  }
}

interface Iterator {
  readonly source: Value
  readonly cell: string
  readonly declaration: import("typescript").VariableDeclaration | undefined
  readonly target: import("typescript").Identifier | undefined
}

const advance = (host: ExprHost, state: FlowState, incrementor: import("typescript").Expression | undefined, frame?: Frame): Flow[] => {
  return incrementor === undefined
    ? [normal(state)]
    : evaluate(host, incrementor, state, frame).map((r) => (r.thrown ? { state: r.state, completion: "throw", value: r.value } : normal(r.state)))
}

const iterate = (host: StatementHost, loop: LoopNode, input: FlowState, frame?: Frame, label?: string, iterator?: Iterator): Iteration => {
  const m = host.model
  const { ts } = m
  const taken: FlowState[] = []
  const back: FlowState[] = []
  const exits: Flow[] = []
  const afterBody = (head: FlowState): void => {
    taken.push(cloneFlow(head))
    for (const path of runStatement(host, loop.statement, head, frame)) {
      const completion = path.completion
      if (completion === "break" && (path.label === undefined || label === path.label)) {
        exits.push(normal(path.state))
        continue
      }
      if (completion !== "next" && (completion !== "continue" || (path.label !== undefined && label !== path.label))) {
        exits.push(path)
        continue
      }
      if (ts.isDoStatement(loop)) {
        for (const tested of evaluate(host, loop.expression, path.state, frame)) {
          if (tested.thrown) {
            exits.push({ state: tested.state, completion: "throw", value: tested.value })
            continue
          }
          const test = truthOf(observe(tested.value))
          if (constOf(test) !== true) exits.push(normal(fork(tested.state, not(test))))
          if (constOf(test) !== false) back.push(fork(tested.state, test))
        }
        continue
      }
      if (iterator !== undefined) {
        const i = path.state.cells.get(iterator.cell)
        effectiveLength(path.state, iterator.source)
        if (i?.kind === "number") path.state.cells.set(iterator.cell, num(term("plus", i.scalar, ONE)))
        else path.state.gaps.add("array iteration cursor is unmodelled")
      }
      for (const updated of advance(host, path.state, ts.isForStatement(loop) ? loop.incrementor : undefined, frame)) {
        if (updated.completion === "next") back.push(updated.state)
        else exits.push(updated)
      }
    }
  }

  if (iterator !== undefined) {
    const length = effectiveLength(input, iterator.source)
    const index = input.cells.get(iterator.cell)
    if (length === undefined || index?.kind !== "number") {
      input.gaps.add("iterator source length is unmodelled")
      return { taken, back, exits: [normal(input)] }
    }
    const guard = term("lt", index.scalar, length)
    if (constOf(guard) !== true) exits.push(normal(fork(input, not(guard))))
    if (constOf(guard) !== false) {
      const entered = fork(input, guard)
      const items = slotCases(m, entered, () => readIndexed(m, entered, iterator.source, index.scalar))
      const name = iterator.declaration?.name ?? iterator.target
      if (name !== undefined) {
        for (const item of items)
          for (const bound of bindPattern(host, item.state, name, item.value, frame)) {
            if (bound.thrown) exits.push({ state: bound.state, completion: "throw", value: bound.value })
            else afterBody(bound.state)
          }
      } else {
        entered.gaps.add("for-of binding target is unmodelled")
        afterBody(entered)
      }
    }
    return { taken, back, exits }
  }

  const expression = ts.isForStatement(loop) ? loop.condition : ts.isWhileStatement(loop) ? loop.expression : undefined
  if (expression === undefined) afterBody(input)
  else {
    for (const tested of evaluate(host, expression, input, frame)) {
      if (tested.thrown) {
        exits.push({ state: tested.state, completion: "throw", value: tested.value })
        continue
      }
      const test = truthOf(observe(tested.value))
      if (constOf(test) !== true) exits.push(normal(fork(tested.state, not(test))))
      if (constOf(test) !== false) afterBody(fork(tested.state, test))
    }
  }
  return { taken, back, exits }
}

const lowerLoopAt = (host: StatementHost, studies: LoopStudy[], node: LoopNode, state: FlowState, frame?: Frame, label?: string, iterator?: Iterator): Flow[] => {
  const m = host.model
  m.loopCount++
  if (!m.canStep(state)) {
    state.gaps.add("loop analysis budget exhausted")
    summarizeMissing(host, node, state, "loop analysis budget exhausted", frame)
    return [normal(state)]
  }
  if (m.replayingInput) {
    // One supplied call has a concrete heap and actual aliases. Follow its
    // backedges to exits in that store. Widening would introduce states
    // that are unreachable for this input. Retain no iteration history.
    const work = [cloneFlow(state)]
    const exits: Flow[] = []
    while (work.length) {
      const current = work.pop()!
      if (!m.canStep(current) || work.length + exits.length >= m.pathLimit) {
        m.exhausted = true
        const reason = "replay loop exceeded the control-flow budget"
        current.gaps.add(reason)
        summarizeMissing(host, node, current, reason, frame)
        exits.push(normal(current))
        break
      }
      const result = iterate(host, node, current, frame, label, iterator)
      exits.push(...result.exits)
      work.push(...result.back)
    }
    return exits
  }
  return loopStores(m, node, cloneFlow(state), host.lexical?.scope ?? frame?.scope).flatMap((initial) => lowerLoopStore(host, studies, node, initial, frame, label, iterator))
}

const lowerLoopStore = (host: StatementHost, studies: LoopStudy[], node: LoopNode, initial: FlowState, frame?: Frame, label?: string, iterator?: Iterator): Flow[] => {
  const m = host.model
  const writes = scanWrites(m, node, initial, host.lexical?.scope ?? frame?.scope)
  if (iterator !== undefined) {
    writes.cells.add(iterator.cell)
    writes.control.add(iterator.cell)
  }
  // Lowering is depth first. Retain the studies created while evaluating
  // the guard, body and update, including an inner loop with no exit.
  // Such a loop leaves no continuation carrying its facts back to us.
  const nestedStart = studies.length
  const first = iterate(host, node, cloneFlow(initial), frame, label, iterator)
  const prefix = [{ entry: initial, iteration: first }]
  let pending = [...first.back]
  const knownLength = [...initial.heap.values()].some((o) => typeof constOf(o.length) === "number")
  // Keep computing a deterministic finite prefix as long as it is cheap.
  // A symbolic guard or branch immediately switches to induction. Do not
  // pay an SMT ranking search for each instance of a small constant loop.
  const concreteCounter = (pending: readonly FlowState[]) => {
    const next = pending[0]
    if (
      pending.length !== 1 ||
      !next ||
      next.effects !== initial.effects ||
      next.facts.length !== initial.facts.length ||
      next.gaps.size ||
      next.loopFacts.length !== initial.loopFacts.length
    )
      return false
    for (const key of writes.control) {
      const current = next.cells.get(key)
      if (writes.cells.has(key) && current?.kind === "number" && typeof constOf(current.scalar) === "number") return true
    }
    for (const [id, fields] of writes.recordFields)
      for (const [name, numeric] of fields) {
        const current = next.heap.get(id)?.fields.get(name)
        if (numeric && current?.kind === "number" && typeof constOf(current.scalar) === "number") return true
      }
    return false
  }
  const exactLimit = m.pathLimit < 16 || m.loopCount >= 90 ? 1 : knownLength ? 4 : 2
  for (let depth = 1; (depth < exactLimit || (depth < 24 && concreteCounter(pending))) && pending.length > 0 && pending.length <= 3; depth++) {
    const next = pending.map((entry) => ({ entry, iteration: iterate(host, node, cloneFlow(entry), frame, label, iterator) }))
    prefix.push(...next)
    pending = next.flatMap((p) => p.iteration.back)
  }
  // A split in the final body can leave many stores but no more elements.
  // Use each store's current length (the body may have resized the array).
  if (iterator)
    pending = pending.filter((entry) => {
      const cursor = entry.cells.get(iterator.cell)
      const length = effectiveLength(entry, iterator.source)
      if (cursor?.kind !== "number" || length === undefined || constOf(term("lt", cursor.scalar, length)) !== false) return true
      prefix.push({ entry, iteration: iterate(host, node, cloneFlow(entry), frame, label, iterator) })
      return false
    })
  const facts: LoopFacts = { accepted: [], proved: false }
  // Helper calls can write through aliases nested inside their arguments.
  // Retain the union of all such writes to objects that existed at entry.
  for (const continued of pending) {
    for (const id of continued.heap.changesFrom(initial.heap) ?? [...initial.heap].map(([id]) => id)) {
      const prior = initial.heap.get(id)
      const store = continued.heap.get(id)
      if (prior && store?.written && (prior.kind === "map" || prior.kind === "array") && store !== prior && !writes.objects.has(id)) {
        writes.objects.add(id)
        writes.mayMakeHoles.add(id)
      }
    }
    for (const edit of continued.edits.slice(initial.edits.length)) {
      if (initial.heap.get(edit.id)?.kind !== "record" || writes.objects.has(edit.id)) continue
      const fields = writes.recordFields.get(edit.id) ?? new Map<JsPropertyKey, boolean>()
      if (!fields.has(edit.key)) fields.set(edit.key, false)
      writes.recordFields.set(edit.id, fields)
    }
  }
  const widened = widenLoop(m, initial, writes)
  const head = cloneFlow(widened.state)
  const prefixComplete = pending.length === 0
  let step: Iteration
  if (prefixComplete) step = { taken: [], back: [], exits: [] }
  else {
    widened.state.loopFacts.push(facts)
    step = iterate(host, node, widened.state, frame, label, iterator)
    for (const continued of step.back)
      for (const edit of continued.edits.slice(initial.edits.length)) {
        if (initial.heap.get(edit.id)?.kind === "record" && !writes.objects.has(edit.id) && !writes.recordFields.get(edit.id)?.has(edit.key))
          continued.gaps.add("continuing transition writes an untracked record field")
      }
  }
  const study: LoopStudy = {
    node,
    initial,
    ...(iterator ? { cursor: iterator.cell } : {}),
    first,
    prefix,
    prefixComplete,
    head,
    step,
    facts,
    nested: studies.slice(nestedStart).map((child) => child.facts),
    tracked: widened.tracked,
    writes,
    ...(frame !== undefined ? { frame } : {}),
  }
  if (m.opts.enabledRuleIds?.has("ts/non-termination") ?? true) studies.push(study)
  else if (step.back.length && !initial.gaps.size && !writes.reasons.size && widened.tracked.length) m.safetyLoops.push(induction(study))
  const firstExits = prefix.flatMap((p) => p.iteration.exits)
  const laterExits = step.exits
  // Local state in an arbitrary head overapproximates exits after later iterations.
  // Its obligations may prove safety after induction, but cannot supply a reachable witness.
  // A widened head already includes the initial store and later visits.
  // Preserve exact exits for replay, without multiplying abstract paths by
  // the number of prefixes at each subsequent loop.
  if (prefixComplete || laterExits.length === 0) return firstExits
  return [...firstExits.filter((e) => e.state.concrete), ...laterExits]
}

export const lowerLoop = (host: StatementHost, studies: LoopStudy[], node: LoopNode, state: FlowState, frame?: Frame, label?: string): Flow[] => {
  const m = host.model
  const { ts } = m
  if (ts.isForOfStatement(node) || ts.isForInStatement(node)) {
    return evaluate(host, node.expression, state, frame).flatMap((s): Flow[] => {
      if (s.thrown) return [{ state: s.state, completion: "throw", value: s.value }]
      const raw = ts.isForInStatement(node) ? s.value : demand(s.state, s.value)
      const missing = ts.isForInStatement(node) ? literal(false) : nullish(raw)
      const thrown: Flow[] = constOf(missing) === false ? [] : [{ state: fork(s.state, missing), completion: "throw", value: OBJECT }]
      if (constOf(missing) === true) return thrown
      if (thrown.length) s.state.facts.push(not(missing))
      const input = ts.isForInStatement(node) ? raw : typedIterator(m, s.state, node.expression, raw)
      const source = loopSource(m, s.state, input, ts.isForInStatement(node), node.expression.getText())
      if ((ts.isForOfStatement(node) && node.awaitModifier !== undefined) || lengthsOf(source, s.state) === undefined) {
        const why = "iterator protocol is unmodelled"
        summarizeMissing(host, node, s.state, why, frame)
        const uncertain = cloneFlow(s.state)
        uncertain.gaps.add(why)
        return [
          ...thrown,
          normal(cloneFlow(uncertain)),
          ...runStatement(host, node.statement, uncertain, frame).map((out) => (out.completion === "break" || out.completion === "continue" ? normal(out.state) : out)),
        ]
      }
      const cell = `iterator:${node.pos}:iteration index`
      const declaration = ts.isVariableDeclarationList(node.initializer) ? node.initializer.declarations[0] : undefined
      const target = ts.isIdentifier(node.initializer) ? node.initializer : undefined
      s.state.cells.set(cell, num(ZERO))
      return [...thrown, ...lowerLoopAt(host, studies, node, s.state, frame, label, { source, cell, declaration, target })]
    })
  }
  if (ts.isForStatement(node) && node.initializer !== undefined) {
    const init = node.initializer
    const paths = ts.isVariableDeclarationList(init) ? runDeclarations(host, init.declarations, state, frame) : advance(host, state, init, frame)
    return paths.flatMap((p) => (p.completion === "next" ? lowerLoopAt(host, studies, node, p.state, frame, label) : [p]))
  }
  return lowerLoopAt(host, studies, node, state, frame, label)
}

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

// The same immutable domain constraints appear in many forked snapshots.
// Keep their symbol dependencies with the term, without retaining old paths.
const domainSymbols = new WeakMap<Term, ReadonlySet<string>>()
const symbolsOf = (t: Term): ReadonlySet<string> => {
  const cached = domainSymbols.get(t)
  if (cached !== undefined) return cached
  const result = symbolsIn([t])
  domainSymbols.set(t, result)
  return result
}

export const connectedTerms = (terms: Iterable<Term>, used: Set<string>): readonly Term[] => {
  const domains = Array.from(terms, (term) => ({ term, ids: symbolsOf(term) }))
  const chosen = new Set<Term>()
  let changed = true
  while (changed) {
    changed = false
    for (const { term, ids } of domains) {
      if (chosen.has(term)) continue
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

export const factsOf = (s: FlowState, omit?: LoopFacts, target: readonly Term[] = []): readonly Term[] => {
  const facts = [...s.facts, ...s.loopFacts.filter((f) => f !== omit).flatMap((f) => f.accepted)]
  const used = symbolsIn([...facts, ...target])
  return used.size === 0 ? facts : [...facts, ...connectedTerms(s.domains, used)]
}

// Compute the transitive dependencies of the lowered branch, throw, and
// obligation predicates. An unrestricted accumulator need not stay in the
// same narrow interval as the loop counter for a recurrent set to be closed.
export const relevantLoop = <T extends Induction>(study: T, dependents: readonly import("./float-model").Obligation[]): T => {
  const paths = [...study.step.back, ...study.step.exits.map((e) => e.state)]
  const needed = symbolsIn(paths.flatMap((p) => p.facts))
  const support = new Set(study.writes.control)
  const close = () => {
    for (let changed = true; changed;) {
      changed = false
      for (const v of study.tracked) {
        if (support.has(v.id) || (v.head.kind === "symbol" && needed.has(v.head.id))) {
          support.add(v.id)
          for (const path of study.step.back) {
            const next = v.get(path)
            if (next !== undefined)
              for (const id of symbolsIn([next]))
                if (!needed.has(id)) {
                  needed.add(id)
                  changed = true
                }
          }
        }
      }
    }
  }
  close()
  const control = new Set(support)
  for (const o of dependents) {
    if (o.bad) for (const id of symbolsIn([o.bad])) needed.add(id)
  }
  close()
  return { ...study, writes: { ...study.writes, control }, tracked: study.tracked.filter((t) => support.has(t.id)) }
}

export const rankingTargets = (study: LoopStudy): readonly { label: string; get: TrackedValue["get"]; before: Term }[] =>
  study.tracked.filter((t) => t.head.sort === "Float64").map((t) => ({ label: t.label, get: t.get, before: t.head }))

interface Candidate {
  readonly before: Term
  readonly initial: Term
  readonly after: (s: FlowState) => Term | undefined
}
export const invariantCandidates = (study: Induction): readonly Candidate[] => {
  const out: Candidate[] = []
  const shifted = (t: Term | undefined): boolean => t?.kind === "op" && (t.op === "signedShift" || t.op === "leftShift" || t.op === "int32" || t.args.some(shifted))
  const words = study.tracked.filter((t) => t.head.sort === "Float64" && study.step.back.some((s) => shifted(t.get(s))))
  const minWord = literal(-(2 ** 31)),
    maxWord = literal(2 ** 31 - 1)
  for (const t of study.tracked) {
    if (t.head.sort === "Bool" || t.field === "length") continue
    const v = constOf(t.initial)
    const candidate = (pred: (n: Term) => Term) => {
      out.push({
        before: pred(t.head),
        initial: pred(t.initial),
        after: (s) => {
          const changed = t.get(s)
          return changed === undefined ? undefined : pred(changed)
        },
      })
    }
    if (words.includes(t)) {
      candidate((n) => term("ge", n, minWord))
      candidate((n) => term("le", n, maxWord))
      // Distinguish the initial value of a cursor from states reached
      // after narrowing another bound through a JS bitwise conversion.
      for (const other of words)
        if (other !== t) {
          const pair = (x: Term, y: Term) => any([term("eq", x, t.initial), term("le", y, maxWord)])
          out.push({
            initial: pair(t.initial, other.initial),
            before: pair(t.head, other.head),
            after: (s) => {
              const x = t.get(s),
                y = other.get(s)
              return x && y ? pair(x, y) : undefined
            },
          })
        }
    }
    if (typeof v === "number" && Number.isFinite(v)) {
      candidate((n) => term("ge", n, t.initial))
      candidate((n) => term("le", n, t.initial))
      if (Number.isInteger(v)) candidate((n) => term("integer", n))
      if (v >= 0 && v < 0xffff_ffff) candidate((n) => term("le", n, literal(0x1_0000_0000)))
      if (v >= 0 && v < 2 ** 53) candidate((n) => term("le", n, literal(2 ** 53)))
    } else {
      // Preserve exact bound expressed by a length or prior argument, if inductive.
      candidate((n) => term("ge", n, t.initial))
      candidate((n) => term("le", n, t.initial))
      candidate((n) => term("integer", n))
      candidate((n) => term("ge", n, ZERO))
    }
  }
  return out
}

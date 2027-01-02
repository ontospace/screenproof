import type { EngineReceipt } from "../../receipt"
import type { TsNode } from "../ast-utils"
import { invoke } from "./calls"
import { resultReads } from "./result-reads"
import { findPathWitness, replayValue, type ReactEvidence } from "./evidence"
import { decideFloatPaths, type DecisionOptions } from "./fp"
import { eventInput } from "./lifecycle"
import { describeValue, finding, fork, loc, type Deferred, type Fn, type ReadEvent, type Choice, type HookEffect, type RunState, type Runtime, type Value } from "./model"
import { calc, concrete, hasOpaque, knownSame, valueKey } from "./values"
import { emulateTasks } from "./effect-checks"
const RULE_DEPS = "react/effect-termination" as const
const REPEATING_APIS = new Set(["setInterval", "requestAnimationFrame", "addEventListener", "addListener", "on", "subscribe", "listen", "watch", "observe"])

const isRepeatingTask = (s: RunState, task: Deferred | undefined): boolean => {
  if (!task) return false
  if (REPEATING_APIS.has(task.description)) return true
  if (!task.resource) return false
  const res = s.resources.get(task.resource)
  return !res || REPEATING_APIS.has(res.api) || res.family === "listener" || res.family === "subscription"
}

const isRepeatingCallName = (ts: Runtime["program"]["ts"], callee: TsNode): boolean => {
  if (ts.isIdentifier(callee)) return REPEATING_APIS.has(callee.text)
  if (ts.isPropertyAccessExpression(callee)) return REPEATING_APIS.has(callee.name.text)
  return false
}

const parseSiteSpan = (fileName: string, site: string): readonly [number, number] | undefined => {
  if (!site.startsWith(fileName + ":")) return undefined
  const m = /^(\d+):(\d+):/.exec(site.slice(fileName.length + 1))
  return m ? [Number(m[1]), Number(m[2])] : undefined
}

const isSelfOnlyMountStateRead = async (
  rt: Runtime,
  state: RunState,
  effect: HookEffect,
  observed: Extract<Value, { readonly kind: "state-read" }>,
  repeating: boolean,
  readSite: string
): Promise<boolean> => {
  if (repeating || effect.callback.kind !== "function") return false
  const { ts } = rt.program
  const hook = state.hooks.find((h) => h.slot === observed.slot)
  if (!hook || !ts.isCallExpression(hook.node) || !ts.isVariableDeclaration(hook.node.parent) || !ts.isArrayBindingPattern(hook.node.parent.name)) return false
  const setterEl = hook.node.parent.name.elements[1]
  if (!setterEl || !ts.isBindingElement(setterEl) || !ts.isIdentifier(setterEl.name)) return false
  const setterId = setterEl.name
  const setterSym = await rt.program.symbolOf(setterId)
  if (!setterSym) return false

  // Resolve local function definitions inside the component body by symbol.
  const localFns = new Map<unknown, { readonly node: Fn; readonly decl: TsNode }>()
  const collectLocalFns = async (n: TsNode): Promise<void> => {
    if (ts.isFunctionDeclaration(n) && n.name) {
      const sym = await rt.program.symbolOf(n.name)
      if (sym) localFns.set(sym, { node: n, decl: n.name })
    } else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && (ts.isArrowFunction(n.initializer) || ts.isFunctionExpression(n.initializer))) {
      const sym = await rt.program.symbolOf(n.name)
      if (sym) localFns.set(sym, { node: n.initializer, decl: n.name })
    }
    const children: TsNode[] = []
    ts.forEachChild(n, (c) => {
      children.push(c)
    })
    for (const c of children) await collectLocalFns(c)
  }
  await collectLocalFns(rt.component.fn)

  // BFS from effect.callback.node to collect all AST nodes reachable inside the mount effect subtree,
  // plus any repeating callback bodies (and functions transitively called from them or cyclic helpers).
  const mountNodes = new Set<TsNode>()
  const repeatingFns = new Set<Fn>()
  const edges = new Map<Fn, Set<Fn>>()
  const helperSyms = new Set<unknown>()
  const worklist: Array<{ readonly fn: Fn; readonly repeating: boolean }> = [{ fn: effect.callback.node, repeating: false }]
  const visitedRepeat = new Set<Fn>()
  const visitedNormal = new Set<Fn>()

  while (worklist.length > 0) {
    const item = worklist.shift()!
    const seen = item.repeating ? visitedRepeat : visitedNormal
    if (seen.has(item.fn)) continue
    seen.add(item.fn)
    if (item.repeating) repeatingFns.add(item.fn)
    const walk = async (n: TsNode, inRepeat: boolean): Promise<void> => {
      mountNodes.add(n)
      if (ts.isCallExpression(n)) {
        const rep = inRepeat || isRepeatingCallName(ts, n.expression)
        if (rep && n.arguments[0] && (ts.isArrowFunction(n.arguments[0]) || ts.isFunctionExpression(n.arguments[0]))) {
          repeatingFns.add(n.arguments[0])
          worklist.push({ fn: n.arguments[0], repeating: true })
        }
        const cbIdx = isRepeatingCallName(ts, n.expression) ? 1 : -1
        if (cbIdx > 0 && n.arguments[cbIdx] && (ts.isArrowFunction(n.arguments[cbIdx]!) || ts.isFunctionExpression(n.arguments[cbIdx]!))) {
          const cb = n.arguments[cbIdx]! as Fn
          repeatingFns.add(cb)
          worklist.push({ fn: cb, repeating: true })
        }
        if (ts.isIdentifier(n.expression)) {
          const sym = await rt.program.symbolOf(n.expression)
          const target = sym ? localFns.get(sym) : undefined
          if (target) {
            helperSyms.add(sym)
            const out = edges.get(item.fn) ?? new Set<Fn>()
            out.add(target.node)
            edges.set(item.fn, out)
            worklist.push({ fn: target.node, repeating: inRepeat })
          }
        }
        const isTimer = ts.isIdentifier(n.expression) && n.expression.text === "setTimeout"
        if (isRepeatingCallName(ts, n.expression) || isTimer) {
          for (const arg of n.arguments) {
            if (!ts.isIdentifier(arg)) continue
            const sym = await rt.program.symbolOf(arg)
            const target = sym ? localFns.get(sym) : undefined
            if (!target) continue
            helperSyms.add(sym)
            const out = edges.get(item.fn) ?? new Set<Fn>()
            out.add(target.node)
            edges.set(item.fn, out)
            worklist.push({ fn: target.node, repeating: inRepeat || isRepeatingCallName(ts, n.expression) })
          }
        }
      }
      if (ts.isFunctionLikeDeclaration(n) && n !== item.fn) {
        if (inRepeat) repeatingFns.add(n)
        const children: TsNode[] = []
        ts.forEachChild(n, (c) => {
          children.push(c)
        })
        for (const c of children) await walk(c, inRepeat)
        return
      }
      const children: TsNode[] = []
      ts.forEachChild(n, (c) => {
        children.push(c)
      })
      for (const c of children) await walk(c, inRepeat)
    }
    if (item.fn.body) await walk(item.fn.body, item.repeating)
  }

  // Mark any helper in a call-graph cycle as repeating (can execute again after writing the slot).
  const onStack = new Set<Fn>()
  const visitedCycle = new Set<Fn>()
  const findCycles = (fn: Fn, stack: Fn[]): void => {
    if (onStack.has(fn)) {
      const start = stack.indexOf(fn)
      for (let i = start; i < stack.length; i++) repeatingFns.add(stack[i]!)
      return
    }
    if (visitedCycle.has(fn)) return
    visitedCycle.add(fn)
    onStack.add(fn)
    stack.push(fn)
    for (const next of edges.get(fn) ?? []) findCycles(next, stack)
    stack.pop()
    onStack.delete(fn)
  }
  findCycles(effect.callback.node, [])

  // Guardrail 3(b): reject if the read site falls inside any repeating callback/cycle.
  const span = parseSiteSpan(rt.component.node.getSourceFile().fileName, readSite)
  if (!span) return false
  const [pos, end] = span
  for (const rfn of repeatingFns) {
    if (pos >= rfn.pos && end <= rfn.end) return false
  }

  // Guardrail 3(a): every reference to setterSym (or any mount-effect helper reaching setterSym)
  // must lie strictly inside mountNodes, and setterSym must only appear as a direct call callee (never escape).
  let ok = true
  const checkRefs = async (n: TsNode): Promise<void> => {
    if (!ok) return
    if (ts.isIdentifier(n) && n !== setterId) {
      const sym = await rt.program.symbolOf(n)
      if (sym === setterSym) {
        if (!mountNodes.has(n) || !ts.isCallExpression(n.parent) || n.parent.expression !== n) {
          ok = false
          return
        }
      } else if (sym && helperSyms.has(sym)) {
        const decl = localFns.get(sym)?.decl
        if (n !== decl && !mountNodes.has(n)) {
          ok = false
          return
        }
      }
    }
    const children: TsNode[] = []
    ts.forEachChild(n, (c) => {
      children.push(c)
    })
    for (const c of children) await checkRefs(c)
  }
  await checkRefs(rt.component.fn)
  return ok
}

const reactiveLeaves = (v: Value): readonly Value[] => {
  if (v.kind === "atom") return v.origin === "reactive" ? [v] : []
  if (v.kind === "state-read") return [v]
  if (v.kind === "calc") return v.args.flatMap(reactiveLeaves)
  if (v.kind === "api" && v.receiver !== undefined) return reactiveLeaves(v.receiver)
  return []
}
const depId = (v: Value): string => (v.kind === "state-read" ? `state:${v.slot}:${(v.path ?? []).join(".")}` : valueKey(v))
const covers = (dep: Value, read: Value): boolean => {
  if (depId(dep) === depId(read)) return true
  if (dep.kind === "state-read" && read.kind === "state-read" && dep.slot === read.slot) {
    const path = dep.path ?? []
    return path.every((key, i) => key === read.path?.[i])
  }
  return dep.kind === "atom" && read.kind === "atom" && read.id.startsWith(`${dep.id}.`)
}

interface Intent {
  readonly mountOnly: boolean
  readonly ignore: ReadonlySet<string>
}
const depsIntent = (rt: Runtime, node: TsNode): Intent => {
  const { ts } = rt.program
  const file = node.getSourceFile()
  let parent = node
  while (parent.parent !== undefined && !ts.isStatement(parent)) parent = parent.parent
  const ranges = ts.getLeadingCommentRanges(file.text, parent.getFullStart()) ?? []
  const comments = ranges.map((r) => file.text.slice(r.pos, r.end)).join("\n")
  const body = /\/\/@\s*screenproof\s+deps-intent\s*\(([^)]*)\)/.exec(comments)?.[1] ?? ""
  return { mountOnly: /\bmount-only\b/.test(body), ignore: new Set((/ignore\s*:\s*([^;]+)/.exec(body)?.[1] ?? "").split(",").map((x) => x.trim())) }
}

interface Observation {
  readonly channel: string
  readonly reads: readonly ReadEvent[]
  readonly choices: readonly Choice[]
  readonly repeating: boolean
}

// Run the callback saved by React and the new closure on separate copies of
// the *same* update heap. Ref reads therefore see the latest cell in both
// runs. Event arguments, promises and the external call order are shared.
const observations = async (rt: Runtime, evidence: ReactEvidence, state: RunState, effect: HookEffect): Promise<Observation[]> => {
  const s = fork(effect.atMemo ? { ...state, ...effect.atMemo } : state)
  s.phase = effect.role === "memo" ? "memo" : effect.role === "callback" ? "callback" : "setup"
  s.observed = []
  s.updates = []
  s.deferred = []
  const observations: Observation[] = []
  const save = (channel: string, current: RunState, reads: readonly ReadEvent[], repeating = false) => {
    observations.push({ channel, reads: [...reads], choices: [...current.choices.values()], repeating })
  }
  const args = effect.role === "callback" && effect.callback.kind === "function" ? effect.callback.node.parameters.map((n) => eventInput(n)) : []
  for (const row of await invoke(rt, s, effect.frame, effect.node, effect.callback, args)) {
    if (row.kind !== "done") {
      evidence.incomplete(RULE_DEPS, "hook callback has an unresolved return path")
      continue
    }
    save("invoke", row.state, [...row.state.observed, ...resultReads(row.state, row.value, (reason) => evidence.incomplete(RULE_DEPS, reason))])
    if (effect.role === "effect" && row.value.kind === "function")
      for (const disposed of await invoke(rt, fork(row.state), effect.frame, effect.node, row.value, [])) {
        if (disposed.kind !== "done") evidence.incomplete(RULE_DEPS, "cleanup has an unresolved return path")
        else save("cleanup", disposed.state, disposed.state.observed)
      }
    if (row.state.deferred.length)
      await emulateTasks(
        row.state,
        "callback",
        () => true,
        async (result, task) => {
          if (task) save("task:" + loc(task.node), result, result.observed, isRepeatingTask(result, task))
        },
        () => evidence.incomplete(RULE_DEPS, "hook dependency analysis exceeded its async schedule bound")
      )
  }
  return observations
}

const determined = (value: Value, target: Value, oldDeps: readonly Value[], newDeps: readonly Value[]): boolean => {
  if (knownSame(value, target) === true) return true
  if (
    oldDeps.some(
      (dep, i) =>
        covers(dep, value) &&
        covers(newDeps[i]!, target) &&
        ((depId(dep) === depId(value) && depId(newDeps[i]!) === depId(target)) ||
          (dep.kind === "atom" &&
            value.kind === "atom" &&
            target.kind === "atom" &&
            newDeps[i]?.kind === "atom" &&
            value.id.slice(dep.id.length) === target.id.slice(newDeps[i].id.length)))
    )
  )
    return true
  return (
    value.kind === "calc" &&
    target.kind === "calc" &&
    value.op === target.op &&
    value.args.length === target.args.length &&
    value.args.every((v, i) => determined(v, target.args[i]!, oldDeps, newDeps))
  )
}

export const checkDependencies = async (rt: Runtime, evidence: ReactEvidence, paths: readonly { readonly state: RunState }[], opts: DecisionOptions): Promise<EngineReceipt[]> => {
  const receipts: EngineReceipt[] = []
  const checked = new Set<string>()
  const reported = new Set<string>()
  for (const { state } of paths) {
    const previous = state.priorRender
    if (!previous) continue
    for (const effect of state.effects) {
      const before = previous.effects.find((item) => item.slot === effect.slot && item.role === effect.role)
      if (!before?.deps || !effect.deps) continue
      const oldDeps = before.deps
      const newDeps = effect.deps
      const intent = depsIntent(rt, effect.node)
      if (effect.role === "effect" && intent.mountOnly) continue
      if (oldDeps.length !== newDeps.length) {
        evidence.incomplete(RULE_DEPS, "dependency tuple length changes between renders")
        continue
      }
      if (!checked.has(effect.slot)) {
        checked.add(effect.slot)
        evidence.checked(RULE_DEPS)
      }
      if (oldDeps.some((v, i) => knownSame(v, newDeps[i]!) === false)) continue
      const stable = oldDeps.map((v, i) => ({ test: calc("same", v, newDeps[i]!), positive: true })).filter((g) => g.test.kind !== "literal")
      // Only a hit can retain stale state. A cached value may be several
      // renders old. Re-running its factory on the current heap would compare
      // two new results and erase the original ref or mutable field read.
      if (effect.role !== "effect" && !effect.reused) continue
      const oldTrace: Observation[] = effect.reused?.captured
        ? [{ channel: "invoke", reads: effect.reused.captured, choices: [...state.choices.values()], repeating: false }]
        : await observations(rt, evidence, state, effect.reused ? { ...before, callback: effect.reused.value } : before)
      const newTrace = await observations(rt, evidence, state, effect)
      if (oldTrace.length * newTrace.length > 2048) {
        evidence.incomplete(RULE_DEPS, "paired hook traces exceeded 2048 paths")
        continue
      }
      for (const a of oldTrace)
        for (const b of newTrace) {
          if (a.channel !== b.channel) continue
          const aligned = alignEvents(a.reads, b.reads)
          const guards = projectStableFields(a.choices, b.choices, oldDeps, newDeps)
          if (!guards) continue
          for (const [left, right] of aligned) {
            const value = left.value
            const next = right.value
            if (determined(value, next, oldDeps, newDeps)) continue
            const leaves = reactiveLeaves(value)
            const targets = reactiveLeaves(next)
            if (!leaves.length && !targets.length) continue
            const guard = guards
            for (const [j, observed] of (leaves.length ? leaves : targets).entries()) {
              const changed = targets[j]
              if (changed && leaves.length && determined(observed, changed, oldDeps, newDeps)) continue
              const label = observed.kind === "state-read" ? (state.stateLabels.get(observed.slot) ?? `state at ${observed.slot}`) : describeValue(observed)
              const id = effect.slot + ":" + label
              if (reported.has(id) || [...intent.ignore].some((name) => name !== "" && (label === name || label.startsWith(name + ".")))) continue
              if (
                effect.role === "effect" &&
                oldDeps.length === 0 &&
                newDeps.length === 0 &&
                observed.kind === "state-read" &&
                (await isSelfOnlyMountStateRead(rt, state, effect, observed, a.repeating || b.repeating, left.site))
              )
                continue
              const goals: Choice[] = [...stable, { test: calc("same", value, next), positive: false }]
              if (changed && leaves.length && (observed !== value || changed !== next)) goals.push({ test: calc("same", observed, changed), positive: false })
              if ([...guard, ...goals].some((g) => hasOpaque(g.test))) {
                evidence.incomplete(RULE_DEPS, "an unresolved value controls the paired hook observation")
                continue
              }
              const concreteWitness = findPathWitness(guard, goals)
              let assignments = concreteWitness?.assignments
              let witness = concreteWitness?.inputs
              let level: "smt-proved" | "static-ir-proved" = "static-ir-proved"
              if (witness === undefined) {
                const decision = await decideFloatPaths(rt, opts, RULE_DEPS, guard, goals, "witness")
                if (decision.status === "inconclusive") {
                  evidence.incomplete(RULE_DEPS, decision.reason)
                  continue
                }
                if (decision.receipt) receipts.push(decision.receipt)
                if (decision.status === "unsat") continue
                assignments = decision.assignments
                witness = decision.witness ?? ""
                if (decision.receipt) level = "smt-proved"
              }
              const display = (v: Value) => describeValue(assignments ? replayValue(v, assignments) : v)
              const site = left.site.startsWith("result/") ? left.site : a.channel
              reported.add(id)
              evidence.add(
                finding(
                  rt,
                  effect.node,
                  "missing-effect-dep",
                  effect.role === "effect" ? "error" : "warning",
                  `The ${effect.role} observes reactive binding "${label}" while its dependency tuple can stay unchanged.`,
                  level,
                  `Same dependency tuple under Object.is. During ${site}, the retained value is ${display(value)} and the new value is ${display(next)}. ${witness}`
                )
              )
            }
          }
        }
    }
  }
  return receipts
}

// Match effects by the originating operation and occurrence. A short circuit
// must never pair a predicate on one trace with a call argument on the other.
const alignEvents = (before: readonly ReadEvent[], after: readonly ReadEvent[]) => {
  const groups = new Map<string, ReadEvent[]>()
  for (const event of after) {
    const group = groups.get(event.site) ?? []
    group.push(event)
    groups.set(event.site, group)
  }
  const pairs: [ReadEvent, ReadEvent][] = []
  for (const event of before) {
    const other = groups.get(event.site)?.shift()
    if (other) pairs.push([event, other])
  }
  return pairs
}

// Identical immutable dependency roots entail identical projections in
// both executions. Normalize path guards before pairing conditional calls.
const projectStableFields = (previous: readonly Choice[], current: readonly Choice[], before: readonly Value[], after: readonly Value[]): Choice[] | undefined => {
  const aliases: [string, string][] = []
  for (const [i, old] of before.entries()) {
    const a = concrete(old)
    const b = concrete(after[i]!)
    if (a.kind === "atom" && b.kind === "atom" && a.id !== b.id) aliases.push([b.id, a.id], [valueKey(b), valueKey(a)])
  }
  const project = (v: Value): Value => {
    if (v.kind === "calc") return calc(v.op, ...v.args.map(project))
    if (v.kind === "state-read" || v.kind === "context-read") return project(v.current)
    if (v.kind === "atom")
      for (const [newId, oldId] of aliases)
        if (v.id === newId || v.id.startsWith(newId + ".") || v.id.startsWith(newId + "::")) return { ...v, id: oldId + v.id.slice(newId.length) }
    return v
  }
  const facts = new Map<string, Choice>()
  for (const c of [...previous, ...current]) {
    const test = project(c.test)
    if (test.kind === "literal") {
      if (Boolean(test.value) !== c.positive) return undefined
      continue
    }
    const id = valueKey(test)
    const known = facts.get(id)
    if (known && known.positive !== c.positive) return undefined
    facts.set(id, { test, positive: c.positive })
  }
  return [...facts.values()]
}

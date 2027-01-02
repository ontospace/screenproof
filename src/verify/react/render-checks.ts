import { privateSnapshot } from "./ref-projection"
import { knownArray, readMember } from "./bindings"
import { invoke } from "./calls"
import { findPathWitness, pathText, type ReactEvidence } from "./evidence"
import { componentEvents, dispatchReactEvent } from "./event-dispatch"
import { render } from "./lifecycle"
import { atom, chain, describeValue, finding, fork, literal, loc, type Element, type ListTrial, type Outcome, type RunState, type Runtime, type Value } from "./model"
import { atomLeaves, calc, concrete, hasOpaque, knownSame, valueKey } from "./values"

interface RenderPath {
  readonly state: RunState
  readonly output: Value
}
const HOOK_RULE = "react/hook-order" as const
const REF_RULE = "react/ref-purity" as const
const STORE_RULE = "react/sync-external-store-stability" as const
const KEY_RULE = "react/unstable-list-key" as const

export const checkHooks = (rt: Runtime, evidence: ReactEvidence, paths: readonly RenderPath[]): void => {
  const unique = new Set(paths.flatMap((p) => p.state.hooks.map((h) => h.slot)))
  evidence.checked(HOOK_RULE, unique.size)
  for (const path of paths)
    for (const g of path.state.gaps.values()) {
      if (g.rule !== HOOK_RULE) continue
      evidence.incomplete(HOOK_RULE, g.reason)
      if (g.reason.startsWith("opaque hook")) evidence.add(finding(rt, g.node, "opaque-hook-unmodeled", "inconclusive", g.reason, "unverified"))
      if (g.reason.startsWith("hook ") && g.reason.includes(" ran during ") && findPathWitness(path.state.choices.values()) !== undefined)
        evidence.add(
          finding(
            rt,
            g.node,
            "hook-slot-conditional",
            "error",
            `${g.reason}; hooks require the component render dispatcher.`,
            "static-ir-proved",
            `${g.reason} with ${pathText(path.state.choices.values()) || "the rendered input"}`
          )
        )
    }
  // A pair of independent initial renders says nothing about an update.
  // Every edge below starts from the prior fiber. Its path condition keeps
  // module initialization, refs, hook cells and earlier guards intact.
  for (const { state } of paths) {
    const before = state.priorRender?.hooks
    if (!before) continue
    const after = state.hooks
    let i = 0
    while (i < before.length && before[i]!.slot === after[i]?.slot && before[i]!.name === after[i]?.name) i++
    if (i === before.length && i === after.length) continue
    const conditions = [...state.choices.values()]
    const witness = findPathWitness(conditions)
    if (!witness) {
      evidence.incomplete(HOOK_RULE, "the changed hook sequence has no replayable update path")
      continue
    }
    // A missing slot shifts all subsequent ordinals. Point at the first
    // divergent call instead of charging every unchanged call downstream.
    const hook = (after.length > before.length ? after[i] : before[i])!
    const label = hook.helper === undefined ? hook.name : hook.name + " via " + hook.helper
    if (conditions.some((c) => hasOpaque(c.test))) {
      // The path pair is feasible in the abstract model, but its branch
      // inputs include returns we cannot reproduce in a real component.
      const reason = `The hook sequence may change at ${label} during an update, depending on an unresolved return value.`
      evidence.incomplete(HOOK_RULE, reason)
      evidence.add(finding(rt, hook.node, hook.helper === undefined ? "hook-slot-conditional" : "hook-slot-aliased-conditional", "inconclusive", reason, "unverified"))
      continue
    }
    const sameNames = after.length === before.length && after.every((x, j) => x.name === before[j]!.name)
    evidence.add(
      finding(
        rt,
        hook.node,
        hook.helper === undefined ? "hook-slot-conditional" : "hook-slot-aliased-conditional",
        "error",
        sameNames ? `Hook slot ${i + 1} changes call site at ${label} between renders.` : `The hook sequence changes at ${label} during an update of the same mounted component.`,
        "static-ir-proved",
        `${witness.inputs || "State update"}: render [${before.map((h) => h.name).join(", ")}] -> render [${after.map((h) => h.name).join(", ")}]`
      )
    )
  }
}

export const checkRefs = async (rt: Runtime, evidence: ReactEvidence, path: RenderPath & { readonly args: readonly Value[] }): Promise<void> => {
  if (path.state.refs.length === 0) return
  evidence.checked(REF_RULE, path.state.refs.length)
  if (path.state.refWrites.length === 0) return
  const s = fork(path.state)
  s.updates = []
  for (const rerender of await render(rt, s, path.args)) {
    if (rerender.kind !== "done") {
      evidence.incomplete(REF_RULE, "repeated render failed to complete")
      continue
    }
    evidence.gaps([rerender.state], [REF_RULE])
    for (const write of rerender.state.refWrites) {
      if (knownSame(write.before, write.after) === true) continue
      if (await privateSnapshot(rt, rerender.state, write.id, write.before, write.after)) continue
      const changed = { test: calc("same", write.before, write.after), positive: false }
      const witness = findPathWitness(rerender.state.choices.values(), [changed])
      if (witness === undefined || hasOpaque(write.before) || hasOpaque(write.after)) {
        evidence.incomplete(REF_RULE, "idempotence of a repeated render-phase ref mutation could not be decided")
        continue
      }
      evidence.add(
        finding(
          rt,
          write.node,
          "use-ref-render-mutation",
          "error",
          `A repeated render changes the persisted ref at ${write.path} with the same input and state.`,
          "static-ir-proved",
          `ref.${write.path}: ${describeValue(write.before)} -> ${describeValue(write.after)}${witness.inputs ? `; ${witness.inputs}` : ""}`
        )
      )
    }
  }
}

export const checkSnapshots = async (rt: Runtime, evidence: ReactEvidence, path: RenderPath): Promise<void> => {
  for (const store of path.state.stores) {
    evidence.checked(STORE_RULE)
    const state = fork(path.state)
    state.phase = "snapshot"
    const pairs = await chain(
      await invoke(rt, state, rt.global, store.node, store.read, []),
      async (a, first) =>
        await chain(await invoke(rt, a, rt.global, store.node, store.read, []), async (b, second) => [{ kind: "done", state: b, value: [first, second] as const }])
    )
    for (const pair of pairs) {
      const label = store.server ? "getServerSnapshot" : "getSnapshot"
      if (pair.kind !== "done" || pair.value.some(hasOpaque)) {
        evidence.incomplete(STORE_RULE, `${label} calls an unresolved selector or throws`)
        evidence.add(finding(rt, store.node, "sync-store-opaque-selector", "inconclusive", `No quiescent two-read model is available for ${label}.`, "unverified"))
        continue
      }
      const [first, second] = pair.value
      const equal = knownSame(first, second)
      if (equal === true) continue
      const witness = findPathWitness(pair.state.choices.values(), [{ test: calc("same", first, second), positive: false }])
      if (witness === undefined) {
        evidence.incomplete(STORE_RULE, `referential comparison of ${label} could not be decided`)
        continue
      }
      evidence.add(
        finding(
          rt,
          store.node,
          "sync-store-unstable-snapshot",
          "error",
          `${label} returns different values on two consecutive reads of the same quiescent store.`,
          "static-ir-proved",
          `Object.is(${describeValue(first)}, ${describeValue(second)}) = false${witness.inputs ? ` with ${witness.inputs}` : ""}`
        )
      )
    }
  }
}

const isNullish = (v: Value | undefined): boolean => v === undefined || (v.kind === "literal" && v.value === undefined)
const isKeyType = (v: Value): boolean => v.kind === "literal" || v.kind === "calc" || (v.kind === "atom" && v.type !== "unknown")
const keyOf = (node: Element): Value | undefined => {
  const raw = node.props.get("key")
  return isNullish(raw) ? undefined : raw === undefined ? undefined : calc("string", raw)
}
const substituteIndex = (v: Value, id: string, replacement: Value): Value => {
  if (v.kind === "atom" && v.id === id) return replacement
  return v.kind === "calc" ? calc(v.op, ...v.args.map((arg) => substituteIndex(arg, id, replacement))) : v
}

const keyPrimitive = (v: Value, id: string, replacement: number): Value => substituteIndex(v, id, literal(replacement))

interface MappedRoot {
  readonly root: Element
  readonly trial: ListTrial
  readonly key: Value
}
const reorder = (left: MappedRoot, right: MappedRoot): string | undefined => {
  const a = left.trial.index
  const b = right.trial.index
  if (a.kind !== "atom" || b.kind !== "atom" || valueKey(left.trial.item) !== valueKey(right.trial.item)) return undefined
  const before = atom(`${a.id}:previous`, "first position", "index", "number")
  const after = atom(`${b.id}:following`, "second position", "index", "number")
  const facts = [
    ...left.trial.choices.map((c) => ({ test: substituteIndex(c.test, a.id, before), positive: c.positive })),
    ...right.trial.choices.map((c) => ({ test: substituteIndex(c.test, b.id, after), positive: c.positive })),
  ]
  const prior = substituteIndex(left.key, a.id, before)
  const next = substituteIndex(right.key, b.id, after)
  const witness = findPathWitness(facts, [
    { test: calc("===", before, after), positive: false },
    { test: calc("same", prior, next), positive: false },
  ])
  if (witness === undefined || facts.some((fact) => hasOpaque(fact.test))) return undefined
  const { assignments } = witness
  const previous = assignments.get(before.id)
  const following = assignments.get(after.id)
  if (previous === undefined || following === undefined) return undefined
  return `the same item moves from position ${describeValue(previous)} to ${describeValue(following)}; its keys differ under ${witness.inputs}`
}

const visitMapped = (rt: Runtime, evidence: ReactEvidence, list: Extract<Value, { kind: "list" }>, state: RunState): void => {
  const keys = new Map<string, Element>()
  for (const trial of list.trials) {
    const root = concrete(trial.output)
    if (root.kind === "heap" && root.type === "array") {
      evidence.incomplete(KEY_RULE, "a mapped item returns an array of siblings")
      continue
    }
    if (root.kind !== "jsx") {
      if (root.kind === "atom" && root.type === "unknown") evidence.incomplete(KEY_RULE, "mapped value could contain dynamically produced JSX")
      continue
    }
    evidence.checked(KEY_RULE)
    const raw = root.props.get("key")
    const key = keyOf(root)
    if (key === undefined) {
      const witness = findPathWitness(trial.choices)
      if (witness === undefined) evidence.incomplete(KEY_RULE, "missing key is on a path without a replayable input assignment")
      else
        evidence.add(
          finding(
            rt,
            root.node,
            "unstable-list-key",
            "error",
            `A rendered list item <${root.tag}> has no React key.`,
            "static-ir-proved",
            `map(item, position) -> <${root.tag}> without a key${witness.inputs ? `; ${witness.inputs}` : ""}`
          )
        )
    } else if (raw !== undefined && !isKeyType(raw) && raw.kind !== "state-read") {
      evidence.incomplete(KEY_RULE, "React key coercion for the returned value could not be resolved")
    } else {
      const pure = concrete(key)
      const origin = trial.index.kind === "atom" ? trial.index.id : undefined
      const dependsOnIndex = origin !== undefined && atomLeaves(key).some((a) => a.id === origin)
      const random = atomLeaves(key).some((a) => a.label === "Math.random()" || a.label === "Date.now()")
      if (random)
        evidence.add(
          finding(rt, root.node, "unstable-list-key", "warning", "A list key changes with time or randomness for the same item.", "static-ir-proved", `key = ${describeValue(key)}`)
        )
      if (dependsOnIndex && origin !== undefined) {
        const first = keyPrimitive(key, origin, 0)
        const second = keyPrimitive(key, origin, 1)
        const keyChanged = knownSame(first, second)
        const pair = [
          ...trial.choices.map((c) => ({ test: keyPrimitive(c.test, origin, 0), positive: c.positive })),
          ...trial.choices.map((c) => ({ test: keyPrimitive(c.test, origin, 1), positive: c.positive })),
          { test: calc("same", first, second), positive: false },
        ]
        if (keyChanged !== true && findPathWitness([], pair) !== undefined)
          evidence.add(
            finding(
              rt,
              root.node,
              "unstable-list-key",
              "warning",
              "A list key changes when the same item moves to a different position.",
              "static-ir-proved",
              `item unchanged; position 0 -> key ${describeValue(first)}; position 1 -> key ${describeValue(second)}`
            )
          )
        else {
          const pair = { root, trial, key }
          const other = reorder(pair, pair)
          if (other === undefined) evidence.incomplete(KEY_RULE, "position-derived key requires a larger or symbolic reorder model")
          else
            evidence.add(finding(rt, root.node, "unstable-list-key", "warning", "A list key changes when the same item moves to a different position.", "static-ir-proved", other))
        }
      } else if (list.materialized === undefined && pure.kind === "literal" && origin !== undefined) {
        const both = [0, 1].flatMap((index) => trial.choices.map((c) => ({ test: keyPrimitive(c.test, origin, index), positive: c.positive })))
        if (findPathWitness(both) !== undefined)
          evidence.add(
            finding(
              rt,
              root.node,
              "unstable-list-key",
              "error",
              "Distinct rows can produce the same key in a dynamic list.",
              "static-ir-proved",
              `positions 0 and 1 -> key ${describeValue(pure)}`
            )
          )
        else evidence.incomplete(KEY_RULE, "a constant key has unresolved multiplicity")
      }
      if (list.materialized !== undefined) {
        const id = valueKey(key)
        if (keys.has(id))
          evidence.add(
            finding(rt, root.node, "unstable-list-key", "error", "Two list siblings have the same React key.", "static-ir-proved", `both siblings -> key ${describeValue(key)}`)
          )
        keys.set(id, root)
      }
    }
    for (const child of root.children) visitListOutput(rt, evidence, child, state)
  }
}

export const visitListOutput = (rt: Runtime, evidence: ReactEvidence, vnode: Value, state: RunState): void => {
  const v = concrete(vnode)
  if (v.kind === "list") visitMapped(rt, evidence, v, state)
  else if (v.kind === "jsx") for (const child of v.children) visitListOutput(rt, evidence, child, state)
  else if (v.kind === "heap" && v.type === "array") {
    const list = knownArray(state, v)
    if (list !== undefined)
      visitMapped(
        rt,
        evidence,
        {
          kind: "list",
          id: v.id,
          site: v.id,
          materialized: list,
          trials: list.map((output, i) => ({ output, item: output, index: literal(i), choices: [...state.choices.values()] })),
        },
        state
      )
  }
}

const materializedLists = (v: Value): readonly Extract<Value, { kind: "list" }>[] => {
  const x = concrete(v)
  if (x.kind === "list") return [x, ...x.trials.flatMap((r) => materializedLists(r.output))]
  if (x.kind === "jsx") return x.children.flatMap(materializedLists)
  return []
}

export const hasMaterializedList = (v: Value | undefined) => v !== undefined && materializedLists(v).some((l) => l.materialized !== undefined)

// An equal value repeated within a single list is not evidence of movement.
// Track only identities unique in each of two consecutive mounted outputs.
const rowsByIdentity = async (rt: Runtime, state: RunState, trials: readonly ListTrial[]) => {
  const table = new Map<string, { identity: Extract<Value, { kind: "literal" }>; record: boolean; root: Element; index: Value; key: Value } | null>()
  for (const trial of trials) {
    const root = concrete(trial.output)
    if (root.kind !== "jsx") continue
    const key = keyOf(root)
    if (!key) continue
    const item = concrete(trial.item)
    const identity = item.kind === "heap" ? concrete(await readMember(rt, state, item, "id", root.node)) : item
    if (identity.kind !== "literal" || identity.value === undefined) continue
    const id = valueKey(identity)
    table.set(id, table.has(id) ? null : { identity, record: item.kind === "heap", root, index: trial.index, key })
  }
  return table
}

export const compareReturnedLists = async (rt: Runtime, evidence: ReactEvidence, paths: readonly RenderPath[]): Promise<void> => {
  const dynamic = new Map<string, MappedRoot[]>()
  for (const path of paths)
    for (const list of materializedLists(path.output)) {
      if (findPathWitness(path.state.choices.values()) === undefined) continue
      if (list.materialized === undefined) {
        let cases = dynamic.get(list.site)
        if (cases === undefined) dynamic.set(list.site, (cases = []))
        for (const trial of list.trials) {
          const root = concrete(trial.output)
          if (root.kind !== "jsx") continue
          const key = keyOf(root)
          if (key === undefined) continue
          const current = { root, trial, key }
          if (trial.index.kind !== "atom") continue
          const origin = trial.index.id
          const position = [...atomLeaves(key), ...trial.choices.flatMap((c) => atomLeaves(c.test))].some((a) => a.id === origin)
          if (position)
            for (const previous of cases.slice(0, 16)) {
              const witness = reorder(previous, current)
              if (witness !== undefined)
                evidence.add(finding(rt, root.node, "unstable-list-key", "warning", "A position-dependent branch changes the key of the same item.", "static-ir-proved", witness))
            }
          cases.push(current)
        }
        continue
      }
      const prior = path.state.priorRender?.view
      if (!prior) continue
      const earlierLists = materializedLists(prior).filter((l) => l.site === list.site && l.materialized !== undefined)
      if (earlierLists.length !== 1) continue
      const first = await rowsByIdentity(rt, path.state, earlierLists[0]!.trials)
      const second = await rowsByIdentity(rt, path.state, list.trials)
      const permutation =
        first.size === earlierLists[0]!.trials.length && second.size === list.trials.length && first.size === second.size && [...first].every(([id, row]) => row && second.get(id))
      for (const [id, now] of second) {
        const old = first.get(id)
        if (!old || !now || knownSame(old.index, now.index) !== false || knownSame(old.key, now.key) !== false) continue
        if (old.record !== now.record) continue
        if (!now.record && old.identity !== now.identity) {
          const from = old.identity.slot,
            to = now.identity.slot
          if (from && to && from.array === to.array) {
            if (from.cell !== to.cell) continue
          } else if (!permutation) {
            evidence.incomplete(KEY_RULE, "equal primitives in independently constructed arrays have no established identity")
            continue
          }
        }
        evidence.add(
          finding(
            rt,
            now.root.node,
            "unstable-list-key",
            "warning",
            "The same list item has different keys in two reachable render orders.",
            "static-ir-proved",
            `item ${describeValue(now.identity)}: position ${describeValue(old.index)} uses key ${describeValue(old.key)}; position ${describeValue(now.index)} uses key ${describeValue(now.key)}`
          )
        )
      }
    }
}

export const eventRuns = async (rt: Runtime, path: RenderPath, preservePending = false): Promise<readonly Outcome<Value>[]> => {
  const paths: Outcome<Value>[] = []
  for (const { lineage, key } of componentEvents(rt, path.state, path.output)) {
    const element = lineage.at(-1)!.element
    const state = fork(path.state)
    state.phase = "callback"
    state.effectOwner = undefined
    state.updates = []
    if (!preservePending) state.deferred = []
    state.observed = []
    const pending = state.deferred.length
    const run = async (base: RunState) => await dispatchReactEvent(base, lineage, key)
    const first = await run(state)
    paths.push(...first.map((out) => ({ ...out, state: fork(out.state) })))
    // A second asynchronous invocation can capture the same pre-commit render state.
    for (const out of first) {
      if (out.kind !== "done" || out.state.deferred.length === pending) continue
      out.state.trace.push(`two invocations of event handler at ${loc(element.node)} before either async continuation`)
      paths.push(...(await run(out.state)))
    }
  }
  return paths
}

import { mapAsync } from "../../../lang/ts/async"
import { keyOf, sameKey } from "./react-keys"
import { knownArray } from "../../react/bindings"
import { invoke } from "../../react/calls"
import { render } from "../../react/lifecycle"
import { atom, describeValue, fork, literal, type Element, type ListTrial, type RunState, type Value } from "../../react/model"
import { atomLeaves, calc, choose, concrete, literalString, knownSame } from "../../react/values"
import { DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import { ProjectionValues } from "./projection-values"
import { replayValue } from "../../react/scalar-domains"
import { apiName, calls, childrenProps, type Fiber } from "./runtime"

const KEY = "react-unstable-or-duplicate-key"
const INDEX = "react-index-key-stateful-list"
const NATIVE_STATE = new Set(["input", "select", "textarea"])

const siblingKeys = async (fiber: Fiber, state: RunState, nodes: readonly Element[], e: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const rows = nodes.flatMap((node) => {
    const key = keyOf(node)
    return key === undefined ? [] : [{ node, key }]
  })
  if (rows.length < 2) return
  const labels = new ProjectionValues()
  const child = (node: Element, key: Value, i: number) => "Child(" + labels.token(key) + ", " + labels.id("kind/" + node.tag) + ", " + i + ")"
  for (const [i, left] of rows.entries()) {
    for (const [j, right] of rows.entries()) {
      if (j <= i) continue
      const detail = "The rendered siblings have distinct React-coerced keys."
      const describe = (inputs: string, values: ReadonlyMap<string, Value> = new Map()) => ({
        message: "Two mounted siblings have the same React key.",
        counterexample: withInputs(
          `<${left.node.tag}> key ${describeValue(replayValue(left.key, values))} and <${right.node.tag}> key ${describeValue(replayValue(right.key, values))} collide.`,
          inputs
        ),
      })
      if (left.key.kind === "literal" && right.key.kind === "literal") {
        const pair = "PairwiseKeys(" + child(left.node, left.key, i) + ", " + child(right.node, right.key, j) + ")"
        await e.project(fiber.rt, opts, KEY, right.node.node, state, "react/ReconcileHydration", pair, detail, describe)
      } else await e.obligation(fiber.rt, opts, KEY, right.node.node, state, sameKey(left.key, right.key), detail, describe)
    }
  }
}

// Descend through fragments and host wrappers. Keep the guards of the render
// that actually owns a hook or control so an impossible branch cannot refute.
export const stateOwners = async (fiber: Fiber, state: RunState, raw: Value, depth = 0): Promise<readonly RunState[] | undefined> => {
  if (depth > 24) return undefined
  const node = concrete(raw)
  const visitChildren = async (children: readonly Value[]) => {
    const all = await mapAsync(children, async (child) => await stateOwners(fiber, state, child, depth + 1))
    const supported = all.flatMap((found) => found ?? [])
    return supported.length || all.every((found) => found !== undefined) ? supported : undefined
  }
  if (node.kind === "list") return await visitChildren(node.trials.map((row) => row.output))
  if (node.kind !== "jsx") {
    const arr = knownArray(state, node)
    return arr ? await visitChildren(arr) : node.kind === "atom" && node.origin === "opaque" ? undefined : []
  }
  if (NATIVE_STATE.has(node.tag)) return [state]
  const type = node.type
  const value = type?.kind === "component" ? type.fn : type?.kind === "function" ? type : undefined
  if (!value)
    return type?.kind === "literal" || node.tag === "Fragment" || (type?.kind === "api" && type.name === "react:Fragment") ? await visitChildren(node.children) : undefined
  const rt = { ...fiber.rt, component: { fn: value.node, node: value.node, name: node.tag } }
  const input = fork(state)
  input.stateSlots = new Map()
  input.memoSlots = new Map()
  input.refSlots = new Map()
  const found: RunState[] = []
  let unresolved = false
  for (const out of await render(rt, input, [childrenProps(input, node)], value)) {
    if (out.kind !== "done") {
      unresolved = true
      continue
    }
    if (out.state.hooks.some((hook) => ["useState", "useReducer", "useRef"].includes(hook.name))) found.push(out.state)
    else {
      const nested = await stateOwners(fiber, out.state, out.value.output, depth + 1)
      if (!nested) unresolved = true
      else found.push(...nested)
    }
  }
  return unresolved && !found.length ? undefined : found
}

const mapperFor = (fiber: Fiber, list: Extract<Value, { kind: "list" }>) =>
  calls(fiber.renderEvents).find((call) => {
    const node = call.node
    return list.site === `${node.getSourceFile().fileName}:${node.pos}:${node.end}` && ["member:map", "member:flatMap"].includes(apiName(call.target) ?? "")
  })

const itemFields = (v: Value, item: string) => new Map(atomLeaves(v).flatMap((a) => (a.id === item || a.id.startsWith(item + ".") ? [[a.id.slice(item.length), a] as const] : [])))

const checkOpenMap = async (fiber: Fiber, list: Extract<Value, { kind: "list" }>, trial: ListTrial, node: Element, e: DeepEvidence, opts: ReactTreeDeepOptions) => {
  const key = keyOf(node)
  if (!key || list.materialized !== undefined) return
  const item = concrete(trial.item),
    index = concrete(trial.index)
  const mapper = mapperFor(fiber, list)
  const rt = fiber.rt
  const gap = (reason: string) => e.incomplete(KEY, node.node, rt.component.name, reason)
  if (item.kind !== "atom" || index.kind !== "atom" || mapper?.args[0]?.kind !== "function" || mapper.target.kind !== "api" || !mapper.target.receiver || !trial.length) {
    gap("No mapped input with an executable callback and an exact length domain was recovered.")
    return
  }
  const receiver = mapper.target.receiver
  // Replay the same mapper at the same item and position. A candidate
  // identity determined by a second environment read must remain independent.
  for (const repeated of await invoke(rt, fork(fiber.state), mapper.frame, mapper.node, mapper.args[0], [item, index, receiver])) {
    if (repeated.kind !== "done" || [...repeated.state.gaps.keys()].some((id) => !fiber.state.gaps.has(id))) {
      gap("The second render of this mapped element is unresolved.")
      continue
    }
    if (repeated.value.kind !== "jsx" || repeated.value.tag !== node.tag) continue
    const next = keyOf(repeated.value)
    if (!next) continue
    const explain = (inputs: string, model: ReadonlyMap<string, Value> = new Map()) => ({
      message: "The same item at the same position gets a different key on a repeated render.",
      counterexample: withInputs("Render with key " + describeValue(replayValue(key, model)) + " -> rerender with " + describeValue(replayValue(next, model)) + ".", inputs),
    })
    const detail = "A repeat of the same mapped element at the same position preserves React state identity."
    if (knownSame(key, next) !== undefined) {
      const labels = new ProjectionValues()
      const kind = labels.id("kind/" + node.tag)
      const old = "Child(" + labels.token(key) + ", " + kind + ", 0)"
      const fresh = "Child(" + labels.token(next) + ", " + kind + ", 1)"
      await e.project(
        rt,
        opts,
        KEY,
        node.node,
        repeated.state,
        "react/ReconcileHydration",
        "ReconcileChild([" + old + "], " + fresh + ").stateId == " + old + ".stateId",
        detail,
        explain
      )
    } else await e.obligation(rt, opts, KEY, node.node, repeated.state, calc("!", sameKey(key, next)), detail, explain)
  }
  const other = atom(index.id + ":other", "other position", "index", "number")
  const distinctPosition = calc("and", calc("!==", index, other), calc("<", other, trial.length))
  const rowFields = itemFields(key, item.id)
  const second = { ...item, id: item.id + ":other", label: "other element" }
  const show = (v: Value, model: ReadonlyMap<string, Value>) => describeValue(replayValue(v, model))
  for (const pair of choose(fork(fiber.state), distinctPosition)) {
    if (pair.kind !== "done" || !pair.value) continue
    for (const same of [false, true]) {
      const input = same ? item : second
      for (const result of await invoke(rt, fork(pair.state), mapper.frame, mapper.node, mapper.args[0], [input, other, receiver])) {
        if (result.kind !== "done" || result.value.kind === "atom" || [...result.state.gaps.keys()].some((id) => !pair.state.gaps.has(id))) {
          gap("A second mapper invocation has unresolved output or effects.")
          continue
        }
        if (result.value.kind !== "jsx") continue
        const moved = keyOf(result.value)
        if (!moved) continue
        const equal = sameKey(key, moved)
        if (same) {
          const owners = await stateOwners(fiber, result.state, node)
          if (!owners) {
            e.incomplete(INDEX, node.node, rt.component.name, "The list row has unresolved stateful descendants.")
            continue
          }
          for (const path of owners)
            await e.obligation(rt, opts, INDEX, node.node, path, calc("!", equal), "The same stateful item keeps its key at every other reachable position.", (inputs, model) => ({
              message: "A stateful item gets a different key when moved to another list position.",
              counterexample: withInputs(
                `Same item at position ${show(index, model)}: key ${show(key, model)} -> position ${show(other, model)}: key ${show(moved, model)}.`,
                inputs
              ),
            }))
          continue
        }
        // The caller controls the data. Prove injectivity of the key
        // function on the projected fields without assuming an 'id' is unique.
        const nextFields = itemFields(moved, second.id)
        const fields = new Set([...rowFields.keys(), ...nextFields.keys()])
        let distinct = literal(!fields.size)
        for (const name of fields) {
          const a = rowFields.get(name) ?? nextFields.get(name)!
          const b = nextFields.get(name) ?? a
          const x = { ...a, id: item.id + name },
            y = { ...b, id: second.id + name }
          // Keyed collections identify +0 and -0, and they identify two NaNs.
          const equalInput = calc("or", calc("same", x, y), calc("===", x, y))
          distinct = calc("or", distinct, calc("!", equalInput))
        }
        const scope = fields.size
          ? " when the mapped key inputs differ under SameValueZero (" + [...fields].map((s) => s || "item").join(", ") + "). Equal inputs can still collide."
          : "."
        for (const inputs of choose(result.state, distinct)) {
          if (inputs.kind !== "done" || !inputs.value) continue
          await e.obligation(rt, opts, KEY, node.node, inputs.state, equal, "Every pair of valid positions produces different sibling keys" + scope, (facts, model) => ({
            message: "The list mapping can generate the same sibling key at two positions.",
            counterexample: withInputs(`Positions ${show(index, model)} and ${show(other, model)} both produce key ${show(key, model)}.`, facts),
          }))
        }
      }
    }
  }
}

export const checkKeys = async (fiber: Fiber, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const walk = async (value: Value): Promise<void> => {
    const node = concrete(value)
    if (node.kind === "jsx") {
      await siblingKeys(
        fiber,
        fiber.state,
        node.children.flatMap((item) => (item.kind === "jsx" ? [item] : [])),
        evidence,
        opts
      )
      for (const child of node.children) await walk(child)
      return
    }
    if (node.kind === "list") {
      if (node.materialized !== undefined)
        await siblingKeys(
          fiber,
          fiber.state,
          node.materialized.flatMap((item) => (item.kind === "jsx" ? [item] : [])),
          evidence,
          opts
        )
      for (const trial of node.trials) {
        const row = concrete(trial.output)
        if (row.kind !== "jsx") continue
        await checkOpenMap(fiber, node, trial, row, evidence, opts)
        await walk(row)
      }
      return
    }
    const array = knownArray(fiber.state, node)
    if (array === undefined) return
    await siblingKeys(
      fiber,
      fiber.state,
      array.flatMap((item) => (item.kind === "jsx" ? [item] : [])),
      evidence,
      opts
    )
    for (const child of array) await walk(child)
  }
  await walk(fiber.view.output)
  const previous = calls(fiber.renderEvents).some((call) => ["global:Date.now", "global:Math.random", "global:crypto.randomUUID"].includes(apiName(call.target) ?? ""))
  if (!previous) return
  for (const result of await render(fiber.rt, fork(fiber.state), fiber.view.args, fiber.closure)) {
    if (result.kind !== "done") continue
    const keys = (raw: Value, state: RunState): readonly { readonly node: Element; readonly key: Value }[] => {
      const node = concrete(raw)
      if (node.kind === "jsx") {
        const key = keyOf(node)
        return [...(key === undefined ? [] : [{ node, key }]), ...node.children.flatMap((child) => keys(child, state))]
      }
      const items = node.kind === "list" ? node.trials.map((row) => row.output) : (knownArray(state, node) ?? [])
      return items.flatMap((child) => keys(child, state))
    }
    const before = keys(fiber.view.output, fiber.state)
    const after = keys(result.value.output, result.state)
    for (const [i, left] of before.entries()) {
      const right = after[i]
      if (right === undefined || right.node.node !== left.node.node || (literalString(left.key) !== undefined && literalString(right.key) !== undefined)) continue
      const fromEnvironment = atomLeaves(left.key).some((atom) => atom.intrinsic !== undefined)
      if (!fromEnvironment) continue
      await evidence.obligation(
        fiber.rt,
        opts,
        KEY,
        left.node.node,
        result.state,
        calc("!", sameKey(left.key, right.key)),
        "The same child keeps its key across a repeated render.",
        (inputs) => ({
          message: "A repeated render changes a child's key with unchanged component inputs.",
          counterexample: withInputs(`Render: key ${describeValue(left.key)} -> rerender: key ${describeValue(right.key)}.`, inputs),
        })
      )
    }
  }
}

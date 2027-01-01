import { atomLeaves, calc, concrete } from "../../react/values"
import { describeValue, fork, literal, type Atom, type RunState, type Value } from "../../react/model"
import { replayValue } from "../../react/scalar-domains"
import { type DeepEvidence, withInputs } from "./evidence"
import { renderedValues } from "./jsx-values"
import type { ReactTreeDeepOptions } from "./index"
import { replayTree, type Fiber, type RootEnvironment, type TreePath } from "./runtime"
import { sameKey } from "./react-keys"
import { reachableHeap } from "./reducer-model"

const IDENTITY = "identity-leak-missing-key"

export const eligibleIdentities = (path: TreePath, fiber: Fiber): readonly Atom[] => {
  if (!fiber.parent) return []
  const roots = new Set(path.fibers[0]?.view.args.flatMap((v) => atomLeaves(v).map((a) => a.id)))
  const found = new Map<string, Atom>()
  const values = [...fiber.state.stateSlots.values(), ...fiber.state.refSlots.values()]
  const reachable = reachableHeap(fiber.state, values)
  for (const [key, v] of fiber.state.heap) if (reachable.has((JSON.parse(key) as [string, string])[0])) values.push(v)
  for (const value of values) {
    for (const source of atomLeaves(value)) {
      if (source.origin === "opaque" || source.type === "object" || source.type === "function") continue
      if (source.root !== undefined && roots.has(source.root)) found.set(source.id, source)
    }
  }
  return [...found.values()]
}

const observation = (raw: Value, text: boolean): Value | undefined => {
  const value = concrete(raw)
  if (value.kind === "literal" && (value.value == null || (text && typeof value.value === "boolean"))) return literal("")
  if (text && value.kind === "atom" && value.type === "boolean") return literal("")
  if (!["literal", "calc", "atom"].includes(value.kind)) return undefined
  return calc("string", value)
}
const display = (fiber: Fiber): readonly Value[] =>
  renderedValues(fiber.state, fiber.view.output).flatMap((v) => {
    if (v.kind === "jsx") {
      if (v.type?.kind !== "literal") return []
      return [...v.props].flatMap(([k, p]) => {
        if (k === "checked") return [calc("truth", p)]
        if (k !== "value" && k !== "defaultValue" && k !== "title" && k !== "aria-label") return []
        return observation(p, false) ?? []
      })
    }
    const rendered = observation(v, true)
    return rendered ? [rendered] : []
  })

const cleanReplay = (original: RootEnvironment, path: TreePath): boolean =>
  [...path.state.gaps].every(([key, row]) => original.state.gaps.has(key) || row.rule === "react/provider-key-composition")

const together = (a: RunState, b: RunState): RunState | undefined => {
  const out = fork(a)
  for (const [k, v] of b.choices) {
    const existing = out.choices.get(k)
    if (existing && existing.positive !== v.positive) return undefined
    out.choices.set(k, v)
  }
  return out
}

const sameOutput = (a: Value, b: Value): Value => {
  if ((a.kind === "calc" && a.op === "truth") || (b.kind === "calc" && b.op === "truth")) return calc("same", a, b)
  return sameKey(a, b)
}

/** Self-compose a mount and update with an independent fresh mount. Both
 * histories share all other props. State is carried through the actual
 * component tree only on branches with matching element types and keys. */
export const checkIdentity = async (origin: RootEnvironment, fiber: Fiber, subject: Atom, opts: ReactTreeDeepOptions, evidence: DeepEvidence): Promise<void> => {
  const site = fiber.element?.node ?? fiber.rt.component.node
  const name = fiber.rt.component.name
  const incomplete = (reason: string) => evidence.incomplete(IDENTITY, site, name, reason)
  const change = (step: string): Atom => ({ ...subject, id: step + ":" + subject.id, label: subject.label + " (" + step + ")" })
  const left = change("before"),
    right = change("after")
  const second = new Map([[subject.id, right]])
  const distinct = calc("!", calc("same", left, right))
  const histories = await replayTree(origin, new Map([[subject.id, left]]))
  const fresh = await replayTree(origin, second)
  for (const old of histories) {
    if (opts.signal?.aborted) {
      incomplete("The component update was cancelled.")
      return
    }
    if (old.kind !== "done" || !cleanReplay(origin, old.value)) {
      incomplete("The first render has unresolved operations.")
      continue
    }
    const previous = old.value.fibers.find((f) => f.id === fiber.id && f.closure.node === fiber.closure.node)
    if (!previous) continue
    const before = display(previous)
    if (!before.some((v) => atomLeaves(v).some((a) => a.id === left.id))) continue
    for (const next of await replayTree(origin, second, old.value)) {
      if (next.kind !== "done" || !cleanReplay(origin, next.value)) {
        incomplete("The component update has unresolved operations.")
        continue
      }
      const instance = next.value.fibers.find((f) => f.id === fiber.id && f.closure.node === previous.closure.node)
      if (!instance) continue
      // A remount has no inherited component-local state. The retained
      // branch carries all key equalities as execution constraints.
      if (!instance.reused) continue
      const reused = display(instance)
      for (const control of fresh) {
        if (control.kind !== "done" || !cleanReplay(origin, control.value)) {
          incomplete("A fresh mount has unresolved operations.")
          continue
        }
        const clean = control.value.fibers.find((f) => f.id === fiber.id && f.closure.node === previous.closure.node)
        if (!clean) continue
        const expected = display(clean)
        const state = together(next.state, control.state)
        if (!state) continue
        if (expected.length !== before.length || reused.length !== before.length) {
          incomplete("The visible control or text structure changed between renders.")
          continue
        }
        for (const [index, original] of before.entries()) {
          if (!atomLeaves(original).some((a) => a.id === left.id)) continue
          const retained = reused[index]!,
            reset = expected[index]!
          const stale = calc("and", sameOutput(retained, original), calc("!", sameOutput(retained, reset)))
          const leak = calc("and", distinct, stale)
          const detail = "Varying " + subject.label + " preserves no old display value that would differ on a fresh mount."
          await evidence.obligation(fiber.rt, opts, IDENTITY, site, state, leak, detail, (inputs, values) => {
            const describe = (value: Value) => describeValue(replayValue(value, values))
            return {
              message: "A reused component still shows its previous input after the prop changes. A fresh mount shows a different value.",
              counterexample: withInputs(
                `${subject.label}: ${describe(left)} -> ${describe(right)}. The reused ${name} renders ${describe(retained)}, while a fresh mount renders ${describe(reset)}.`,
                inputs
              ),
              witness: [`Mount ${describe(left)}`, `Rerender ${describe(right)} at the same key and position`, `Observed ${describe(retained)} instead of ${describe(reset)}`],
            }
          })
        }
      }
    }
  }
}

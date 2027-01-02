import { knownArray } from "../../react/bindings"
import { invoke } from "../../react/calls"
import { depsMatch } from "../../react/hooks"
import { render } from "../../react/lifecycle"
import { chain, describeValue, done, fork, UNDEFINED, type RunState } from "../../react/model"
import { calc, concrete, hasOpaque, knownSame } from "../../react/values"
import { type DeepEvidence, withInputs } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import { ProjectionValues } from "./projection-values"
import { apiName, calls, type Fiber } from "./runtime"

type Use = ReturnType<typeof calls>[number]
const uses = (f: Fiber) => calls(f.renderEvents).filter((c) => apiName(c.target) === "react:useImperativeHandle")
const compute = async (fiber: Fiber, s: RunState, hook: Use) => {
  s.phase = "setup"
  return await invoke(fiber.rt, s, hook.frame, hook.node, hook.args[1] ?? UNDEFINED, [])
}
const deps = (s: RunState, hook: Use) => {
  const value = concrete(hook.args[2] ?? UNDEFINED)
  if (value.kind === "literal" && value.value == null) return null
  return knownArray(s, value)
}

export const checkHandles = async (fiber: Fiber, initial: RunState, code: string, evidence: DeepEvidence, opts: ReactTreeDeepOptions) => {
  if (fiber.hidden) return
  const rt = fiber.rt
  for (const [ordinal, hook] of uses(fiber).entries()) {
    const ref = concrete(hook.args[0] ?? UNDEFINED)
    if (ref.kind === "literal" && ref.value == null) continue
    const unsupported = (reason: string) => evidence.incomplete(code, hook.node, rt.component.name, reason)
    const prior = deps(initial, hook)
    if (prior === undefined) {
      unsupported("The attached handle's dependencies could not be evaluated.")
      continue
    }
    const outputs = await chain(await compute(fiber, fork(initial), hook), async (mounted, first) => {
      const cutoff = mounted.events?.length ?? 0
      return await chain(await render(rt, mounted, fiber.view.args, fiber.closure), async (again) => {
        const next = calls(again.events?.slice(cutoff)).filter((c) => apiName(c.target) === "react:useImperativeHandle")[ordinal]
        if (!next || next.node !== hook.node) {
          unsupported("The next render changes the handle's hook order.")
          return []
        }
        const following = deps(again, next)
        if (following === undefined) {
          unsupported("The next handle's dependencies are unresolved.")
          return []
        }
        const current = next.args[0] ?? UNDEFINED
        const compare = prior === null || following === null ? done(again, false) : await depsMatch(again, [...prior, ref], [...following, current])
        return await chain(compare, async (committing, reused) => {
          if (reused) return done(committing, { first, second: first, mode: "EqualDependencies" })
          if (following !== null) return []
          const same = knownSame(ref, current)
          if (same === undefined) {
            unsupported("The handle's ref identity is unresolved.")
            return []
          }
          if (!same) return []
          return await chain(await compute(fiber, committing, next), async (end, second) => done(end, { first, second, mode: "AlwaysRun" }))
        })
      })
    })
    for (const output of outputs) {
      const gap = [...output.state.gaps].find(([k]) => !initial.gaps.has(k))
      if (output.kind !== "done" || gap) {
        unsupported(gap?.[1].reason ?? "The imperative factory did not complete both renders.")
        continue
      }
      const { first, second, mode } = output.value
      if (hasOpaque(first) || hasOpaque(second)) {
        unsupported("The exposed handle has unresolved identity.")
        continue
      }
      const detail = "The same ref retains the imperative handle across two equivalent renders."
      const explain = (inputs: string) => ({
        severity: "warning" as const,
        message: "Without a dependency array the imperative factory replaces its handle on an equivalent render.",
        counterexample: withInputs(`Attach ${describeValue(first)} to a non-null ref -> render with the same inputs -> attach ${describeValue(second)}.`, inputs),
      })
      if (knownSame(first, second) === undefined) {
        await evidence.obligation(rt, opts, code, hook.node, output.state, calc("!", calc("same", first, second)), detail, explain)
      } else {
        const labels = new ProjectionValues()
        await evidence.project(
          rt,
          opts,
          code,
          hook.node,
          output.state,
          "react/RenderCommit",
          "HandleStable(" + labels.token(first) + ", " + labels.token(second) + ", " + mode + ")",
          detail,
          explain
        )
      }
    }
  }
}

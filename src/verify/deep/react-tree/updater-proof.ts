// A body-level frame proof works even when the caller depends on a host
// or an unmodelled renderer. No invocation or component reachability is
// inferred. Counterexamples still require the execution in reducer-model.
import type { DataflowProgram } from "../../ts-dataflow"
import { decideKernel } from "../../kernel-decision"
import { loc } from "../../react/model"
import { setterCalls, type SetterCall } from "./dispatch-ownership"
import { ruleId, type DeepEvidence } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import { updaterFrame, type Exit } from "./updater-frame"

const code = "react-reducer-inplace-mutation-bailout"

// Over-approximate each possible normal exit. A possibly dirty path
// leaves its result heap unconstrained. Every allocation creates a new
// identity. A read-only path can return any value, including its input.
const relation = (exit: Exit): string => {
  const fields: string[] = []
  if (!exit.changed) fields.push("heapOut == heapIn")
  if (exit.fresh) fields.push("returned.Ref? && (previous.Ref? ==> previous.id != returned.id)")
  return fields.length ? "(" + fields.join(" && ") + ")" : "true"
}

export const frameProposition = (exits: readonly Exit[]): string => {
  if (!exits.length) throw new Error("A frame needs at least one normal exit.")
  const alternatives = [...new Set(exits.map(relation))]
  const implication = "((" + alternatives.join(" || ") + ") ==> StateConsistent(previous, returned, heapIn, heapOut))"
  // Also instantiate the universal formula on a one-cell heap edit. This
  // supplies an existential witness for a failed frame without pretending
  // the abstract exit is reachable in the component.
  const instance =
    "(var previous:=Ref(0); var returned:=previous; var heapIn: map<nat,HeapEntry>:=map[0:=Own(0)]; var heapOut: map<nat,HeapEntry>:=map[0:=Own(1)]; ((" +
    alternatives.join(" || ") +
    ") ==> (StateConsistent(previous, returned, heapIn, heapOut) && (ShouldBailout(previous,returned) ==> heapIn[0] == heapOut[0]))))"
  return "(forall previous: Value, returned: Value, heapIn: map<nat, HeapEntry>, heapOut: map<nat, HeapEntry> :: " + implication + ") && " + instance
}

const firstStep = (p: DataflowProgram, site: SetterCall) => {
  const body = site.closure.body!
  return p.ts.isBlock(body) ? (body.statements[0] ?? body) : body
}

export const verifyUpdaterFrames = async (p: DataflowProgram, evidence: DeepEvidence, opts: ReactTreeDeepOptions) => {
  for (const site of await setterCalls(p)) {
    if (opts.signal?.aborted) return
    const { call, closure, name, target } = site
    const node = firstStep(p, site)
    if (target.owner === "navigation" || target.owner === "atom-action") {
      const kind = target.owner === "navigation" ? "React Router navigation" : "a Jotai atom action"
      evidence.invariant(
        code,
        node,
        name + " dispatch",
        "static-ir-proved",
        "The callback is passed to " +
          kind +
          " through " +
          target.source.getText() +
          ". No React state dispatch occurs at this call. The receiving API's own update semantics are outside this claim.",
        "Dispatch target is outside the React state queue"
      )
      continue
    }
    const frame = await updaterFrame(p, closure)
    if (frame.open || !frame.exits.length || frame.exits.some((e) => !e.fresh && e.changed)) continue
    const subject = name + " updater"
    const result = await decideKernel({
      kernelId: "react/UpdateQueue",
      ruleId: ruleId(code),
      source: JSON.stringify([loc(call), call.getText(), target.source.getText(), frame.exits.map((e) => [loc(e.node), e.fresh, e.changed])]),
      proposition: frameProposition(frame.exits),
      ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
      ...(opts.cache ? { cache: opts.cache } : {}),
      ...(opts.z3Path ? { z3Path: opts.z3Path } : {}),
      ...(opts.signal ? { signal: opts.signal } : {}),
    })
    if (result.status === "inconclusive") {
      evidence.incomplete(code, node, subject, result.reason)
      continue
    }
    evidence.receipts.push(result.receipt)
    if (result.status !== "holds") continue
    const receiver = target.owner === "updater-parameter" ? "If this callback is used as a state updater, " : "For any invocation of the state updater, "
    evidence.invariant(
      code,
      node,
      subject,
      "smt-proved",
      receiver +
        "an Object.is bailout preserves the input heap across all " +
        frame.exits.length +
        " normal exits. This assumes ordinary data properties, built-in conversions and methods, correct input types, and consistent hook order. It does not assert that this callback runs.",
      "Updater preserves the state on bailout"
    )
  }
}

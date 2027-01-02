import { mapAsync } from "../../lang/ts/async"
import type { EffectBindings } from "./bindings"
import type { EffectUiDefinition } from "./ui-extract"
import { uiOption } from "./ui-extract"
import { arrayElements } from "./extract-helpers"
import { rootContext } from "./extract"
import { extractQueryKey, type QueryKeyModel } from "./query-model"
import type { EffectCommandConcurrency } from "../../effect/ui-types"

export type CommandMode = "concurrent" | "queue" | "switch"
export type RunStatus = "running" | "queued" | "awaiting" | "stopping" | "delivered" | "dropped"

export interface CommandModel {
  readonly mode: CommandMode
  readonly intended: EffectCommandConcurrency
  readonly grouped: boolean
  readonly groupFields: readonly string[]
  readonly argsKeyModel?: QueryKeyModel
  readonly guard?: Readonly<{
    readonly initial: boolean
    readonly onSubmit: Readonly<Record<"idle" | "busy", { readonly busy: boolean; readonly issue: number }>>
    readonly onComplete: Readonly<Record<"idle" | "busy", { readonly busy: boolean; readonly issue: number }>>
  }>
}

export interface CommandTrace {
  readonly trace: readonly string[]
  readonly message: string
}

export interface CommandModelReport {
  readonly violations: readonly CommandTrace[]
  readonly states: number
  readonly maxRequests: number
}

export const commandIntent = async (bindings: EffectBindings, def: EffectUiDefinition): Promise<EffectCommandConcurrency | undefined> => {
  const expected = await bindings.key(uiOption(bindings, def, "concurrency"))
  const mode = await bindings.key(uiOption(bindings, def, "mode"))
  if (expected === "queue" || expected === "drop" || expected === "exhaust" || expected === "switch") return expected
  return mode === "queue" || mode === "switch" ? mode : undefined
}

export const extractCommandMode = async (bindings: EffectBindings, def: EffectUiDefinition): Promise<Omit<CommandModel, "intended"> | undefined> => {
  if (def.options === undefined) return undefined
  const modeOption = uiOption(bindings, def, "mode")
  const mode = modeOption === undefined ? "concurrent" : await bindings.key(modeOption)
  if (mode !== "queue" && mode !== "switch" && mode !== "concurrent") return undefined
  const groupProp = uiOption(bindings, def, "group")
  if (groupProp === undefined) return { mode, grouped: false, groupFields: [] }
  const members = await arrayElements(rootContext(bindings, def.node.getSourceFile()), groupProp)
  const group = members && (await mapAsync(members, bindings.key))
  if (group === undefined || group.some((field) => field === undefined)) return undefined
  const args = await extractQueryKey(bindings, def, false)
  if (args === undefined) return undefined
  const fields = group.filter((name): name is string => name !== undefined)
  if (fields.some((name) => !args.fields.some((field) => field.path[0] === name))) return undefined
  return { mode, grouped: fields.length > 0, groupFields: fields, argsKeyModel: args }
}

interface CommandFlight {
  readonly id: number
  readonly key: number
  readonly status: RunStatus
  readonly cutBy?: number
}

interface State {
  readonly flights: readonly CommandFlight[]
  readonly submitted: number
  readonly busy: boolean
  readonly trace: readonly string[]
}

const requests = 3
const isHolding = (run: CommandFlight): boolean => run.status === "running" || run.status === "stopping"
const isLive = (run: CommandFlight): boolean => run.status !== "dropped" && run.status !== "delivered"

const issue = (before: State, mode: CommandMode, key: number, id: number): State => {
  const group = before.flights.filter((f) => f.key === key)
  const waiting = mode !== "concurrent" && group.some(isHolding)
  const flights =
    mode === "switch"
      ? before.flights.map((flight): CommandFlight => {
          if (flight.key !== key || !isLive(flight) || flight.status === "stopping") return flight
          return { ...flight, status: flight.status === "running" ? "stopping" : "dropped", cutBy: id }
        })
      : before.flights
  return { ...before, flights: [...flights, { id, key, status: waiting ? "queued" : "running" }] }
}

const replace = (state: State, id: number, status: RunStatus): State => ({
  ...state,
  flights: state.flights.map((run) => (run.id === id ? { ...run, status } : run)),
})

const onComplete = (state: State, mode: CommandMode, flight: CommandFlight): State => {
  const next = replace(state, flight.id, flight.status === "stopping" ? "dropped" : "awaiting")
  const group = next.flights.filter((run) => run.key === flight.key)
  if (mode === "concurrent" || group.some(isHolding)) return next
  const queued = group.find((run) => run.status === "queued")
  return queued === undefined ? next : replace(next, queued.id, "running")
}

const deliverable = (state: State, mode: CommandMode, f: CommandFlight): boolean =>
  f.status === "awaiting" && (mode !== "queue" || state.flights.find((other) => other.key === f.key && other.status === "awaiting")?.id === f.id)

const enqueue = (pending: State[], state: State, label: string): void => {
  pending.push({ ...state, trace: [...state.trace, label] })
}

/** Enumerates submission, interruption cleanup, and deferred delivery orders per encoded group. */
export const runCommandModel = (model: CommandModel): CommandModelReport => {
  const pending: State[] = [{ flights: [], submitted: 0, busy: model.guard?.initial ?? false, trace: [] }]
  const visited = new Set<string>()
  const violations: CommandTrace[] = []
  while (pending.length > 0 && violations.length === 0) {
    const state = pending.shift()!
    const digest = JSON.stringify([state.flights, state.submitted, state.busy])
    if (visited.has(digest)) continue
    visited.add(digest)
    if (state.submitted < requests) {
      for (const key of model.grouped ? [0, 1, 2] : [0]) {
        const group = state.flights.filter((f) => f.key === key)
        const relevant = model.intended === "exhaust" ? state.flights : group
        const active = relevant.some(isHolding)
        const decision = model.guard?.onSubmit[state.busy ? "busy" : "idle"] ?? { busy: state.busy, issue: 1 }
        if (decision.issue > 1 || ((model.intended === "drop" || model.intended === "exhaust") && active && decision.issue !== 0)) {
          violations.push({
            trace: [...state.trace, `submit ${state.submitted + 1} (group ${key})`],
            message: active
              ? `A new command is issued while a prior ${model.intended === "drop" ? "same-group " : ""}execution is still active.`
              : "A single update issues more than one command.",
          })
          break
        }
        const advanced = { ...state, submitted: state.submitted + 1, busy: decision.busy }
        const next = decision.issue > 0 ? issue(advanced, model.mode, key, advanced.submitted) : advanced
        enqueue(pending, next, `submit ${advanced.submitted} (group ${key}): ${decision.issue > 0 ? next.flights.at(-1)?.status : "suppressed"}`)
      }
    }
    for (const run of state.flights) {
      if (isHolding(run)) {
        enqueue(pending, onComplete(state, model.mode, run), `${run.status === "stopping" ? "finish cleanup" : "settle"} ${run.id}`)
      }
      if (!deliverable(state, model.mode, run)) continue
      const earlierPending = state.flights.some((r) => r.key === run.key && r.id < run.id && isLive(r))
      const newerIssued = state.flights.some((r) => r.key === run.key && r.id > run.id)
      if ((model.intended === "queue" && earlierPending) || (model.intended === "switch" && (run.cutBy !== undefined || newerIssued))) {
        violations.push({
          trace: [...state.trace, `deliver result of ${run.id}`],
          message:
            model.intended === "queue"
              ? "A newer result is delivered ahead of an earlier live run in the same group."
              : "A superseded run delivers a result after a newer same-group dispatch.",
        })
        break
      }
      const decision = model.guard?.onComplete[state.busy ? "busy" : "idle"]
      if ((decision?.issue ?? 0) > 0) {
        violations.push({ trace: [...state.trace, `deliver result of ${run.id}`], message: "Completion issues a replacement outside the modeled submit policy." })
        break
      }
      const next = replace(state, run.id, "delivered")
      enqueue(pending, { ...next, busy: decision?.busy ?? state.busy }, `deliver result of ${run.id}`)
    }
  }
  return { violations, states: visited.size, maxRequests: requests }
}

export const commandKernelSource = (model: CommandModel, module: string): string | undefined => {
  if (model.intended !== "queue" && model.intended !== "switch") return undefined
  const actualMode = model.mode === "queue" ? "UIQueue" : model.mode === "switch" ? "UISwitch" : "UIConcurrent"
  const fields = model.argsKeyModel?.fields ?? model.groupFields.map((name) => ({ path: [name], encoding: "scalar" }))
  const projection = fields.flatMap((field, i) => {
    if (field.path[0] === undefined || !model.groupFields.includes(field.path[0])) return []
    return [field.encoding === "nullish" ? `if args[${i}] == 0 then 1 else args[${i}]` : `args[${i}]`]
  })
  const equal = "UserGroupKey(a) == UserGroupKey(b)"
  const desired = model.intended === "switch" ? "decision.stopPrevious && !decision.startNext" : "!decision.stopPrevious && !decision.startNext"
  return `module ${module} {
  import opened EffectCommandConcurrency
  function UserGroupKey(args: seq<int>): seq<int>
    requires |args| == ${fields.length}
  { [${projection.join(", ")}] }
  function UserDecision(a: seq<int>, b: seq<int>, prior: UIFlightStatus): UICommandDecision
    requires |a| == ${fields.length} && |b| == ${fields.length}
  {
    DecideUISubmit(${actualMode}, ${equal}, prior)
  }
  lemma UserDispatchKeepsGroupOrder(a: seq<int>, b: seq<int>, prior: UIFlightStatus)
    requires |a| == ${fields.length} && |b| == ${fields.length}
    ensures ${equal} && prior == UIRunning ==> (${desired.replaceAll("decision.", "UserDecision(a, b, prior).")})
    ensures ${equal} && prior == UIStopping ==> !UserDecision(a, b, prior).startNext
    ensures UserGroupKey(a) != UserGroupKey(b) ==> UserDecision(a, b, prior).startNext && !UserDecision(a, b, prior).stopPrevious
  {}
}`
}

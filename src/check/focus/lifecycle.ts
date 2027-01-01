import { computeDigest } from "../../receipt"
import type { FocusFinding, FocusFindingCode, FocusReport } from "./types"

export const FOCUS_BODY = "@body"
export const FOCUS_BROWSER = "@browser"

export interface FocusOverlayState {
  readonly id: string
  readonly site: string
  readonly parent?: string
  readonly mode: "modal" | "nonmodal" | "native"
  readonly browserManaged: boolean
  readonly opener: string
  readonly containsFocus: boolean
}

export interface FocusLifecycleState {
  readonly id: number
  readonly focus: string
  readonly focusLabel: string
  readonly active: readonly FocusOverlayState[]
}

export interface FocusLifecycleStep {
  readonly from: number
  readonly event: string
  readonly action: "initial" | "tab" | "shift-tab" | "escape" | "activate" | "pointer" | "request-close" | "environment"
  readonly intermediate?: readonly FocusLifecycleState[]
  readonly to?: number
  readonly reason?: string
}

export interface FocusLifecycleModel {
  readonly site: string
  readonly initial: readonly FocusLifecycleStep[]
  readonly states: readonly FocusLifecycleState[]
  readonly steps: readonly FocusLifecycleStep[]
  readonly sourceDigest: string
  readonly maxStates: number
  readonly timeoutMs: number
}

export interface FocusLifecycleEvidence {
  readonly checked: number
  readonly modalChecks: number
  readonly states: number
  readonly transitions: number
  readonly digest: string
}

export interface FocusTraceStep {
  readonly event: string
  readonly focus: string
  readonly active: readonly string[]
}

interface Predecessor {
  readonly step: FocusLifecycleStep
  readonly state: FocusLifecycleState
}

const pathTo = (visited: ReadonlyMap<number, Predecessor>, id: number): FocusTraceStep[] => {
  const path: FocusTraceStep[] = []
  for (let cur = visited.get(id); cur; cur = visited.get(cur.step.from)) {
    path.push({ event: cur.step.event, focus: cur.state.focusLabel, active: cur.state.active.map((item) => item.site) })
  }
  return path.reverse()
}

const append = <T>(map: Map<number, T[]>, id: number, item: T): void => {
  const entries = map.get(id)
  if (entries) entries.push(item)
  else map.set(id, [item])
}

const KNOWN_ACTIONS = new Set(["initial", "tab", "shift-tab", "escape", "activate", "pointer", "request-close", "environment"])

const wellFormed = (model: FocusLifecycleModel): boolean => {
  if (
    !model ||
    typeof model.site !== "string" ||
    typeof model.sourceDigest !== "string" ||
    !Number.isSafeInteger(model.maxStates) ||
    model.maxStates < 0 ||
    !Number.isFinite(model.timeoutMs) ||
    model.timeoutMs < 0
  )
    return false
  if (!Array.isArray(model.states) || !Array.isArray(model.initial) || !Array.isArray(model.steps) || model.states.length > model.maxStates) return false
  const stateShape = (state: FocusLifecycleState): boolean =>
    Boolean(state) &&
    typeof state.focus === "string" &&
    typeof state.focusLabel === "string" &&
    Array.isArray(state.active) &&
    state.active.every(
      (layer: FocusOverlayState) =>
        Boolean(layer) &&
        typeof layer.id === "string" &&
        typeof layer.site === "string" &&
        (layer.parent === undefined || typeof layer.parent === "string") &&
        typeof layer.opener === "string" &&
        typeof layer.containsFocus === "boolean" &&
        typeof layer.browserManaged === "boolean" &&
        (layer.mode === "modal" || layer.mode === "nonmodal" || layer.mode === "native")
    )
  const stepShape = (step: FocusLifecycleStep, initial: boolean): boolean =>
    Boolean(step) &&
    Number.isSafeInteger(step.from) &&
    (initial ? step.from === -1 && step.action === "initial" : step.from >= 0 && step.from < model.states.length && step.action !== "initial") &&
    KNOWN_ACTIONS.has(step.action) &&
    typeof step.event === "string" &&
    (step.to === undefined ? typeof step.reason === "string" : Number.isSafeInteger(step.to) && step.to >= 0 && step.to < model.states.length && step.reason === undefined) &&
    (step.intermediate === undefined || (Array.isArray(step.intermediate) && step.intermediate.every(stateShape)))
  return (
    model.states.every((state: FocusLifecycleState, index: number) => stateShape(state) && state.id === index) &&
    model.initial.every((step: FocusLifecycleStep) => stepShape(step, true)) &&
    model.steps.every((step: FocusLifecycleStep) => stepShape(step, false))
  )
}

const malformed = (): FocusReport => ({
  ok: false,
  inconclusive: true,
  findings: [{ severity: "inconclusive", code: "unsupported-focus-flow", nodeId: "lifecycle", message: "The focus lifecycle relation is malformed." }],
  trapSccs: [],
  unreachableNodes: [],
  focusCliffs: [],
  evidence: { checked: 0, modalChecks: 0, states: 0, transitions: 0, digest: computeDigest("malformed focus lifecycle") },
})

const activeModal = (state: FocusLifecycleState): FocusOverlayState | undefined => state.active.findLast((item) => item.mode !== "nonmodal")

const hasClosingParent = (overlay: FocusOverlayState, source: FocusLifecycleState, target: FocusLifecycleState): boolean => {
  const seen = new Set<string>()
  let parent = overlay.parent
  while (parent !== undefined && !seen.has(parent)) {
    seen.add(parent)
    const outer = source.active.find((item) => item.id === parent)
    if (!outer) return false
    if (!target.active.some((item) => item.id === parent)) return true
    parent = outer.parent
  }
  return false
}

/** Check the actual reachable open/focused configurations, including the focus after a close. */
export const checkFocusLifecycle = (model: FocusLifecycleModel): FocusReport => {
  if (!wellFormed(model)) return malformed()
  const states = new Map(model.states.map((state) => [state.id, state]))
  const outgoing = new Map<number, FocusLifecycleStep[]>()
  for (const step of model.steps) append(outgoing, step.from, step)
  const visited = new Map<number, Predecessor>()
  const work = [...model.initial]
  for (const step of work) {
    const state = step.to === undefined ? undefined : states.get(step.to)
    if (!state || visited.has(state.id)) continue
    visited.set(state.id, { step, state })
    work.push(...(outgoing.get(state.id) ?? []))
  }

  const findings: FocusFinding[] = []
  const reported = new Set<string>()
  const report = (code: FocusFindingCode, message: string, trace: readonly FocusTraceStep[], severity: FocusFinding["severity"] = "error"): void => {
    const key = severity === "inconclusive" ? message : `${code}:${trace.at(-1)?.event.startsWith("Shift+Tab") ?? false}`
    if (reported.has(key)) return
    reported.add(key)
    findings.push({ code, nodeId: model.site, severity, message, trace, path: trace.map((step) => step.focus) })
  }
  const relevant = [...visited.values()].filter(({ state }) => state.active.some((item) => item.site === model.site))
  const incomplete = work.filter((step) => step.reason !== undefined)
  for (const step of incomplete) {
    const trace = pathTo(visited, step.from)
    report("unsupported-focus-flow", step.reason!, [...trace, { event: step.event, focus: trace.at(-1)?.focus ?? "document", active: trace.at(-1)?.active ?? [] }], "inconclusive")
  }

  let checked = 0
  let modalChecks = 0
  const canClose = new Map<string, Set<number>>()
  const predecessors = new Map<string, Map<number, number[]>>()
  for (const { state } of relevant) {
    const top = activeModal(state)
    for (const overlay of state.active) {
      if (overlay.site !== model.site) continue
      if (overlay.mode === "native") {
        report(
          "unsupported-focus-flow",
          "React Native Modal screen-reader and hardware keyboard focus order and restoration depend on the native platform.",
          pathTo(visited, state.id),
          "inconclusive"
        )
      }
      if (top === overlay && overlay.mode === "modal") {
        checked++
        modalChecks++
        if (!overlay.containsFocus && !(overlay.browserManaged && state.focus === FOCUS_BROWSER)) {
          const enteredFrom = visited.get(state.id)?.step.from
          const previous = enteredFrom === undefined ? undefined : states.get(enteredFrom)?.active.find((item) => item.id === overlay.id)
          const action = visited.get(state.id)?.step.action
          if (!previous) report("invalid-initial-focus", "The dialog opened without moving focus inside.", pathTo(visited, state.id))
          else if (previous.containsFocus && action !== "tab" && action !== "shift-tab")
            report("focus-outside-modal", "Focus moved outside the active dialog.", pathTo(visited, state.id))
        }
      }
      const exits = canClose.get(overlay.id) ?? new Set<number>()
      canClose.set(overlay.id, exits)
      const reverse = predecessors.get(overlay.id) ?? new Map<number, number[]>()
      predecessors.set(overlay.id, reverse)
      for (const step of outgoing.get(state.id) ?? []) {
        const target = step.to === undefined ? undefined : states.get(step.to)
        if (!target) continue
        const next = target.active.find((item) => item.id === overlay.id)
        const trace = () => [...pathTo(visited, state.id), { event: step.event, focus: target.focusLabel, active: target.active.map((item) => item.site) }]
        if (next) {
          if (top === overlay && overlay.mode === "modal" && activeModal(target) === next && (step.action === "tab" || step.action === "shift-tab")) {
            checked++
            const transient = step.intermediate?.find(
              (frame) => activeModal(frame)?.id === overlay.id && !activeModal(frame)?.containsFocus && !(overlay.browserManaged && frame.focus === FOCUS_BROWSER)
            )
            const outside = !next.containsFocus && !(overlay.browserManaged && target.focus === FOCUS_BROWSER)
            if (overlay.containsFocus && (outside || transient)) {
              const witness =
                outside || !transient
                  ? trace()
                  : [...pathTo(visited, state.id), { event: step.event, focus: transient.focusLabel, active: transient.active.map((item) => item.site) }]
              report("focus-leaves-modal", `${step.action === "shift-tab" ? "Shift+Tab" : "Tab"} moves focus outside the active dialog.`, witness)
            }
          }
          if (step.action !== "environment" && step.action !== "pointer") {
            if (next.mode === "nonmodal" && !next.containsFocus) exits.add(state.id)
            else if (next.mode !== "modal" || next.containsFocus || (next.browserManaged && target.focus === FOCUS_BROWSER)) append(reverse, target.id, state.id)
          }
          continue
        }
        if (step.action !== "environment" && step.action !== "pointer") exits.add(state.id)
        if (overlay.mode === "native" || (overlay.mode === "nonmodal" && !overlay.containsFocus) || hasClosingParent(overlay, state, target)) continue
        checked++
        if (overlay.opener !== FOCUS_BODY && overlay.opener !== FOCUS_BROWSER && target.focus !== overlay.opener) {
          report("invalid-return-target", "Closing the dialog does not restore focus to the element that opened it.", trace())
        } else if (target.focus === FOCUS_BODY || target.focus === FOCUS_BROWSER) {
          report("missing-return-target", "Closing the dialog drops focus to the document instead of a usable return target.", trace())
        }
      }
    }
  }
  for (const [id, exits] of canClose) {
    for (const state of exits) for (const previous of predecessors.get(id)?.get(state) ?? []) exits.add(previous)
  }
  // An unknown reachable edge could dismiss the dialog. Require a complete model to refute liveness.
  if (incomplete.length === 0) {
    for (const { state } of relevant) {
      const modal = activeModal(state)
      const candidates = state.active.filter((item) => item.site === model.site && (item === modal || (item.mode === "nonmodal" && item.containsFocus)))
      for (const overlay of candidates) {
        if (overlay.mode !== "native" && !overlay.containsFocus && !(overlay.browserManaged && state.focus === FOCUS_BROWSER)) continue
        checked++
        if (canClose.get(overlay.id)?.has(state.id)) continue
        report(
          "focus-trap",
          overlay.mode === "native"
            ? "No Android Back or modeled control closes this reachable React Native Modal state."
            : "No standard keyboard dismissal path is available from this reachable dialog state.",
          pathTo(visited, state.id)
        )
        if (overlay.mode === "modal" && overlay.opener === FOCUS_BODY) {
          report("missing-return-target", "No focusable opener or dismissal path to a usable return target is reachable.", pathTo(visited, state.id))
        }
      }
    }
  }
  const evidence: FocusLifecycleEvidence = {
    checked,
    modalChecks,
    states: visited.size,
    transitions: work.length,
    digest: computeDigest(JSON.stringify(model)),
  }
  return { ok: findings.length === 0, inconclusive: findings.some((f) => f.severity === "inconclusive"), trapSccs: [], unreachableNodes: [], focusCliffs: [], findings, evidence }
}

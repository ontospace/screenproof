// lemmascript-exempt(io-adapter): Effect 3.x and Effect 4.2 (effect/ui) structural adapter with component extraction, TEA/TaggedEnum verification, and headless TestHostBridge.
import type { RuleDiagnostic } from "../kernel/types"
import { computeDigest, mintEngineReceipt } from "../receipt"
import type { EngineReceipt } from "../receipt"
import { verifyStatechart } from "../statechart/verify"
import type { Statechart, StatechartReport, Transition } from "../statechart/types"
import type { SurfaceControlBox, SurfaceDriver, SurfaceGeometrySnapshot, UiFrameworkAdapter } from "../surface"

export { verifyEffectUi } from "./ui-verifier"
export type {
  EffectCommandConcurrency,
  EffectCommandSpec,
  EffectLayerSpec,
  EffectQuerySpec,
  EffectRetrySpec,
  EffectSchemaSpec,
  EffectStreamSpec,
  EffectStreamState,
  EffectSubscriptionSpec,
  EffectUiReport,
  EffectUiSpec,
  RetrySchedule,
} from "./ui-verifier"

/** Structural representation of a `Data.TaggedEnum` / Effect 4 tagged state or message union. */
export interface EffectTaggedVariant {
  readonly _tag: string
  readonly isTerminal?: boolean
  readonly isError?: boolean
  readonly isRecoveryTarget?: boolean
}

/** Structural transition entry for TEA / `Match.tags` audit. */
export interface EffectMachineTransition {
  readonly from: string
  readonly on: string
  readonly to: string
  readonly isRecovery?: boolean
  readonly actionKey?: string
}

/** Structural specification of an Effect 3.x or 4.x TEA state machine. */
export interface EffectMachineSpec {
  readonly id: string
  readonly effectMajor?: "3" | "4" | "auto"
  readonly initial: string
  readonly stateVariants: readonly EffectTaggedVariant[]
  readonly messageVariants: readonly string[]
  readonly handledMessages: readonly string[]
  readonly transitions: readonly EffectMachineTransition[]
  readonly commandErrorTags?: readonly string[]
  readonly handledCommandErrorTags?: readonly string[]
  readonly expectedActions?: readonly string[]
}

/** Verification report returned by `verifyEffectMachine`. */
export interface EffectMachineReport {
  readonly ok: boolean
  readonly effectMajor: "3" | "4" | "auto"
  readonly statechart: Statechart
  readonly statechartReport: StatechartReport
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly receipt?: EngineReceipt
}

/**
 * Audit an Effect 3.x or 4.x TEA machine with `TaggedEnum` state/message exhaustiveness,
 * `Command` error-channel handling, and full Harel statechart verification.
 */
export const verifyEffectMachine = (spec: EffectMachineSpec): EffectMachineReport => {
  const diagnostics: RuleDiagnostic[] = []
  const handledMsgs = new Set(spec.handledMessages)
  const handledErrs = new Set(spec.handledCommandErrorTags ?? [])

  for (const msg of spec.messageVariants) {
    if (!handledMsgs.has(msg)) {
      diagnostics.push({
        ruleId: "screenproof/effect-tagged-enum-unhandled-msg",
        severity: "error",
        location: `${spec.id}:${msg}`,
        message: `TaggedEnum message variant "${msg}" has no transition handler.`,
        proofLevel: "model-checked",
      })
    }
  }

  for (const errTag of spec.commandErrorTags ?? []) {
    if (!handledErrs.has(errTag)) {
      diagnostics.push({
        ruleId: "screenproof/effect-command-error-unhandled",
        severity: "error",
        location: `${spec.id}:${errTag}`,
        message: `Command error tag "${errTag}" is unhandled in machine "${spec.id}".`,
        proofLevel: "model-checked",
      })
    }
  }

  const transitions: Transition[] = spec.transitions.map((t, idx) => ({
    id: `${t.from}_${t.on}_${idx}`,
    from: t.from,
    to: t.to,
    event: t.on,
    kind: t.isRecovery === true ? "recovery" : "normal",
    ...(t.actionKey !== undefined ? { actionKey: t.actionKey } : {}),
  }))

  const errorStates = spec.stateVariants.filter((v) => v.isError === true).map((v) => v._tag)
  const statechart: Statechart = {
    id: spec.id,
    initial: spec.initial,
    nodes: spec.stateVariants.map((v) => ({
      id: v._tag,
      kind: "atomic" as const,
      ...(v.isTerminal === true ? { isTerminal: true } : {}),
      ...(v.isRecoveryTarget === true ? { isRecoveryTarget: true } : {}),
    })),
    transitions,
    errorStates,
    ...(spec.expectedActions !== undefined ? { expectedActions: spec.expectedActions } : {}),
  }

  const statechartReport = verifyStatechart(statechart)
  for (const f of statechartReport.findings) {
    diagnostics.push({
      ruleId: `screenproof/effect-statechart-${f.code}`,
      severity: f.severity === "warning" ? "warn" : "error",
      location: `${spec.id}:${f.nodeId}`,
      message: f.message,
      proofLevel: "model-checked",
    })
  }

  const ok = diagnostics.every((d) => d.severity !== "error")
  const assertionCount = spec.stateVariants.length + spec.messageVariants.length + (spec.commandErrorTags?.length ?? 0) + transitions.length
  const receipt =
    ok && assertionCount > 0
      ? mintEngineReceipt({
          ruleId: "screenproof/effect-machine",
          engine: "model-checker",
          status: "verified",
          queryDigest: computeDigest(`effect-machine:${spec.id}:${assertionCount}`),
          assertionCount,
        })
      : undefined

  return {
    ok,
    effectMajor: spec.effectMajor ?? "auto",
    statechart,
    statechartReport,
    diagnostics,
    ...(receipt !== undefined ? { receipt } : {}),
  }
}

/** Structural descriptor for an Effect 4.2 `effect/ui` component. */
export interface EffectUiComponentDescriptor {
  readonly id: string
  readonly initial: string
  readonly states: readonly EffectTaggedVariant[]
  readonly transitions: readonly EffectMachineTransition[]
  readonly expectedActions?: readonly string[]
  readonly createDriver?: () => Promise<SurfaceDriver>
}

/** Convert an Effect 4.2 `effect/ui` component descriptor into a `UiFrameworkAdapter`. */
export const fromEffectUiComponent = (component: EffectUiComponentDescriptor): UiFrameworkAdapter => {
  const chart: Statechart = {
    id: component.id,
    initial: component.initial,
    nodes: component.states.map((s) => ({
      id: s._tag,
      kind: "atomic" as const,
      ...(s.isTerminal === true ? { isTerminal: true } : {}),
      ...(s.isRecoveryTarget === true ? { isRecoveryTarget: true } : {}),
    })),
    transitions: component.transitions.map((t, idx) => ({
      id: `${t.from}_${t.on}_${idx}`,
      from: t.from,
      to: t.to,
      event: t.on,
      kind: t.isRecovery === true ? "recovery" : "normal",
      ...(t.actionKey !== undefined ? { actionKey: t.actionKey } : {}),
    })),
    errorStates: component.states.filter((s) => s.isError === true).map((s) => s._tag),
    ...(component.expectedActions !== undefined ? { expectedActions: component.expectedActions } : {}),
  }

  return {
    framework: "effect-ui",
    extractStatechart: async () => chart,
    ...(component.createDriver !== undefined ? { createDriver: component.createDriver } : {}),
  }
}

/** Recorded interaction emitted by `createTestHostBridge`. */
export interface TestHostEvent {
  readonly kind: "action" | "text" | "clock" | "reset"
  readonly target?: string
  readonly value?: string
  readonly ms?: number
  readonly atMs: number
}

/** Options configuring a deterministic headless `TestHostBridge`. */
export interface TestHostBridgeOptions<S> {
  readonly name?: string
  readonly initialState: S
  readonly viewportWidth?: number
  readonly viewportHeight?: number
  readonly getControls: (state: S) => readonly SurfaceControlBox[]
  readonly onAction: (state: S, actionKey: string) => S
  readonly onText?: (state: S, controlId: string, value: string) => S
  readonly onClock?: (state: S, elapsedMs: number) => S
}

/** Headless deterministic `SurfaceDriver` bridge for Effect UI verification. */
export interface TestHostBridge<S> extends SurfaceDriver {
  readonly getState: () => S
  readonly getNowMs: () => number
  readonly getEvents: () => readonly TestHostEvent[]
}

/** Create a deterministic headless `TestHostBridge` implementing `SurfaceDriver`. */
export const createTestHostBridge = <S>(options: TestHostBridgeOptions<S>): TestHostBridge<S> => {
  const viewportWidth = options.viewportWidth ?? 1280
  const viewportHeight = options.viewportHeight ?? 720
  let state = options.initialState
  let nowMs = 0
  const events: TestHostEvent[] = []

  const snapshotGeometry = async (): Promise<SurfaceGeometrySnapshot> => ({
    platform: "web",
    viewportWidth,
    viewportHeight,
    scrollWidth: viewportWidth,
    clientWidth: viewportWidth,
    controls: options.getControls(state),
  })

  return {
    name: options.name ?? "effect-test-host",
    engine: "headless",
    getState: () => state,
    getNowMs: () => nowMs,
    getEvents: () => [...events],
    snapshotGeometry,
    listControls: async () =>
      options
        .getControls(state)
        .filter((c) => !c.disabled)
        .map((c) => c.id),
    invokeAction: async (actionKey) => {
      state = options.onAction(state, actionKey)
      events.push({ kind: "action", target: actionKey, atMs: nowMs })
    },
    enterText: async (controlId, value) => {
      if (options.onText !== undefined) state = options.onText(state, controlId, value)
      events.push({ kind: "text", target: controlId, value, atMs: nowMs })
    },
    advanceClock: async (ms) => {
      const delta = Math.max(0, Math.trunc(ms))
      nowMs += delta
      if (options.onClock !== undefined) state = options.onClock(state, nowMs)
      events.push({ kind: "clock", ms: delta, atMs: nowMs })
    },
    reset: async () => {
      state = options.initialState
      nowMs = 0
      events.length = 0
      events.push({ kind: "reset", atMs: 0 })
    },
  }
}

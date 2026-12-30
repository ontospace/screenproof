// lemmascript-exempt(io-adapter): Prototype module kept or replaced in Waves 2-5.
import { nextSequence, shouldAcceptLogEntry } from "./machine-rules"

/** Return type produced by a pure UI machine `update` transition. */
export interface TransitionResult<S, E = never> {
  readonly state: S
  readonly effects?: readonly E[]
}

/** Flat named-export contract compatible with LemmaScript extraction. */
export interface UiMachineModule<S, M, E = never> {
  readonly init: () => S
  readonly update: (state: S, msg: M) => TransitionResult<S, E>
  readonly invariant?: (state: S) => boolean
}

/** One recorded entry in the bounded typed message log. */
export interface MessageLogEntry<S, M, E = never> {
  readonly seq: number
  readonly message: M
  readonly prevState: S
  readonly nextState: S
  readonly effects: readonly E[]
  readonly invariantOk: boolean
}

/** Error thrown when Level C runtime monitoring detects a broken invariant. */
export class InvariantViolationError<S = unknown, M = unknown> extends Error {
  readonly state: S
  readonly messageValue: M | undefined
  constructor(message: string, state: S, messageValue?: M) {
    super(message)
    this.name = "InvariantViolationError"
    this.state = state
    this.messageValue = messageValue
  }
}

/** Options configuring `bindUiMachine`. */
export interface BindUiMachineOptions<S, M, E = never> {
  /** Maximum entries retained in the typed message log (default `200`). */
  readonly maxLogEntries?: number
  /** Enable Level C runtime invariant monitoring (default `true` when `invariant` exists). */
  readonly monitor?: boolean
  /** Throw `InvariantViolationError` when a live transition breaks `invariant`. */
  readonly throwOnViolation?: boolean
  /** Callback invoked when a live transition breaks `invariant`. */
  readonly onInvariantViolation?: (state: S, msg: M | undefined) => void
  /** Optional effect handler invoked synchronously after state commits. */
  readonly onEffect?: (effect: E) => void
}

/** Bound runtime controller wrapping a pure `UiMachineModule`. */
export interface BoundUiMachine<S, M, E = never> {
  readonly getState: () => S
  readonly dispatch: (msg: M) => TransitionResult<S, E>
  readonly subscribe: (listener: () => void) => () => void
  readonly getLog: () => readonly MessageLogEntry<S, M, E>[]
  readonly reset: () => S
}

const checkInvariant = <S, M, E>(
  mod: UiMachineModule<S, M, E>,
  state: S,
  msg: M | undefined,
  options: BindUiMachineOptions<S, M, E>
): boolean => {
  if (options.monitor === false || mod.invariant === undefined) return true
  const ok = mod.invariant(state)
  if (!ok) {
    options.onInvariantViolation?.(state, msg)
    if (options.throwOnViolation === true) {
      const detail = msg === undefined ? "initial state" : "state transition"
      throw new InvariantViolationError(`UI machine invariant violated on ${detail}.`, state, msg)
    }
  }
  return ok
}

/** Bind a flat-export pure UI machine module to a stateful runtime controller with typed logging and Level C monitoring. */
export const bindUiMachine = <S, M, E = never>(
  mod: UiMachineModule<S, M, E>,
  options: BindUiMachineOptions<S, M, E> = {}
): BoundUiMachine<S, M, E> => {
  const maxEntries = options.maxLogEntries ?? 200
  let current = mod.init()
  checkInvariant(mod, current, undefined, options)
  let seq = 0
  const log: MessageLogEntry<S, M, E>[] = []
  const listeners = new Set<() => void>()

  const notify = (): void => {
    for (const listener of listeners) listener()
  }

  const recordLog = (entry: MessageLogEntry<S, M, E>): void => {
    if (maxEntries <= 0) return
    if (!shouldAcceptLogEntry(maxEntries, log.length)) {
      log.shift()
    }
    log.push(entry)
  }

  const dispatch = (msg: M): TransitionResult<S, E> => {
    const prevState = current
    const result = mod.update(prevState, msg)
    const effects = result.effects ?? []
    const invariantOk = checkInvariant(mod, result.state, msg, options)
    current = result.state
    seq = nextSequence(seq)
    recordLog({ seq, message: msg, prevState, nextState: current, effects, invariantOk })
    notify()
    if (options.onEffect !== undefined) {
      for (const eff of effects) options.onEffect(eff)
    }
    return result
  }

  const reset = (): S => {
    current = mod.init()
    checkInvariant(mod, current, undefined, options)
    log.length = 0
    seq = 0
    notify()
    return current
  }

  return {
    getState: () => current,
    dispatch,
    subscribe: (listener) => {
      listeners.add(listener)
      return () => {
        listeners.delete(listener)
      }
    },
    getLog: () => [...log],
    reset,
  }
}

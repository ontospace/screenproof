// lemmascript-exempt(io-adapter): Runtime certifying-algorithm wrapper and optional BroadcastChannel cross-tab sync helper.

/** Error thrown when a certifying `checkResult(input, output)` predicate rejects an output. */
export class CertifyingCheckError<I = unknown, O = unknown> extends Error {
  readonly input: I
  readonly output: O
  constructor(message: string, input: I, output: O) {
    super(message)
    this.name = "CertifyingCheckError"
    this.input = input
    this.output = output
  }
}

/**
 * Wrap any computation (including solver-hard or ML/nonlinear logic) with a
 * certifying output checker. Throws `CertifyingCheckError` if `checkResult` fails.
 */
export const withCertifyingCheck = <I, O>(
  compute: (input: I) => O,
  checkResult: (input: I, output: O) => boolean,
  label = "computation"
): ((input: I) => O) => {
  return (input: I): O => {
    const output = compute(input)
    if (!checkResult(input, output)) {
      throw new CertifyingCheckError(`Certifying check rejected output for ${label}.`, input, output)
    }
    return output
  }
}

/** Lightweight cross-tab synchronization handle using `BroadcastChannel` when available. */
export interface CrossTabSync<M> {
  readonly supported: boolean
  readonly post: (message: M) => void
  readonly close: () => void
}

/** Create a browser-safe cross-tab sync channel (no-op fallback when `BroadcastChannel` is unavailable). */
export const createCrossTabSync = <M>(channelName: string, onMessage: (message: M) => void): CrossTabSync<M> => {
  if (typeof BroadcastChannel === "undefined") {
    return {
      supported: false,
      post: () => {},
      close: () => {},
    }
  }
  const channel = new BroadcastChannel(channelName)
  channel.addEventListener("message", (event: MessageEvent<M>) => {
    onMessage(event.data)
  })
  return {
    supported: true,
    post: (message: M) => {
      channel.postMessage(message)
    },
    close: () => {
      channel.close()
    },
  }
}

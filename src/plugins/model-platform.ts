import { arrayOf, bool, enumOf, model, num, object, str, strings, variant, type Check, type Schema } from "./model-schema"

const postmessage = model({
  "outbound?": arrayOf(
    object({
      location: str,
      targetOrigin: str,
      "payloadClassification?": enumOf("public", "internal", "secret"),
      "validatedOrigin?": bool,
      "isWorker?": bool,
      "argCount?": num,
    })
  ),
  "iframes?": arrayOf(object({ id: str, trustedOrigin: bool, "sandbox?": strings })),
})
const state = enumOf("idle", "connecting", "open", "streaming", "reconnecting", "aborted", "closed", "error")
const stream = model({
  initial: state,
  maxReconnectAttempts: num,
  "isReverseProxy?": bool,
  transitions: arrayOf(
    object({
      from: state,
      to: state,
      event: enumOf("connect", "open", "chunk", "abort", "error", "reconnect", "close"),
      "cancelsReader?": bool,
      "clearsTimer?": bool,
      "checksEpoch?": bool,
    })
  ),
})
const lenses = model({ get: arrayOf(str, 1), sources: arrayOf(object({}), 1), views: arrayOf(object({}), 1) })
const noCallback: Check = (_, at) => at + " requires the typed library API for executable callbacks"
const sanitizer = model({
  name: str,
  kind: enumOf("escaper", "normalizer", "allowlist-stripper"),
  rules: arrayOf(object({ from: str, to: str })),
  "forbiddenOutputChars?": strings,
  "forbiddenSubstrings?": strings,
  "allowedOutputChars?": strings,
  "forbiddenPatterns?": arrayOf(noCallback),
  "testInputs?": strings,
  "caseInsensitive?": bool,
})
const signals = model({
  scheduler: enumOf("push-naive", "topological-epoch", "push-pull-epoch"),
  nodes: arrayOf(
    variant(
      {
        source: {},
        computed: { deps: strings, "dynamicDeps?": strings, "compute?": noCallback },
        effect: { deps: strings, "dynamicDeps?": strings },
      },
      { id: str }
    ),
    1
  ),
  "invariants?": arrayOf(noCallback),
  "updates?": arrayOf(object({ name: str, batched: bool, writes: arrayOf(object({ signalId: str, value: () => undefined }), 1) })),
})
const operation: Check = (input, at) =>
  Array.isArray(input) && input.length === 3 && !num(input[0], at) && !enumOf("add", "sub", "mul")(input[1], at) && !num(input[2], at)
    ? undefined
    : at + " must be a [number, operation, number] tuple"
const algebra = model({
  "currency?": arrayOf(object({ name: str, values: arrayOf(num), "pairs?": arrayOf(operation) })),
  "undoRedo?": arrayOf(noCallback),
  "optimistic?": arrayOf(noCallback),
  "collections?": arrayOf(noCallback),
  "validationSchemas?": arrayOf(noCallback),
  "crdts?": arrayOf(noCallback),
})

export const platformSchemas: Readonly<Record<string, Schema>> = { postmessage, stream, lenses, sanitizer, signals, algebra }

import { filterAsync, flatMapAsync, mapAsync, someAsync } from "../../../lang/ts/async"
import type { FunctionLikeDeclaration, Node, SourceFile } from "../../../lang/ts"
import type { EngineReceipt, ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../ast-utils"
import type { ConcurrencySmtOptions } from "./interleaving-z3"
import { certify, emptyEvidence, exploreSchedules, incomplete, observedLevel, type Actor, type ModelFinding, type Observation } from "./model-check"
import { abortError, isTransport, network, parameter, ResponseValue, Signal } from "./network"
import { runtime } from "./runtime"
import { ApiValue, FunctionValue, JsThrow, ObjectValue, PromiseValue, runtimeHeap, UNMODELED, type RuntimeHooks, type Value } from "./runtime-values"
import { isBody, ownNodes, sourceModel, type SourceModel } from "./source"

export type PromiseGraphFindingCode = "stale-response-overwrite" | "premature-finally-loading" | "unhandled-abort-error" | "abortsignal-not-threaded"
export type PromiseGraphFinding = ModelFinding<PromiseGraphFindingCode>

export interface PromiseGraphOptions extends ConcurrencySmtOptions {
  readonly fileName?: string
  readonly sourceFile?: SourceFile
}
export interface PromiseGraphReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly exploredInterleavings: number
  readonly findings: readonly PromiseGraphFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Async invocation bound",
    reason: "The model explores two calls, the represented network outcomes, and one abort per externally controlled signal. Response bodies are distinct representative values.",
    mitigation: "Use runtime coverage for application-specific data, callback APIs and larger overlap bounds.",
  },
  {
    surface: "Framework state bindings",
    reason: "React hook setters use declaration identity. In standalone fragments, an unresolved conventional setX state setter is treated as a UI state binding.",
    mitigation: "Verify code with its local hook bindings and network wrappers present.",
  },
]

const OBLIGATIONS: Record<PromiseGraphFindingCode, string> = {
  "stale-response-overwrite": "An older completion cannot replace newer data written to the same state binding",
  "premature-finally-loading": "A finally block cannot clear loading while a peer request remains in flight",
  "unhandled-abort-error": "An aborted request cannot publish application error state or escape unhandled",
  "abortsignal-not-threaded": "A request in a cancellation scope forwards that scope's AbortSignal",
}
const MESSAGES: Record<PromiseGraphFindingCode, string> = {
  "stale-response-overwrite": "An older response replaces a newer value on the same state binding.",
  "premature-finally-loading": "A finally block clears loading while another invocation is pending.",
  "unhandled-abort-error": "An aborted request publishes application error state or escapes the handler.",
  "abortsignal-not-threaded": "A network call does not forward the active AbortSignal to the transport.",
}

const SINK_EXCLUSIONS =
  /^(?:setTimeout|setInterval|setImmediate|setItem|setAttribute|setHeader|setProperty|set(?:Uint|Int|Float|Big|UTC)|set.*(?:Async|Telemetry|Context|SelectionRange))/
const conventionalSetter = (name: string): boolean => /^set[A-Z]\w*$/.test(name) && !SINK_EXCLUSIONS.test(name)
const setter = (name: string): boolean => name.startsWith("ReactState:") || conventionalSetter(name) || name.endsWith(".setState")
const stateLoading = (name: string, args: readonly Value[]): boolean =>
  name.startsWith("ReactState:") ? typeof args[0] === "boolean" : /^set(?:Is)?(?:Loading|Busy|Pending|Searching|Fetching|Submitting|Saving)$/.test(name)
const stateError = (name: string): boolean => /^set(?:Err|Error|Failure|ErrorMsg|ErrorMessage)$/.test(name)

const insideFinally = function (model: SourceModel, node: Node): boolean {
  let child = node
  let parent = node.parent
  while (parent && !isBody(model.ts, parent)) {
    if (model.ts.isTryStatement(parent) && parent.finallyBlock === child) return true
    child = parent
    parent = parent.parent
  }
  if (parent && isBody(model.ts, parent) && model.ts.isCallExpression(parent.parent) && model.ts.isPropertyAccessExpression(parent.parent.expression)) {
    return parent.parent.expression.name.text === "finally" && parent.parent.arguments[0] === parent
  }
  return false
}

const zustandSetter = async function (model: SourceModel, fn: FunctionLikeDeclaration): Promise<string | undefined> {
  const { ts } = model
  for (const call of model.calls) {
    if ((await model.api(call.expression)) !== "zustand.create") continue
    const factory = await model.fn(call.arguments[0])
    if (!factory || fn.pos <= factory.pos || fn.end > factory.end) continue
    const setter = factory.parameters[0]?.name
    if (setter && ts.isIdentifier(setter)) return await model.key(setter)
  }
  return undefined
}

const candidateCodes = async function (model: SourceModel, fn: FunctionLikeDeclaration): Promise<PromiseGraphFindingCode[]> {
  const { ts } = model
  const ops = await ownNodes(model, fn)
  const calls = ops.filter(ts.isCallExpression)
  const chains = calls.filter((call) => ts.isPropertyAccessExpression(call.expression) && ["then", "catch", "finally"].includes(call.expression.name.text))
  if (!ops.some(ts.isAwaitExpression) && chains.length === 0) return []
  for (const chain of chains)
    for (const arg of chain.arguments) {
      const cb = await model.fn(arg)
      if (cb) calls.push(...(await ownNodes(model, cb)).filter(ts.isCallExpression))
    }
  const names = await flatMapAsync(calls, async (call) => {
    const api = await model.api(call.expression)
    if (api !== undefined) return [api]
    const callee = await model.expression(call.expression)
    if (ts.isIdentifier(callee)) return [callee.text]
    if (ts.isPropertyAccessExpression(callee)) return [callee.name.text]
    return []
  })
  const localCall = await someAsync(calls, async (call) => (await model.fn(call.expression)) !== undefined)
  const writes = await someAsync(calls, async (call) => {
    const sym = await model.program.symbolOf(await model.expression(call.expression))
    return sym?.declarations?.some((d) => ts.isBindingElement(d) && ts.isArrayBindingPattern(d.parent)) ?? false
  })
  const knownSetter = names.some(setter) || writes || localCall || (await zustandSetter(model, fn)) !== undefined
  const hasCancellation =
    fn.parameters.some((p) => p.type?.getText() === "AbortSignal") ||
    (await someAsync(model.nodes, async (n) => ts.isNewExpression(n) && (await model.api(n.expression)) === "AbortController"))
  const codes: PromiseGraphFindingCode[] = []
  if (knownSetter || ops.some((n) => ts.isBinaryExpression(n) && ts.isPropertyAccessExpression(n.left) && n.left.name.text === "current")) codes.push("stale-response-overwrite")
  if (knownSetter && (ops.some((op) => ts.isTryStatement(op) && op.finallyBlock) || chains.some((call) => call.expression.getText().endsWith(".finally"))))
    codes.push("premature-finally-loading")
  if (hasCancellation && (localCall || names.some(isTransport))) {
    if (knownSetter || fn.parameters.some((p) => p.type?.getText() === "AbortSignal")) codes.push("unhandled-abort-error")
    codes.push("abortsignal-not-threaded")
  }
  return codes
}

interface Invocation {
  readonly signals: Set<Signal>
  readonly loading: Set<string>
  pending: boolean
  resumed: boolean
  aborted: boolean
}

const invocation = (): Invocation => ({ signals: new Set(), loading: new Set(), pending: false, resumed: false, aborted: false })

const scenario = async function (model: SourceModel, fn: FunctionLikeDeclaration, booleans: ReadonlyMap<number, readonly [boolean, boolean]>) {
  const heap = runtimeHeap()
  const observations: Observation[] = []
  const runs = [invocation(), invocation()] as const
  const latest = new Map<string, { actor: number; value: Value }>()
  const storeBinding = await zustandSetter(model, fn)
  const shared = new Map<number, ObjectValue>()
  const report = (code: PromiseGraphFindingCode, node: Node, actual: number, detail: string): void => {
    observations.push({ code, line: model.line(node), actual, limit: 0, message: MESSAGES[code], detail })
  }
  const actors: Actor[] = runs.map((run, index) => {
    const peer = runs[index === 0 ? 1 : 0]
    const net = network({
      allowRejection: true,
      onController: (controller) => {
        run.signals.add(controller.signal)
      },
      onRequest: (request) => {
        run.pending = true
        if (run.signals.size > 0) {
          const external = [...run.signals].find((signal) => signal.externallyControlled)
          const matches = request.signal !== undefined && (external ? request.signal === external : run.signals.has(request.signal))
          report(
            "abortsignal-not-threaded",
            request.node,
            Number(!matches),
            `${request.api} ${matches ? "receives the active AbortSignal" : "does not receive the active AbortSignal"}.`
          )
        }
      },
      onFailure: (reason) => {
        if (reason instanceof Object && "properties" in reason && reason.properties instanceof Map) run.aborted = reason.properties.get("name") === "AbortError"
      },
    })
    const sink = (name: string, value: Value, node: Node): void => {
      if (stateLoading(name, [value])) {
        if (value === true) run.loading.add(name)
        if (value === false && run.loading.has(name) && insideFinally(model, node)) {
          report("premature-finally-loading", node, Number(peer.pending && peer.loading.has(name)), `${name} clears the busy state while checking the peer's in-flight request.`)
        }
        return
      }
      if (run.aborted) {
        report("unhandled-abort-error", node, 1, `${name} writes UI state following AbortError.`)
        return
      }
      if (!run.resumed || stateError(name)) return
      const prev = latest.get(name)
      const overwritten = prev !== undefined && prev.actor > index && prev.value !== value
      report("stale-response-overwrite", node, Number(overwritten), `Request #${index + 1} writes ${name}${overwritten ? ` after request #${prev.actor + 1}` : ""}.`)
      latest.set(name, { actor: index, value })
    }
    const contextHooks: RuntimeHooks = {
      ...net,
      binding(_node, key) {
        return storeBinding === key ? new ApiValue("Zustand.setState") : UNMODELED
      },
      read(recv, key, node, ctx) {
        if (recv instanceof ObjectValue && recv.type === "ExternalStore" && key === "setState") return new ApiValue(`ExternalStore:${recv.properties.get("index")}.setState`, recv)
        return net.read?.(recv, key, node, ctx) ?? UNMODELED
      },
      write(recv, key, value, node) {
        if (recv instanceof ObjectValue && key === "current" && (value instanceof ResponseValue || (value instanceof ObjectValue && value.type === "Response payload"))) {
          sink(`Ref:${recv.properties.get("index") ?? node.getText()}`, value, node)
        }
      },
      call(api, args, node, ctx) {
        if (setter(api.name)) {
          sink(api.name, args[0], node)
          return undefined
        }
        if (api.name === "queryClient.cancelQueries")
          return new PromiseValue({
            kind: "microtask",
            label: "query cancellation",
            resume: () => [{ label: "query cancellation completes", value: undefined }],
          })
        return net.call(api, args, node, ctx)
      },
      await() {
        run.resumed = true
      },
    }
    const ctx = runtime(model, heap, contextHooks, index)
    const args = fn.parameters.map((p, i) => {
      if (model.ts.isIdentifier(p.name) && conventionalSetter(p.name.text) && p.type && model.ts.isFunctionTypeNode(p.type)) return new ApiValue(p.name.text)
      if (p.type && model.ts.isTypeLiteralNode(p.type)) {
        const properties = new Set(p.type.members.map((member) => member.name?.getText()))
        const kind = properties.has("setState") ? "ExternalStore" : properties.has("current") ? "ExternalRef" : undefined
        if (kind !== undefined) {
          const target = shared.get(i) ?? new ObjectValue(kind, { index: i })
          shared.set(i, target)
          return target
        }
      }
      const value = booleans.get(i)?.[index] ?? parameter(p, i, index)
      if (value instanceof Signal) run.signals.add(value)
      return value
    })
    return {
      name: `Request #${index + 1} starts${booleans.size ? ` (${[...booleans].map(([param, pair]) => `${fn.parameters[param]!.name.getText()}=${pair[index]}`).join(", ")})` : ""}`,
      initiallyEnabled: () => index === 0 || runs[0].pending || runs[0].resumed,
      async *run() {
        try {
          const result = yield* ctx.invoke(new FunctionValue(fn, ctx.ambientScope(fn)), args, fn)
          if (result instanceof PromiseValue) yield* ctx.wait(result, fn)
          if (run.aborted) report("unhandled-abort-error", fn, 0, "The aborted request exits without publishing UI error state.")
        } catch (error) {
          if (!(error instanceof JsThrow)) throw error
          if (run.aborted) report("unhandled-abort-error", fn, 1, "The aborted request rejects without a handler.")
        } finally {
          run.pending = false
        }
      },
    }
  })
  for (const [index, run] of runs.entries()) {
    const externalSignal = [...run.signals].find((signal) => signal.externallyControlled)
    if (externalSignal)
      actors.push({
        name: `Caller aborts request #${index + 1}`,
        initiallyEnabled: () => run.pending,
        run() {
          externalSignal.abort(abortError())
        },
      })
  }
  return { actors, observations }
}

export const verifyPromiseGraph = async function (source: string, opts: PromiseGraphOptions = {}, shared?: SourceModel): Promise<PromiseGraphReport> {
  const fileName = opts.fileName ?? "async.tsx"
  const text = opts.sourceFile?.text ?? source
  const evidence = emptyEvidence<PromiseGraphFindingCode>()
  const ts = shared?.ts ?? (await loadTypeScript())
  if (!ts) for (const code of Object.keys(OBLIGATIONS) as PromiseGraphFindingCode[]) incomplete(evidence, fileName, code, 1, "TypeScript compiler is unavailable.")
  if (ts) {
    const model = shared ?? (await sourceModel(ts, fileName, text))
    for (const fn of await filterAsync(model.functions, async (node) => await model.reachable(node))) {
      const codes = await candidateCodes(model, fn)
      if (codes.length === 0) continue
      const booleanParameters = fn.parameters.map((p, i) => (p.type?.kind === ts.SyntaxKind.BooleanKeyword ? i : -1)).filter((i) => i !== -1)
      const inputs =
        booleanParameters.length <= 2
          ? booleanParameters.reduce<ReadonlyMap<number, readonly [boolean, boolean]>[]>(
              (previous, name) =>
                previous.flatMap((values) => [false, true].flatMap((first) => [false, true].map((second) => new Map([...values, [name, [first, second] as const]])))),
              [new Map<number, readonly [boolean, boolean]>()]
            )
          : [new Map<number, readonly [boolean, boolean]>()]
      const runs = await mapAsync(inputs, async (input) => await exploreSchedules(async () => await scenario(model, fn, input), opts.signal))
      const run = {
        explored: runs.reduce((count, item) => count + item.explored, 0),
        snapshots: runs.flatMap((item) => item.snapshots).sort((a, b) => a.trace.length - b.trace.length),
        issues: [...new Set(runs.flatMap((item) => item.issues))],
      }
      evidence.explored += run.explored
      for (const code of codes) {
        certify(
          evidence,
          run,
          { code, line: model.line(fn), property: OBLIGATIONS[code], bound: "Two invocations and the represented transport outcomes" },
          { fileName, source: text }
        )
      }
    }
  }
  return {
    ok: evidence.findings.length === 0 && evidence.incomplete.length === 0,
    proofLevel: observedLevel(evidence),
    exploredInterleavings: evidence.explored,
    findings: evidence.findings,
    incomplete: evidence.incomplete,
    proved: evidence.proved,
    receipts: evidence.receipts,
    trustBoundary: TRUST_BOUNDARY,
  }
}

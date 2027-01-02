import { filterAsync, flatMapAsync, someAsync } from "../../../lang/ts/async"
import type { FunctionLikeDeclaration, Node, SourceFile, Symbol as TsSymbol } from "../../../lang/ts"
import type { EngineReceipt, ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../ast-utils"
import type { ConcurrencySmtOptions } from "./interleaving-z3"
import { certify, emptyEvidence, exploreSchedules, incomplete, observedLevel, type Actor, type ModelFinding, type Observation } from "./model-check"
import { abortError, isTransport, network, parameter, ResponseValue, Signal } from "./network"
import { runtime } from "./runtime"
import {
  ApiValue,
  createDetachedQueue,
  EXPLICIT_UNDEFINED,
  FunctionValue,
  ObjectValue,
  PromiseValue,
  runtimeHeap,
  UNMODELED,
  type RuntimeHooks,
  type Value,
} from "./runtime-values"
import { isBody, ownNodes, sourceModel, type SourceModel } from "./source"
import {
  getPropDefaultValue,
  insideCatch,
  insideFinally,
  isAwaitedCall,
  isComponentPropPromiseCallback,
  isIdScopedUpdater,
  isImportedOrPropBinding,
  isOptionalPropWithoutCallback,
  isVoidExternalCall,
} from "./promise-graph-helpers"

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
    if (sym?.declarations?.some((d) => ts.isBindingElement(d) && ts.isArrayBindingPattern(d.parent))) return true
    return await someAsync(call.arguments, async (arg) => {
      const a = await model.expression(arg)
      if (ts.isIdentifier(a) && setter(a.text)) return true
      const argSym = await model.program.symbolOf(a)
      return argSym?.declarations?.some((d) => ts.isBindingElement(d) && ts.isArrayBindingPattern(d.parent)) ?? false
    })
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

const invocation = () => ({
  signals: new Set<Signal>(),
  loading: new Set<string>(),
  preRequest: new Map<string, Value>(),
  detached: createDetachedQueue(),
  pending: false,
  resumed: false,
  aborted: false,
})

const responseActorOf = (value: Value): number | undefined => {
  if (value instanceof ResponseValue) return value.origin
  if (value instanceof ObjectValue && typeof value.properties.get("actor") === "number") return value.properties.get("actor") as number
  return undefined
}

const scenario = async function (
  model: SourceModel,
  fn: FunctionLikeDeclaration,
  booleans: ReadonlyMap<number, readonly [boolean, boolean]>,
  propChoices: ReadonlyMap<string, Value> = new Map()
) {
  const heap = runtimeHeap()
  const observations: Observation[] = []
  const runs = [invocation(), invocation()] as const
  const latest = new Map<string, { actor: number; value: Value }>()
  const stateValues = new Map<string, Value>()
  const storeBinding = await zustandSetter(model, fn)
  const shared = new Map<number, ObjectValue>()
  const localParamSyms = new Set<TsSymbol>()
  for (const p of fn.parameters) {
    if (model.ts.isIdentifier(p.name)) {
      const sym = await model.program.symbolOf(p.name)
      if (sym) localParamSyms.add(sym)
    }
  }
  const asyncProps = new Set<string>()
  const safeVoidImports = new Set<string>()
  const propKeys = new Set<string>()
  const propDefaults = new Map<string, Value>()
  for (let scopeNode: Node | undefined = fn; scopeNode; scopeNode = scopeNode.parent) {
    if (!isBody(model.ts, scopeNode)) continue
    for (const node of await ownNodes(model, scopeNode)) {
      if (!model.ts.isIdentifier(node)) continue
      const key = await model.key(node)
      if ((await model.api(node)) !== undefined) continue
      const def = await getPropDefaultValue(model, node)
      if (def.found) {
        propDefaults.set(key, Array.isArray(def.value) ? [] : def.value && typeof def.value === "object" ? new ObjectValue("object") : (def.value as Value))
        continue
      }
      if (await isComponentPropPromiseCallback(model, node)) {
        asyncProps.add(key)
        continue
      }
      const kind = await isImportedOrPropBinding(model, node)
      if (kind === "prop") {
        propKeys.add(key)
      } else if (kind === "import" && !setter(node.text)) {
        safeVoidImports.add(key)
      }
    }
  }
  const report = (code: PromiseGraphFindingCode, node: Node, actual: number, detail: string): void => {
    observations.push({ code, line: model.line(node), actual, limit: 0, message: MESSAGES[code], detail })
  }
  const detachedActors: Actor[] = []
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
    const sink = (name: string, value: Value, node: Node, opts?: { readonly idScoped?: boolean }): void => {
      if (stateLoading(name, [value])) {
        if (value === true) run.loading.add(name)
        if (value === false && run.loading.has(name) && insideFinally(model, node)) {
          report("premature-finally-loading", node, Number(peer.pending && peer.loading.has(name)), `${name} clears the busy state while checking the peer's in-flight request.`)
        }
        stateValues.set(name, value)
        return
      }
      if (run.aborted) {
        report("unhandled-abort-error", node, 1, `${name} writes UI state following AbortError.`)
        return
      }
      if (!run.resumed) {
        if (!run.preRequest.has(name)) run.preRequest.set(name, stateValues.get(name))
        stateValues.set(name, value)
        return
      }
      if (stateError(name)) return
      if (opts?.idScoped) {
        // ID-scoped functional merge (prev.map / { ...prev, [id]: ... }) only modifies the caller's own key.
        stateValues.set(name, value)
        report("stale-response-overwrite", node, 0, `Request #${index + 1} merges into ${name} by item identity.`)
        return
      }
      const prev = latest.get(name)
      const isCleanRollback = insideCatch(model, node) && run.preRequest.has(name) && Object.is(value, run.preRequest.get(name)) && (prev === undefined || prev.actor <= index)
      if (isCleanRollback) {
        stateValues.set(name, value)
        report("stale-response-overwrite", node, 0, `Request #${index + 1} rolls back ${name} to its pre-request snapshot.`)
        return
      }
      const overwritten = prev !== undefined && prev.actor > index && !Object.is(prev.value, value)
      report("stale-response-overwrite", node, Number(overwritten), `Request #${index + 1} writes ${name}${overwritten ? ` after request #${prev.actor + 1}` : ""}.`)
      latest.set(name, { actor: index, value })
      stateValues.set(name, value)
    }
    const contextHooks: RuntimeHooks = {
      ...net,
      binding(node, key) {
        if (storeBinding === key) return new ApiValue("Zustand.setState")
        if (propDefaults.has(key)) return propDefaults.get(key)!
        if (propChoices.has(key)) {
          const v = propChoices.get(key)
          return v === undefined ? (EXPLICIT_UNDEFINED as unknown as Value) : v
        }
        if (asyncProps.has(key)) return new ApiValue(`AsyncProp:${node.text}`, undefined, true)
        if (safeVoidImports.has(key)) return new ApiValue(`ExtImport:${node.text}`)
        // Do NOT force arbitrary props to undefined or knownTruth=true: preserve unknown truthiness so
        // real guard branches like `if (!enabled) return` / `if (disabled) return` are never killed.
        if (propKeys.has(key)) return new ApiValue(`ExtProp:${node.text}`)
        return UNMODELED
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
          const arg = args[0]
          if (arg instanceof FunctionValue) {
            return (async function* () {
              const prevVal = stateValues.get(api.name)
              const nextVal = yield* ctx.invoke(arg, [prevVal], node)
              if (Object.is(nextVal, prevVal)) {
                report("stale-response-overwrite", node, 0, `Updater for ${api.name} bailed out via Object.is identity guard.`)
                return undefined
              }
              const idScoped = await isIdScopedUpdater(model, arg.fn, localParamSyms)
              sink(api.name, nextVal, node, { idScoped })
              return undefined
            })()
          }
          sink(api.name, arg, node)
          return undefined
        }
        if (api.name === "queryClient.cancelQueries")
          return new PromiseValue({
            kind: "microtask",
            label: "query cancellation",
            resume: () => [{ label: "query cancellation completes", value: undefined }],
          })
        if (api.name === "react.useMemo" || api.name === "useMemo") return new ObjectValue("MemoValue", { actor: ctx.actor })
        if (api.name === "react.useCallback" || api.name === "useCallback") return args[0]
        if (api.name.startsWith("AsyncProp:") || (api.name.startsWith("ExtProp:") && isAwaitedCall(model, node))) {
          return net.call(new ApiValue("transport.request"), args, node, ctx)
        }
        if (api.name.startsWith("ExtImport:") || api.name.startsWith("ExtProp:")) {
          const passesCapability = args.some(
            (a) =>
              (a instanceof ApiValue && (setter(a.name) || a.name.endsWith(".setState"))) || (a instanceof ObjectValue && (a.type === "ExternalStore" || a.type === "ExternalRef"))
          )
          if (passesCapability) return UNMODELED
          if (isVoidExternalCall(model, node)) return undefined
          const carriedActor = args.map(responseActorOf).find((a) => a !== undefined)
          if (carriedActor !== undefined) return new ObjectValue("TransformedResponse", { actor: carriedActor, source: api.name })
          if (api.name.startsWith("ExtImport:")) return new ApiValue(`${api.name}()`)
          return UNMODELED
        }
        return net.call(api, args, node, ctx)
      },
      await() {
        run.resumed = true
      },
      detach(value, node) {
        run.pending = true
        run.detached.enqueue(value, node)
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
    const label = `Request #${index + 1} starts${booleans.size ? ` (${[...booleans].map(([param, pair]) => `${fn.parameters[param]!.name.getText()}=${pair[index]}`).join(", ")})` : ""}`
    const mounted = run.detached.mount(index, label, () => ctx.invoke(new FunctionValue(fn, ctx.ambientScope(fn)), args, fn), ctx, fn, {
      enabled: () => index === 0 || runs[0].pending || runs[0].resumed,
      isAborted: () => run.aborted,
      onDone: () => {
        run.pending = false
      },
      onAbort: (site, unhandled) =>
        report(
          "unhandled-abort-error",
          site,
          Number(unhandled),
          unhandled ? "The aborted request rejects without a handler." : "The aborted request exits without publishing UI error state."
        ),
    })
    detachedActors.push(...mounted.detached)
    return mounted.main
  })
  actors.push(...detachedActors)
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
      // Demand-driven splitting: whenever a run hits `Unknown truth value of ExtProp:<name>.`,
      // split that prop into both polarities ([false, true] or [undefined, 1/"value"]) up to 3 props.
      const propInfoByName = new Map<string, { readonly key: string; readonly values: readonly Value[] }>()
      for (let scopeNode: Node | undefined = fn; scopeNode; scopeNode = scopeNode.parent) {
        if (!isBody(ts, scopeNode)) continue
        for (const node of await ownNodes(model, scopeNode)) {
          if (!ts.isIdentifier(node)) continue
          if (propInfoByName.has(node.text) || (await model.api(node)) !== undefined) continue
          if ((await getPropDefaultValue(model, node)).found) continue
          if (await isComponentPropPromiseCallback(model, node)) continue
          if ((await isImportedOrPropBinding(model, node)) !== "prop") continue
          const key = await model.key(node)
          const sym = await model.program.symbolOf(node)
          const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
          if (decl && ts.isBindingElement(decl) && ts.isObjectBindingPattern(decl.parent) && ts.isParameter(decl.parent.parent)) {
            const pKey = decl.propertyName && ts.isIdentifier(decl.propertyName) ? decl.propertyName.text : ts.isIdentifier(decl.name) ? decl.name.text : undefined
            const pType = pKey ? await (await model.program.checker.getTypeAtLocation(decl.parent.parent)).getProperty(pKey) : undefined
            const pDecl = pType?.valueDeclaration ?? pType?.declarations?.[0]
            const pTypeNode = pDecl && ts.isPropertySignature(pDecl) ? pDecl.type : undefined
            const isNum = pTypeNode?.kind === ts.SyntaxKind.NumberKeyword
            const isBool = pTypeNode?.kind === ts.SyntaxKind.BooleanKeyword
            const isOptional = await isOptionalPropWithoutCallback(model, node)
            if (isBool) propInfoByName.set(node.text, { key, values: isOptional ? [undefined, false, true] : [false, true] })
            else if (isOptional) propInfoByName.set(node.text, { key, values: [undefined, isNum ? 1 : "value"] })
          }
        }
      }
      const runs = await flatMapAsync(inputs, async (input) => {
        const collected: Awaited<ReturnType<typeof exploreSchedules>>[] = []
        const queue: Array<{ readonly choices: ReadonlyMap<string, Value>; readonly depth: number }> = [{ choices: new Map(), depth: 0 }]
        const visitedKeys = new Set<string>()
        while (queue.length > 0 && collected.length < 12) {
          const item = queue.shift()!
          const sig = JSON.stringify([...item.choices].map(([k, v]) => [k, v === undefined ? "$undef" : v]))
          if (visitedKeys.has(sig)) continue
          visitedKeys.add(sig)
          const result = await exploreSchedules(async () => await scenario(model, fn, input, item.choices), opts.signal)
          collected.push(result)
          if (item.depth >= 3) continue
          const missing = result.issues
            .map((msg) => /^Unknown truth value of ExtProp:([A-Za-z_$][\w$]*)\.$/.exec(msg)?.[1])
            .find((name) => name !== undefined && propInfoByName.has(name) && !item.choices.has(propInfoByName.get(name)!.key))
          if (missing !== undefined) {
            const info = propInfoByName.get(missing)!
            for (const v of info.values) queue.push({ choices: new Map([...item.choices, [info.key, v]]), depth: item.depth + 1 })
          }
        }
        return collected
      })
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

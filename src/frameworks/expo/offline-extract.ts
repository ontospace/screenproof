import { loadTypeScript } from "../../verify/ast-utils"
import { forEachChildAsync } from "../../lang/ts/async"
import { basename, extname } from "node:path"
import type * as TS from "../../lang/ts"
import { both } from "../../check/routing/condition"
import { getOrCreateDataflowProgram, type DataflowProgram } from "../../verify/ts-dataflow"
import { cacheValue, identityTest, makeOfflineRuntime, type OfflineRuntime } from "./offline-runtime"
import type { ExpoOfflineSyncInput, OfflineKey, OfflineObligation, OfflineRollback } from "./offline-model"
import { importBinding, sourceImports } from "./source-bindings"
import { executeStatements, rootArgs, topLevelFunctions } from "./source-flow"
import { at, empty, field, freshState, keyOf, stringOf, type Datum, type FlowEvent, type FlowState, type FunctionNode, type Outcome } from "./source-values"

const mutationModule = "@tanstack/react-query"
const storageModule = "@react-native-async-storage/async-storage"
const mutableOptions = ["onMutate", "onError", "onSettled", "onSuccess", "mutationFn", "retry"]

const cloned = (s: FlowState): FlowState => ({
  ...s,
  locals: new Map(s.locals),
  globalObjects: new Set(s.globalObjects),
  heap: new Map([...s.heap].map(([id, object]) => [id, { ...object, fields: new Map(object.fields) }])),
  events: [],
  issues: [],
  pendingThrow: undefined,
  steps: { count: 0 },
})

const isOfflineCandidate = async (program: DataflowProgram, sf: TS.SourceFile): Promise<boolean> => {
  const imports = sourceImports(program.ts, sf)
  if (imports.has(mutationModule) || imports.has(storageModule) || (sf.text.includes("fetch") && /idempotency-key/i.test(sf.text))) return true
  let found = false
  const visit = async (node: TS.Node): Promise<void> => {
    if (found) return
    if (program.ts.isIdentifier(node) && (program.ts.isImportSpecifier(node.parent) || program.ts.isImportClause(node.parent) || program.ts.isNamespaceImport(node.parent))) {
      const spec = (await importBinding(program, node))?.module
      if (spec === mutationModule || spec === storageModule) found = true
    }
    await forEachChildAsync(node, visit)
  }
  await visit(sf)
  return found
}

const invoke = async (config: OfflineRuntime, s: FlowState, fn: Datum | undefined, args: readonly Datum[]): Promise<readonly Outcome[]> => {
  const start = cloned(s)
  return fn?.kind === "function" ? await config.runtime.invoke(start, fn, args) : [{ state: start, value: empty }]
}

const optimisticAppend = (state: FlowState, ev: FlowEvent): Datum | undefined => {
  const [key, result, presence] = ev.values
  if (key === undefined) return undefined
  if (presence?.kind === "literal" && presence.value === false && result?.kind === "object") {
    const fresh = state.heap.get(result.id)
    const length = fresh?.fields.get("length")
    if (fresh?.array === true && length?.kind === "literal" && length.value === 1) return fresh.fields.get("0")
  }
  if (result?.kind !== "list" || result.items.length !== 2) return undefined
  const [first, added] = result.items
  if (first?.spread !== true || added?.spread !== false || !cacheValue(first.value, "current") || first.value.names[1] !== stringOf(key)) return undefined
  return added.value
}

const includeIssues = (issues: string[], outcomes: readonly Outcome[]): boolean => {
  const problems = outcomes.flatMap((o) => o.state.issues.map((issue) => `${at(issue.node)}: ${issue.reason}`))
  issues.push(...problems)
  return problems.length === 0
}

const rollbackOperation = (config: OfflineRuntime, state: FlowState, key: string, value: Datum | undefined, optimistic: Datum): OfflineRollback["operation"] | undefined => {
  if (value === undefined) return { kind: "identity" }
  if (value.kind === "literal" && value.value === undefined) return { kind: "identity" }
  if (cacheValue(value, "current") && value.names[1] === key) return { kind: "identity" }
  if (cacheValue(value, "snapshot") && value.names[1] === key) return { kind: "restore", snapshotKey: key }
  if (cacheValue(value, "filtered") && value.names[1] === key) {
    const filter = config.filters.get(value.names[2] ?? "")
    const matchesFailed = filter === undefined ? undefined : identityTest(config.runtime, state, filter, optimistic)
    return filter === undefined || matchesFailed === undefined ? undefined : { kind: "filter", keep: filter.keep, matchesFailed }
  }
  return undefined
}

const snapshotUsedAfterWrite = (ev: FlowEvent, mutateEvents: readonly FlowEvent[], key: string): boolean => {
  const writeIndex = mutateEvents.indexOf(ev)
  return mutateEvents.slice(writeIndex + 1).some((event) => event.kind === "cache-read" && stringOf(event.values[0]) === key)
}

const queryRollback = async (config: OfflineRuntime, s: FlowState, event: FlowEvent, variables: Datum, options: Datum, issues: string[]): Promise<OfflineObligation[]> => {
  const optimistic = field(s, options, "onMutate")
  const onError = field(s, options, "onError")
  const onSettled = field(s, options, "onSettled")
  if (optimistic === undefined || (optimistic.kind === "literal" && optimistic.value === undefined)) return []
  if (optimistic.kind !== "function" || (onError !== undefined && onError.kind !== "function") || (onSettled !== undefined && onSettled.kind !== "function")) {
    issues.push(`${at(event.node)}: Could not resolve the installed TanStack mutation callbacks.`)
    return []
  }
  const mutationContext = config.runtime.input(event.node, "TanStack mutation context")
  const begins = await invoke(config, s, optimistic, [variables, mutationContext])
  if (!includeIssues(issues, begins)) return []
  const obligations: OfflineRollback[] = []
  for (const begin of begins) {
    const patches = begin.state.events.filter((effect) => effect.kind === "cache-write")
    if (patches.length === 0) continue
    const failure = config.runtime.input(event.node, "mutation failure")
    const rollbacks = await invoke(config, begin.state, onError, [failure, variables, begin.value, mutationContext])
    if (!includeIssues(issues, rollbacks)) continue
    for (const after of rollbacks) {
      const settled = await invoke(config, after.state, onSettled, [empty, failure, variables, begin.value, mutationContext])
      if (!includeIssues(issues, settled)) continue
      for (const end of settled) {
        for (const patch of patches) {
          const queryKey = stringOf(patch.values[0])
          const row = optimisticAppend(begin.state, patch)
          if (queryKey === undefined || row === undefined) {
            issues.push(`${at(patch.node)}: The optimistic cache write is outside the append-and-revert model.`)
            continue
          }
          const writes = [...after.state.events, ...end.state.events].filter((effect) => effect.kind === "cache-write" && stringOf(effect.values[0]) === queryKey)
          if (writes.length > 1 || patches.filter((write) => stringOf(write.values[0]) === queryKey).length > 1) {
            issues.push(`${at(patch.node)}: Multiple updates of the same optimistic cache entry need a composed conflict model.`)
            continue
          }
          const rollback = writes[0]
          const operation = rollbackOperation(config, end.state, queryKey, rollback?.values[1], row)
          if (operation === undefined || (operation.kind === "restore" && snapshotUsedAfterWrite(patch, begin.state.events, queryKey))) {
            issues.push(`${at(rollback?.node ?? patch.node)}: Could not model the rollback or identify the failed mutation in its filter.`)
            continue
          }
          const prior = patch.values[2]
          obligations.push({
            kind: "rollback",
            queryKey,
            operation,
            guard: end.state.guard,
            location: at(rollback?.node ?? patch.node),
            cacheInitiallyAbsent: prior?.kind === "literal" && prior.value === false,
          })
        }
      }
    }
  }
  return obligations
}

const stringKey = (value: Datum | undefined, vars: Datum, config: OfflineRuntime, attempt: number): OfflineKey | undefined => {
  if (value === undefined || (value.kind === "literal" && value.value === undefined)) return { kind: "missing" }
  if (value.kind === "literal" && (typeof value.value === "string" || typeof value.value === "number")) return { kind: "string", value: String(value.value) }
  if (value.kind === "symbolic") {
    const origin = config.generated.get(value.key)
    const sample =
      origin === "uuid"
        ? `00000000-0000-4000-8000-${String(attempt + 1).padStart(12, "0")}`
        : origin === "clock"
          ? String(1767000000000 + attempt)
          : origin === "random"
            ? String((attempt + 1) / 100)
            : undefined
    return { kind: "input", id: value.key, label: value.base === keyOf(vars) ? `variables.${value.path?.join(".")}` : value.label, ...(sample === undefined ? {} : { sample }) }
  }
  return undefined
}

const retryConfigured = (retry: Datum | undefined): boolean | undefined => {
  if (retry === undefined) return false
  if (retry.kind !== "literal") return undefined
  if (retry.value === true) return true
  if (retry.value === false || retry.value === undefined) return false
  if (typeof retry.value === "number" && Number.isFinite(retry.value)) return retry.value > 0
  return undefined
}

const queryRetry = async (config: OfflineRuntime, s: FlowState, event: FlowEvent, variables: Datum, options: Datum, issues: string[]): Promise<OfflineObligation[]> => {
  const retry = retryConfigured(field(s, options, "retry"))
  const mutator = field(s, options, "mutationFn")
  if (retry === false) return []
  if (retry === undefined || mutator?.kind !== "function") {
    issues.push(`${at(event.node)}: TanStack retry policy or mutation function is unresolved.`)
    return []
  }
  const context = config.runtime.input(event.node, "TanStack mutation context")
  const first = await invoke(config, s, mutator, [variables, context])
  if (!includeIssues(issues, first)) return []
  const obligations: OfflineObligation[] = []
  for (const run of first) {
    const adoptedPromise = run.value.kind === "api" && run.value.module === "fetch" && !run.state.events.some((item) => item.kind === "request-success")
    if (run.state.pendingThrow === undefined && !adoptedPromise) continue
    const retryRuns = await invoke(config, run.state, mutator, [variables, context])
    if (!includeIssues(issues, retryRuns)) continue
    for (const repeat of retryRuns) {
      const send = run.state.events.filter((item) => item.kind === "send-request")
      const resend = repeat.state.events.filter((item) => item.kind === "send-request")
      if (send.length !== resend.length || send.length !== 1) {
        issues.push(`${at(event.node)}: Replay needs one modeled fetch per attempt on each feasible path.`)
        continue
      }
      const start = send[0]!,
        end = resend[0]!
      const target = stringOf(start.values[0])
      const firstKey = stringKey(start.values[1], variables, config, 0),
        retryKey = stringKey(end.values[1], variables, config, 1)
      if (
        target === undefined ||
        target !== stringOf(end.values[0]) ||
        firstKey === undefined ||
        retryKey === undefined ||
        [start, end].some((call) => call.values[2]?.kind === "literal" && call.values[2].value === false)
      ) {
        issues.push(`${at(end.node)}: Replay fetch endpoint or idempotency header is not resolved.`)
        continue
      }
      obligations.push({ kind: "retry", endpoint: target, guard: both(run.state.guard, repeat.state.guard), first: firstKey, retry: retryKey, location: at(end.node) })
    }
  }
  return obligations
}

const queryModels = async (config: OfflineRuntime, runs: readonly Outcome[], issues: string[]): Promise<OfflineObligation[]> => {
  const found: OfflineObligation[] = []
  for (const { state } of runs) {
    for (const ev of state.events.filter((event) => event.kind === "mutation")) {
      const options = ev.values[0]
      if (options?.kind !== "object") {
        issues.push(`${at(ev.node)}: Could not resolve the TanStack mutation options object.`)
        continue
      }
      if (mutableOptions.every((name) => field(state, options, name) === undefined)) continue
      const variables = config.runtime.input(ev.node, "mutation variables")
      found.push(...(await queryRollback(config, state, ev, variables, options, issues)), ...(await queryRetry(config, state, ev, variables, options, issues)))
    }
  }
  return found
}

const payloadKey = (value: Datum | undefined): string | undefined => {
  if (value?.kind === "api" && value.module === "serialization" && value.names[0] === "stringify" && value.recv !== undefined) return keyOf(value.recv)
  if (value?.kind === "literal" && typeof value.value === "string" && value.value.length > 0) return keyOf(value)
  return undefined
}

const explicitRetryModels = (config: OfflineRuntime, runs: readonly Outcome[], issues: string[]): OfflineObligation[] => {
  const retries: OfflineObligation[] = []
  for (const { state } of runs) {
    let previous: FlowEvent | undefined
    let failed = false
    for (const event of state.events) {
      if (event.kind === "request-failure" && previous !== undefined) failed = true
      if (event.kind !== "send-request") continue
      if (failed && previous !== undefined) {
        const endpoint = stringOf(event.values[0])
        const body = payloadKey(event.values[3])
        const method = stringOf(event.values[4])
        if (
          endpoint !== undefined &&
          endpoint === stringOf(previous.values[0]) &&
          body !== undefined &&
          body === payloadKey(previous.values[3]) &&
          method !== undefined &&
          method === stringOf(previous.values[4]) &&
          ["POST", "PUT", "PATCH", "DELETE"].includes(method.toUpperCase())
        ) {
          const first = stringKey(previous.values[1], empty, config, 0)
          const retry = stringKey(event.values[1], empty, config, 1)
          if (first === undefined || retry === undefined || state.issues.length > 0) {
            issues.push(`${at(event.node)}: Explicit retry contains an unmodeled request header or control-flow effect.`)
          } else {
            retries.push({ kind: "retry", endpoint, first, retry, guard: state.guard, location: at(event.node) })
          }
        }
      }
      failed = false
      previous = event
    }
  }
  return [...new Map(retries.map((retry) => [JSON.stringify(retry), retry])).values()]
}

const serializedContents = (value: Datum | undefined): Datum | undefined =>
  value?.kind === "api" && value.module === "serialization" && value.names[0] === "stringify" ? value.recv : undefined

const decodedKey = (value: Datum | undefined): string | undefined => {
  const input = value?.kind === "api" && value.module === "serialization" && value.names[0] === "parse" ? value.recv : undefined
  return input?.kind === "api" && input.module === "storage" && input.names[0] === "read" ? input.names[1] : undefined
}

const completedStorageOp = (state: FlowState, promise: Datum | undefined): "acknowledged" | "failed" | "pending" => {
  if (promise === undefined) return "pending"
  const completed = state.events.find(
    (item) => (item.kind === "storage-success" || item.kind === "storage-failure") && item.values[0] !== undefined && keyOf(item.values[0]) === keyOf(promise)
  )
  return completed?.kind === "storage-success" ? "acknowledged" : completed?.kind === "storage-failure" ? "failed" : "pending"
}

const journalModels = (runs: readonly Outcome[], issues: string[]): OfflineObligation[] => {
  const reads = runs.flatMap((result) =>
    result.state.pendingThrow !== undefined
      ? []
      : result.state.events.filter((event) => event.kind === "storage-read").map((event) => ({ key: stringOf(event.values[0]), result, event }))
  )
  const obligations: OfflineObligation[] = []
  for (const result of runs) {
    const writes = result.state.events.filter((event) => event.kind === "storage-write")
    if (result.state.pendingThrow !== undefined || result.value.kind !== "list" || writes.length === 0) continue
    const layout = result.value.items
    const spreads = layout.filter((item) => item.spread)
    if (spreads.length !== 1) {
      issues.push("The AsyncStorage queue needs one identifiable previous queue.")
      continue
    }
    const prior = spreads[0]!.value
    const keys = new Set(writes.map((write) => stringOf(write.values[0])))
    for (const key of keys) {
      const belonging = writes.filter((write) => stringOf(write.values[0]) === key)
      const site = at(belonging[0]!.node)
      if (key === undefined) {
        issues.push(`${site}: AsyncStorage journal has a dynamic key.`)
        continue
      }
      const readers = reads.filter((read) => read.key === key)
      if (readers.length === 0 || result.state.issues.length > 0 || readers.some((reader) => reader.result.state.issues.length > 0)) {
        issues.push(`${site}: Could not link the returned queue to its complete AsyncStorage recovery path.`)
        continue
      }
      const decoded = belonging.flatMap((write) => {
        const stored = serializedContents(write.values[1])
        const data = stored !== undefined && keyOf(stored) === keyOf(result.value) ? "queue" : stored !== undefined && keyOf(stored) === keyOf(prior) ? "old-queue" : undefined
        const completion = completedStorageOp(result.state, write.values[2])
        return data === undefined ? [] : [{ key, data, completion } as const]
      })
      if (decoded.length !== belonging.length) {
        issues.push(`${site}: Could not resolve the AsyncStorage journal serialization.`)
        continue
      }
      const pending = decoded.filter((write) => write.completion === "pending")
      if (decoded.length > 1 && pending.length > 0 && new Set(decoded.map((write) => write.data)).size > 1) {
        issues.push(`${site}: Differing AsyncStorage writes can complete out of invocation order.`)
        continue
      }
      obligations.push({
        kind: "journal",
        guard: result.state.guard,
        location: site,
        queueKey: key,
        queueLayout: layout.map((item) => (item.spread ? "prior" : "queued")),
        writes: decoded.filter((item) => item.completion !== "failed").map((write) => ({ key, data: write.data, awaited: write.completion === "acknowledged" })),
        reads: readers.map(({ result: read, event }) => ({
          key,
          decoded: decodedKey(read.value) === key,
          awaited: completedStorageOp(read.state, event.values[1]) === "acknowledged",
        })),
      })
    }
  }
  return obligations
}

export const extractOfflineModel = async (program: DataflowProgram, path: string): Promise<ExpoOfflineSyncInput | undefined> => {
  const sf = program.getSourceFile(path)
  if (sf === undefined || !(await isOfflineCandidate(program, sf))) return undefined
  const config = makeOfflineRuntime(program)
  const { runtime } = config
  const issues: string[] = []
  const runs: Outcome[] = []
  const roots = topLevelFunctions(program, sf)
  for (const module of await executeStatements(
    runtime,
    freshState(),
    sf.statements.filter((s) => !program.ts.isExportAssignment(s))
  )) {
    runs.push({ state: module.state, value: empty })
    for (const fn of roots) {
      const container = fn.parent
      const statement = program.ts.isVariableDeclaration(container) ? container.parent.parent : fn
      if (!isExported(program.ts, statement, fn)) continue
      const seed = cloned(module.state)
      const args = rootArgs(runtime, fn)
      for (const [index, param] of fn.parameters.entries()) {
        const type = await program.checker.getTypeAtLocation(param)
        if ((await program.checker.isArrayType(type)) || (await program.checker.isTupleType(type))) config.lists.add(keyOf(args[index]!))
      }
      runs.push(...(await runtime.invoke(seed, fn, args)))
    }
  }
  const obligations = [...(await queryModels(config, runs, issues)), ...journalModels(runs, issues), ...explicitRetryModels(config, runs, issues)]
  const relevant = runs.some((run) => run.state.events.some((event) => event.kind === "mutation" || event.kind === "storage-write" || event.kind === "storage-read"))
  if (relevant) {
    for (const run of runs.filter((item) => item.state.events.some((event) => event.kind === "mutation"))) {
      issues.push(...run.state.issues.map((issue) => `${at(issue.node)}: ${issue.reason}`))
    }
  }
  if (obligations.length === 0 && issues.length === 0) return undefined
  const name = basename(path, extname(path))
  return { name, file: path, obligations, ...(issues.length === 0 ? {} : { extractionIssues: [...new Set(issues)] }) }
}

const isExported = (ts: typeof TS, statement: TS.Node, fn: FunctionNode): boolean =>
  ts.isExportAssignment(fn.parent) || (ts.canHaveModifiers(statement) && ts.getModifiers(statement)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) === true)

export const detectExpoOfflineSyncInput = async (filePath: string, code: string): Promise<ExpoOfflineSyncInput | undefined> => {
  const ts = await loadTypeScript()
  return ts === undefined ? undefined : await extractOfflineModel(await getOrCreateDataflowProgram(ts, [{ path: filePath, code }]), filePath)
}

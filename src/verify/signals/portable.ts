import { flatMapAsync } from "../../lang/ts/async"
import { decideSourceDependencyCycles, sourceDependencyModel, type SourceDependencyModel } from "./dependencies"
import type { ReactiveDecisionOptions } from "../symbolic-reactive-evidence"
import type { DataflowProgram } from "../ts-dataflow"
import {
  verifySignalGraph,
  type SchedulerMode,
  type SignalFinding,
  type SignalGraph,
  type SignalInvariant,
  type SignalNode,
  type SignalReport,
  type SignalUpdateBatch,
} from "../../check/signals/index"
import { loadTypeScript, parseSourceFile, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { walkReactiveAst } from "../symbolic-reactive-bindings"
import { analyzeReactiveCycles } from "../symbolic-reactive-cycle"
import { reactiveFootprint } from "../symbolic-reactive-effects"
import type { ReactiveFunction, ReactiveProgram, ReactiveValue } from "../symbolic-reactive-program"
import { evaluate, executeReactiveFunction, isReactiveThrow, OpaqueReactiveExecution, reactiveRuntime, type ReactiveEvent } from "../symbolic-reactive-runtime"
import { lowerReactiveProgram } from "../symbolic-reactive-source"

export interface SignalExtractOptions extends ReactiveDecisionOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
  readonly program?: DataflowProgram
  readonly scheduler?: SchedulerMode
  readonly invariants?: readonly SignalInvariant[]
  readonly updates?: readonly SignalUpdateBatch[]
}
export interface SignalExtractResult {
  readonly graph: SignalGraph
  readonly framework: "solid" | "preact" | "svelte" | "effect" | "unknown"
  readonly setterToSignal: Readonly<Record<string, string>>
  readonly extractedUpdates: readonly SignalUpdateBatch[]
  readonly incomplete?: readonly SignalFinding[]
}

type SupportedFramework = Exclude<SignalExtractResult["framework"], "unknown">
const SHAPES: readonly [SupportedFramework, ReadonlySet<string>][] = [
  ["solid", new Set(["createSignal", "createMemo", "createEffect", "batch"])],
  ["preact", new Set(["signal", "computed", "effect", "batch"])],
  ["svelte", new Set()],
  ["effect", new Set(["makeSignal", "makeComputed", "makeEffect"])],
]
const useScheduler = (f: SignalExtractResult["framework"], opts: SignalExtractOptions): SchedulerMode =>
  opts.scheduler ?? (f === "solid" || f === "preact" || f === "svelte" ? "push-pull-epoch" : "push-naive")

const empty = (opts: SignalExtractOptions): SignalExtractResult => ({
  graph: { scheduler: useScheduler("unknown", opts), nodes: [] },
  framework: "unknown",
  setterToSignal: {},
  extractedUpdates: [],
})

const labelIds = (program: ReactiveProgram): ReadonlyMap<string, string> => {
  const entries = [...[...program.cells].map(([id, c]): [string, string] => [id, c.subject]), ...program.derivedNames]
  const counts = new Map<string, number>()
  for (const [, label] of entries) counts.set(label, (counts.get(label) ?? 0) + 1)
  return new Map(entries.map(([id, name], i) => [id, counts.get(name) === 1 ? name : `${name}@${i + 1}`]))
}
const dependencyEvidence = new WeakMap<SignalGraph, { readonly model: SourceDependencyModel; readonly labels: ReadonlyMap<string, string> }>()
const subject = (labels: ReadonlyMap<string, string>, id: string): string => labels.get(id) ?? id

const initial = async (program: ReactiveProgram, labels: ReadonlyMap<string, string>, issues: SignalFinding[]) => {
  const ctx = reactiveRuntime(program)
  for (const [id, c] of program.cells) {
    try {
      ctx.values.set(id, await evaluate(c.initial, ctx))
    } catch (e) {
      if (!(e instanceof OpaqueReactiveExecution)) throw e
      issues.push({ code: "signal-model-incomplete", severity: "inconclusive", nodeId: subject(labels, id), message: e.message })
    }
  }
  return ctx.values
}

const computeWith = async (
  program: ReactiveProgram,
  id: string,
  fn: ReactiveFunction,
  labels: ReadonlyMap<string, string>,
  values: Readonly<Record<string, unknown>>
): Promise<unknown> => {
  const ctx = reactiveRuntime(program)
  for (const [internal, label] of labels) {
    if (!Object.hasOwn(values, label) || internal === id) continue
    const value = values[label] as ReactiveValue
    if (program.cells.has(internal)) ctx.values.set(internal, value)
    else ctx.derivedValues.set(internal, value)
  }
  return await executeReactiveFunction(ctx, fn, [])
}

const makeNodes = (
  program: ReactiveProgram,
  labels: ReadonlyMap<string, string>,
  values: ReadonlyMap<string, ReactiveValue>,
  issues: SignalFinding[],
  dependency: SourceDependencyModel
): SignalNode[] => {
  const nodes: SignalNode[] = [...program.cells].map(([id]) => ({ id: subject(labels, id), kind: "source", initialValue: values.get(id) }))
  for (const [id, fn] of program.derived) {
    const name = subject(labels, id)
    const footprint = reactiveFootprint(program, fn, new Set(), false)
    const edges = dependency.nodes.get(id)
    const deps = (edges?.unconditional ?? []).map((key) => subject(labels, key))
    const dynamicDeps = (edges?.conditional ?? [...footprint.reads]).map((key) => subject(labels, key))
    if (footprint.incomplete.length > 0) issues.push({ code: "signal-model-incomplete", severity: "inconclusive", nodeId: name, message: footprint.incomplete[0]! })
    if (footprint.writes.size > 0)
      issues.push({ code: "signal-model-incomplete", severity: "inconclusive", nodeId: name, message: "A derived callback can write state while recomputing." })
    nodes.push({
      kind: "computed",
      id: name,
      deps,
      ...(dynamicDeps.length > 0 ? { dynamicDeps } : {}),
      ...(footprint.incomplete.length === 0 && footprint.writes.size === 0 ? { compute: async (snapshot) => await computeWith(program, id, fn, labels, snapshot) } : {}),
    })
  }
  program.callbacks
    .filter((site) => site.kind === "effect")
    .forEach((site, i) => {
      const footprint = reactiveFootprint(program, site.fn, new Set(), false)
      nodes.push({ kind: "effect", id: `effect_${i}`, deps: [...footprint.reads].map((id) => subject(labels, id)) })
    })
  return nodes
}

const batchWrites = (name: string, labels: ReadonlyMap<string, string>, events: readonly ReactiveEvent[]): readonly SignalUpdateBatch[] => {
  const updates: SignalUpdateBatch[] = []
  let depth = 0
  let pending: SignalUpdateBatch["writes"][number][] = []
  for (const event of events) {
    if (event.kind === "begin-batch") depth++
    if (event.kind === "end-batch" && --depth === 0 && pending.length > 0) {
      updates.push({ name, batched: true, scenario: name, writes: pending })
      pending = []
    }
    if (event.kind === "write" && event.changed) {
      const write = { signalId: subject(labels, event.id), value: event.value }
      if (depth > 0) pending.push(write)
      else updates.push({ name, batched: false, scenario: name, writes: [write] })
    }
  }
  return updates
}

const updateEntries = async (program: ReactiveProgram): Promise<readonly { readonly name: string; readonly fn: ReactiveFunction }[]> => {
  const { ts, sf } = program.bindings
  const list: { name: string; fn: ReactiveFunction }[] = []
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.body && stmt.name) list.push({ name: stmt.name.text, fn: await program.lower.lowerFunction(stmt) })
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)))
          list.push({ name: d.name.text, fn: await program.lower.lowerFunction(d.initializer) })
      }
    }
  }
  const top = sf.statements.filter((n) => ts.isExpressionStatement(n) && (!ts.isCallExpression(n.expression) || !program.callbacks.some((site) => site.node === n.expression)))
  if (top.length > 0) list.push({ name: "<module>", fn: { params: [], body: await flatMapAsync(top, program.lower.statement) } })
  return list
}

const collectUpdates = async (
  program: ReactiveProgram,
  labels: ReadonlyMap<string, string>,
  values: ReadonlyMap<string, ReactiveValue>,
  issues: SignalFinding[]
): Promise<readonly SignalUpdateBatch[]> =>
  await flatMapAsync(await updateEntries(program), async ({ name, fn }) => {
    const access = reactiveFootprint(program, fn)
    if (access.writes.size === 0) return []
    const ctx = reactiveRuntime(program)
    for (const [k, v] of values) ctx.values.set(k, v)
    try {
      await executeReactiveFunction(ctx, fn, [])
      if (ctx.events.some((event) => event.kind === "await")) throw new OpaqueReactiveExecution("Async source updates can cross flush epochs.")
    } catch (e) {
      if (!isReactiveThrow(e)) {
        if (!(e instanceof OpaqueReactiveExecution)) throw e
        issues.push({ code: "signal-model-incomplete", severity: "inconclusive", nodeId: name, message: e.message })
        return []
      }
    }
    return batchWrites(name, labels, ctx.events)
  })

const discover = async (ts: TsModule, sf: TsSourceFile, opts: SignalExtractOptions): Promise<ReactiveProgram | undefined> => {
  for (const [kind, names] of SHAPES) {
    const p = await lowerReactiveProgram(ts, sf, kind, false, opts.scheduler !== undefined ? names : undefined, opts.program)
    if (p.cells.size > 0 || p.callbacks.length > 0) return p
  }
  return undefined
}

/** Bind each signal declaration, lower its derive and update bodies, and project a scheduler model. */
export const extractSignalGraph = async (source: string, opts: SignalExtractOptions = {}): Promise<SignalExtractResult> => {
  const ts = await loadTypeScript()
  if (ts === undefined) return empty(opts)
  const fileName = opts.fileName ?? opts.sourceFile?.fileName ?? "signals.ts"
  const supplied = opts.program?.getSourceFile(fileName) ?? opts.sourceFile
  const sf = supplied?.text === source ? supplied : await parseSourceFile(ts, fileName, source)
  const program = await discover(ts, sf, opts)
  if (!program) return empty(opts)
  const framework = program.bindings.framework as SupportedFramework
  const labels = labelIds(program)
  const issues: SignalFinding[] = []
  const values = await initial(program, labels, issues)
  const dependency = sourceDependencyModel(program)
  const nodes = makeNodes(program, labels, values, issues, dependency)
  const extractedUpdates = opts.updates ?? (await collectUpdates(program, labels, values, issues))
  const setterToSignal: Record<string, string> = {}
  await walkReactiveAst(ts, program.bindings.sf, async (n: TsNode) => {
    if (!ts.isIdentifier(n)) return
    const key = await program.bindings.key(n)
    const id = key !== undefined ? program.setters.get(key) : undefined
    if (id !== undefined) setterToSignal[n.text] = subject(labels, id)
  })
  for (const cycle of await analyzeReactiveCycles(program)) {
    if (cycle.decision.status === "proved") continue
    issues.push({
      code: cycle.decision.status === "refuted" ? "signal-cycle" : "signal-model-incomplete",
      severity: cycle.decision.status === "refuted" ? "error" : "inconclusive",
      nodeId: cycle.subject,
      message: cycle.decision.detail,
      ...(cycle.decision.counterexample !== undefined ? { counterexample: cycle.decision.counterexample } : {}),
    })
  }
  const graph: SignalGraph = {
    scheduler: useScheduler(framework, opts),
    nodes,
    updates: extractedUpdates,
    ...(opts.invariants !== undefined ? { invariants: opts.invariants } : {}),
  }
  dependencyEvidence.set(graph, { model: dependency, labels })
  return { graph, framework, setterToSignal, extractedUpdates, ...(issues.length > 0 ? { incomplete: issues } : {}) }
}

/** Analyze one lowered program with explicit signal graph traversal and scheduler replay. */
export const verifySignalSource = async (source: string, opts: SignalExtractOptions = {}): Promise<{ readonly extracted: SignalExtractResult; readonly report: SignalReport }> => {
  const extracted = await extractSignalGraph(source, opts)
  const report = await verifySignalGraph(extracted.graph)
  const evidence = dependencyEvidence.get(extracted.graph)
  const derivedCycles = report.findings.some((f) => f.code === "signal-cycle" || f.code === "dynamic-signal-cycle")
  const checkedCycles = evidence !== undefined && derivedCycles ? await decideSourceDependencyCycles(evidence.model, (key) => subject(evidence.labels, key), opts) : []
  const graphFindings = evidence !== undefined && derivedCycles ? report.findings.filter((f) => f.code !== "signal-cycle" && f.code !== "dynamic-signal-cycle") : report.findings
  const findings = [...graphFindings, ...checkedCycles, ...(extracted.incomplete ?? [])]
  return {
    extracted,
    report: {
      ...report,
      findings,
      ok: findings.every((f) => f.severity === "warn"),
      complete: extracted.framework !== "unknown" && report.complete && !findings.some((f) => f.severity === "inconclusive"),
    },
  }
}

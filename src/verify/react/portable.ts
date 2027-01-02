import { flatMapAsync } from "../../lang/ts/async"
import { loadTypeScript } from "../ast-utils"
import { createDataflowProgram, type DataflowProgram } from "../ts-dataflow"
import type { DecisionOptions, ReactSmtRunner } from "./fp"
import type { ProofLevel, TrustBoundaryItem } from "../../receipt"
import { findComponents, isNonReact } from "./bindings"
import { checkDependencies } from "./dependencies"
import { requestMember, deferredRequestCall } from "./request-host"
import { checkResponseOrder } from "./async-race"
import { checkBatches, checkEffectsLifecycle } from "./effect-checks"
import { mergeChecks, ReactEvidence, weakestLevel, findPathWitness } from "./evidence"
import { applyBatch, commit, initialize, renderUntilCommit as render, RERENDER_LIMIT, withTask, type CommittedOutcome, type Rendered } from "./lifecycle"
import { hasOpaque } from "./values"
import { finding, fork, type Component, type Outcome, type RunState, type Runtime, type Value, ReactExplorationLimit } from "./model"
import { checkHooks, checkRefs, checkSnapshots, compareReturnedLists, hasMaterializedList, eventRuns, visitListOutput } from "./render-checks"
import { searchResponseWitness } from "./response-search"
import { stringifyReactResponseScenario } from "./response-replay"
import { searchEffectWitness, describeScenario } from "./effect-search"
import { checkTermination } from "./termination"
import { checkTree } from "./tree-check"
import type { EffectTerminationLattice, ReactRuleCheck, ReactTreeOptions, ReactTreeReport, ReactVerificationReport, ReactVerifyOptions } from "./types"

export type {
  EffectTerminationLattice,
  HookSummary,
  ReactEffectKind,
  ReactFinding,
  ReactFindingCode,
  ReactRuleCheck,
  ReactTreeComponentSource,
  ReactTreeOptions,
  ReactTreeReport,
  ReactVerificationReport,
  ReactVerifyOptions,
} from "./types"

type Options = ReactVerifyOptions & DecisionOptions
export type ReactComponentAnalysisOptions = Omit<Options, "runSmt"> & {
  readonly sourceFile?: import("../../lang/ts").SourceFile
  readonly program?: DataflowProgram
}
export type ReactTreeAnalysisOptions = ReactTreeOptions &
  Omit<DecisionOptions, "runSmt"> & {
    readonly program?: DataflowProgram
    readonly compositionOnly?: boolean
  }
const DEFAULT_REACT_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "React renderer and host resource contracts",
    reason: "The model uses React's ordered setter queue, Object.is bailouts, stable render inputs during a cascade, and known timer, subscription, and AbortSignal contracts.",
    mitigation: "Supply component sources and exercise runtime resource adapters when their contracts differ.",
  },
  {
    surface: "Input values and component composition",
    reason:
      "The model treats declared primitive props and plain data fields as immutable for one render. List items keep their intrinsic field values under reorder; application-assigned IDs must be unique.",
    mitigation: "Supply a closed source tree and use stable item identities.",
  },
  {
    surface: "Opaque code and asynchronous scheduling",
    reason:
      "Opaque callbacks, dynamic children, and executions beyond the path or scheduling bounds can leave rule obligations incomplete. User-provided hook summaries are assumptions.",
    mitigation: "Supply callback bodies or runtime evidence for unresolved boundaries.",
  },
]

const noTermination = (): EffectTerminationLattice => ({ status: "inconclusive", reason: "unresolved-cycle", level: "unverified", cycle: [] })
const reportLevel = (checked: readonly ReactRuleCheck[]): ProofLevel =>
  checked.length === 0 ? "unverified" : checked.slice(1).reduce((best, next) => weakestLevel(best, next.level), checked[0]!.level)

const emptyReport = (name: string, incomplete: boolean, reason?: string): ReactVerificationReport => ({
  ok: !incomplete,
  inconclusive: incomplete,
  component: name,
  proofLevel: "unverified",
  effectsUsed: [],
  termination: noTermination(),
  checked: [],
  findings: reason === undefined ? [] : [{ component: name, code: "opaque-hook-unmodeled", severity: "inconclusive", level: "unverified", line: 1, message: reason }],
  receipts: [],
  trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
})

const runtime = (program: DataflowProgram, component: Component, options: ReactVerifyOptions): Runtime => ({
  program,
  component,
  options,
  adapter: { member: requestMember, call: deferredRequestCall },
  global: { id: 0 },
  scopeIds: new WeakMap(),
})

const componentReport = async (base: Runtime, opts: Options): Promise<ReactVerificationReport> => {
  // Honour an explicit caller budget across the ordinary traversal and
  // any subsequent searches for a concrete environment.
  const rt = opts.maxStateCells === undefined ? base : { ...base, work: { remaining: opts.maxStateCells, signal: opts.signal } }
  let ordinary: ReactVerificationReport
  try {
    ordinary = await exploreComponent(rt, opts)
  } catch (err) {
    if (!(err instanceof ReactExplorationLimit)) throw err
    ordinary = emptyReport(rt.component.name, true, err.message)
  }
  if (!ordinary.findings.some((f) => f.code === "async-unmount-race" && f.severity === "error")) {
    const found = await searchResponseWitness(rt)
    if (found) {
      const { scenario, report } = found
      const replay = stringifyReactResponseScenario(scenario)
      const ruleId = "react/async-unmount-race"
      const checked = mergeChecks([ordinary.checked, [{ ruleId, count: report.traces.length, level: "bounded-model-checked" }]])
      const assumptions =
        "This schedule assumes independently completing provider responses for the observed arguments. It covers one update and two competing requests, at most 8 continuations per request and 96 transitions."
      const findings = report.findings.map((f) => ({
        ...f,
        severity: "warning" as const,
        counterexample: [f.counterexample, assumptions, "React response replay " + replay].join("\n"),
      }))
      const locations = new Set(findings.map((f) => [f.fileName, f.line, f.column].join(":")))
      ordinary = {
        ...ordinary,
        checked,
        proofLevel: reportLevel(checked),
        responseScenarios: [scenario],
        findings: [
          ...ordinary.findings.filter((f) => !(f.code === "async-unmount-race" && f.severity === "info" && locations.has([f.fileName, f.line, f.column].join(":")))),
          ...findings,
        ],
        trustBoundary: [
          ...ordinary.trustBoundary,
          {
            surface: "Response order for " + rt.component.name + " in " + rt.component.node.getSourceFile().fileName,
            reason: assumptions,
            mitigation: "Check the provider contracts. Use parseReactResponseScenario and verifyReactResponseScenario to replay the supplied inputs.",
          },
        ],
      }
    }
  }
  if (ordinary.termination.status === "fail") return ordinary
  const witness = await searchEffectWitness(rt, opts)
  if (!witness) return ordinary
  const { scenario, report } = witness
  const ruleId = "react/effect-termination"
  const checked = mergeChecks([ordinary.checked, [{ ruleId, count: 1, level: "bounded-model-checked" }]])
  const assumptions = describeScenario(scenario)
  const findings = report.findings.filter((f) => f.code === "effect-infinite-loop").map((f) => ({ ...f, counterexample: [f.counterexample, assumptions].join("\n") }))
  const refutedComponents = new Set(findings.map((f) => f.component))
  const retained = ordinary.findings.filter((f) => !(f.code === "effect-cycle-unresolved" && f.severity === "inconclusive" && refutedComponents.has(f.component)))
  return {
    ...ordinary,
    ok: false,
    checked,
    proofLevel: reportLevel(checked),
    termination: report.termination,
    effectScenarios: [scenario],
    findings: [...retained, ...findings],
    receipts: [...ordinary.receipts, ...report.receipts],
    trustBoundary: [
      ...ordinary.trustBoundary,
      {
        surface: "External values for " + rt.component.name + " in " + rt.component.node.getSourceFile().fileName,
        reason: "The counterexample requires " + scenario.name + ". External provider behavior is an explicit assumption.",
        mitigation: "Replay the attached environment with verifyReactEffectScenario and check provider contracts.",
      },
    ],
  }
}
const exploreComponent = async (base: Runtime, opts: Options): Promise<ReactVerificationReport> => {
  const evidence = new ReactEvidence()
  const renderLoops: EffectTerminationLattice[] = []
  const rt: Runtime = {
    ...base,
    captureDependencies: true,
    onRenderLimit: (state, update) => {
      const guards = [...state.choices.values()]
      const witness = findPathWitness(guards)
      if (!witness || guards.some((c) => hasOpaque(c.test)) || [...state.gaps.values()].some((g) => !g.rule || g.rule === "react/effect-termination")) {
        const reason = "A render retry path reached the limit without a complete input replay."
        evidence.incomplete("react/effect-termination", reason)
        evidence.add(finding(base, update.node, "effect-cycle-unresolved", "inconclusive", reason, "unverified"))
        return
      }
      const counterexample = `${witness.inputs || "Mounted render"}: ${RERENDER_LIMIT + 1} render-phase batches scheduled without a commit.`
      evidence.checked("react/effect-termination", 1, "bounded-model-checked")
      evidence.add(
        finding(
          base,
          update.node,
          "effect-infinite-loop",
          "error",
          `Render-phase updates exceed the React limit of ${RERENDER_LIMIT} retries.`,
          "bounded-model-checked",
          counterexample
        )
      )
      renderLoops.push({ status: "fail", reason: "bmc-counterexample", level: "bounded-model-checked", depth: RERENDER_LIMIT + 1, cycle: [update.slot], counterexample })
    },
  }
  const rendered: { readonly state: RunState; readonly render: Rendered }[] = []
  const starts: CommittedOutcome[] = []
  for (const initialized of await initialize(rt)) {
    if (initialized.kind !== "done") {
      evidence.incomplete("react/hook-order", "module initialization did not complete")
      continue
    }
    for (const entry of await render(rt, initialized.state)) {
      evidence.gaps([entry.state], ["react/hook-order", "react/ref-purity", "react/unstable-list-key", "react/sync-external-store-stability"])
      if (entry.kind !== "done") {
        evidence.incomplete("react/hook-order", "render did not complete")
        continue
      }
      rendered.push({ state: entry.state, render: entry.value })
      for (const installed of await commit(rt, fork(entry.state), entry.value)) {
        if (installed.kind === "done") starts.push({ state: installed.state, commit: installed.value })
        else {
          evidence.incomplete("react/effect-termination", "effect setup did not complete")
          evidence.incomplete("react/strict-mode-idempotency", "effect setup did not complete")
        }
      }
    }
  }
  if (rendered.length === 0 && evidence.findings.length)
    return {
      ...emptyReport(rt.component.name, !renderLoops.length),
      ok: false,
      termination: renderLoops[0] ?? noTermination(),
      proofLevel: reportLevel(evidence.report),
      checked: evidence.report,
      findings: evidence.findings,
    }
  if (rendered.length === 0) return emptyReport(rt.component.name, true, "No complete React render path was available.")
  const renders = rendered.map((p) => ({ state: p.state, ...p.render }))
  for (const path of renders) {
    await checkRefs(rt, evidence, path)
    await checkSnapshots(rt, evidence, path)
    visitListOutput(rt, evidence, path.output, path.state)
  }
  const events = await flatMapAsync(renders, async (p) => await eventRuns(rt, p))
  const eventRenders: { state: RunState; output: Rendered["output"]; args: Rendered["args"] }[] = []
  const reactiveStarts: CommittedOutcome[] = []
  for (const origin of starts)
    for (const event of await eventRuns(rt, { state: origin.state, output: origin.commit.output }, true)) {
      const paths = [
        event,
        ...(await flatMapAsync(
          event.state.deferred.filter((t) => t.causal),
          async (t) => await withTask(event.state, t, "callback")
        )),
      ]
      for (const path of paths) {
        if (path.kind !== "done" || path.state.updates.length === 0 || eventRenders.length >= 60) continue
        for (const next of await applyBatch(rt, fork(path.state), false)) {
          if (next.kind !== "done" || next.value.changed.length === 0) continue
          for (const row of await render(rt, next.state, origin.commit.args)) {
            if (row.kind !== "done") continue
            eventRenders.push({ state: fork(row.state), ...row.value })
            for (const installed of await commit(rt, row.state, row.value, origin.commit.installed)) {
              if (installed.kind === "done") reactiveStarts.push({ state: installed.state, commit: installed.value })
            }
          }
        }
      }
    }
  if (eventRenders.length >= 60) evidence.incomplete("react/hook-order", "event-driven rerender paths exceeded the analysis bound")
  const termination = await checkTermination(
    rt,
    opts,
    evidence,
    [...starts, ...reactiveStarts].map((x) => ({ ...x, state: fork(x.state) }))
  )
  const rerenders = termination.renders.filter((p): p is Extract<Outcome<Rendered>, { kind: "done" }> => p.kind === "done").map((p) => ({ state: p.state, ...p.value }))
  const knownRenders = [...renders, ...eventRenders, ...rerenders]
  const commits = [...starts, ...reactiveStarts, ...termination.commits]
  await checkResponseOrder(rt, evidence, starts, commits)
  await checkEffectsLifecycle(rt, evidence, commits)
  const batchReceipts = await checkBatches(rt, opts, evidence, [...commits.map((x) => x.state), ...events.map((e) => e.state)])
  for (const path of [...eventRenders, ...rerenders]) {
    await checkRefs(rt, evidence, path)
    await checkSnapshots(rt, evidence, path)
    visitListOutput(rt, evidence, path.output, path.state)
  }
  const parentUpdates: { state: RunState; output: Value }[] = []
  for (const { state } of starts) {
    if (!state.hooks.length && !renders.some((p) => p.state.hooks.length) && !hasMaterializedList(state.view)) continue
    const update = fork(state)
    update.updates = []
    for (const next of await render(rt, update)) {
      if (next.kind !== "done") {
        evidence.incomplete("react/hook-order", "a parent update could not finish rendering")
        continue
      }
      evidence.gaps([next.state], ["react/hook-order"])
      parentUpdates.push({ state: next.state, output: next.value.output })
    }
  }
  const updatePaths = [...knownRenders, ...parentUpdates]
  checkHooks(rt, evidence, updatePaths)
  const depsReceipts = await checkDependencies(rt, evidence, updatePaths, opts)
  await compareReturnedLists(rt, evidence, updatePaths)
  const checked = evidence.report
  const findings = evidence.findings
  const effectResult = checked.find((c) => c.ruleId === "react/effect-termination")
  const term = termination.termination.status === "proved" && (effectResult?.incomplete === true || effectResult === undefined) ? noTermination() : termination.termination
  return {
    ok: !findings.some((f) => f.severity === "error"),
    inconclusive: checked.some((c) => c.incomplete === true) || findings.some((f) => f.severity === "inconclusive"),
    component: rt.component.name,
    proofLevel: reportLevel(checked),
    effectsUsed: [...new Set([...renders, ...starts].flatMap((x) => [...x.state.effectsUsed]))],
    termination: renderLoops[0] ?? term,
    checked,
    findings,
    receipts: [...batchReceipts, ...depsReceipts, ...termination.receipts],
    trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
  }
}

/** Lower a component module and check the reachable render and effect transitions. */
export const verifyReactComponent = async (source: string, opts: ReactComponentAnalysisOptions = {}, runSmt?: ReactSmtRunner): Promise<ReactVerificationReport> => {
  const ts = await loadTypeScript()
  const name = opts.fileName ?? opts.sourceFile?.fileName ?? "component.tsx"
  if (ts === undefined || opts.signal?.aborted === true) return emptyReport(name, true, ts === undefined ? "TypeScript is unavailable." : "React verification was cancelled.")
  const program = opts.program?.getSourceFile(name)?.text === source ? opts.program : await createDataflowProgram(ts, [{ path: name, code: source }])
  const sf = program.getSourceFile(name)
  if (sf === undefined) return emptyReport(name, true, "The component module could not be parsed.")
  if (isNonReact(program, sf)) return emptyReport(name, false)
  const components = await findComponents(program, sf)
  if (components.length === 0) return opts.program ? emptyReport(name, false) : emptyReport(name, true, "No React component was found in the input module.")
  const reports: ReactVerificationReport[] = []
  const analysis = { ...opts, ...(runSmt !== undefined ? { runSmt } : {}) }
  for (const comp of components) reports.push(await componentReport(runtime(program, comp, analysis), analysis))
  if (reports.length === 1) return reports[0]!
  const checked = mergeChecks(reports.map((r) => r.checked))
  return {
    ok: reports.every((r) => r.ok),
    inconclusive: reports.some((r) => r.inconclusive),
    component: reports.map((r) => r.component).join(", "),
    proofLevel: reportLevel(checked),
    effectsUsed: [...new Set(reports.flatMap((r) => r.effectsUsed))],
    termination:
      reports.find((r) => r.termination.status === "fail")?.termination ??
      reports.find((r) => r.termination.status === "inconclusive")?.termination ??
      reports[0]?.termination ??
      noTermination(),
    checked,
    findings: reports.flatMap((r) => r.findings),
    receipts: reports.flatMap((r) => r.receipts),
    responseScenarios: reports.flatMap((r) => r.responseScenarios ?? []),
    effectScenarios: reports.flatMap((r) => r.effectScenarios ?? []),
    trustBoundary: [...new Map(reports.flatMap((r) => r.trustBoundary.map((b) => [b.surface, b] as const))).values()],
  }
}

/** Check provider identity and dominance from the supplied root's rendered output. */
export const verifyReactTree = async (opts: ReactTreeAnalysisOptions, runSmt?: ReactSmtRunner): Promise<ReactTreeReport> => {
  const ts = await loadTypeScript()
  const evidence = new ReactEvidence()
  const reports: ReactVerificationReport[] = []
  if (ts !== undefined) {
    const files = opts.components.map((c) => ({ path: c.fileName ?? `${c.name}.tsx`, code: c.source }))
    const program =
      opts.program !== undefined && files.every((file) => opts.program?.getSourceFile(file.path)?.text === file.code) ? opts.program : await createDataflowProgram(ts, files)
    const components = await flatMapAsync(files, async (file) => {
      const sf = program.getSourceFile(file.path)
      return sf === undefined ? [] : await findComponents(program, sf)
    })
    const roots = components.filter((c) => c.name === opts.rootComponent)
    if (roots.length === 1) {
      try {
        await checkTree(runtime(program, roots[0]!, opts), components, evidence)
      } catch (err) {
        if (err instanceof ReactExplorationLimit) evidence.incomplete("react/provider-key-composition", err.message)
        else throw err
      }
    } else evidence.incomplete("react/provider-key-composition", roots.length === 0 ? "Root component was not supplied." : "Root component name is ambiguous.")
    if (opts.compositionOnly !== true) {
      const analysis = { ...opts, ...(runSmt !== undefined ? { runSmt } : {}) }
      for (const comp of components) reports.push(await componentReport(runtime(program, comp, analysis), analysis))
    }
  } else evidence.incomplete("react/provider-key-composition", "TypeScript is unavailable.")
  const checked = mergeChecks([evidence.report, ...reports.map((r) => r.checked)])
  const findings = [...reports.flatMap((r) => r.findings), ...evidence.findings]
  return {
    ok: !findings.some((f) => f.severity === "error"),
    inconclusive: checked.some((c) => c.incomplete === true) || reports.some((r) => r.inconclusive),
    rootComponent: opts.rootComponent,
    proofLevel: reportLevel(checked),
    components: reports,
    checked,
    findings,
    trustBoundary: DEFAULT_REACT_TRUST_BOUNDARY,
  }
}

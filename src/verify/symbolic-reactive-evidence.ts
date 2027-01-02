import { fixedPointPaths } from "./symbolic-reactive-fixed-point"
import { readFloatBindings } from "./float-bindings"
import { all, any, constOf, encodeTerms, evalTerm, type Term } from "./auto-proof/float-terms"
import { reactiveFootprint } from "./symbolic-reactive-effects"
import { getReactiveCycleDecision, getReactiveFixedPoint, type CycleDecision } from "./symbolic-reactive-cycle"
import { createPathModel, initializePath, invokePath } from "./symbolic-reactive-paths"
import { copyPath, symbol, type Flow, type PathEvent, type PathModel, type PathState } from "./symbolic-reactive-path-state"
import { pathValue, unknown, type PathValue } from "./symbolic-reactive-path-values"
import type { ReactiveFunction, ReactiveProgram } from "./symbolic-reactive-program"
import { releaseSubscription, rxStream } from "./symbolic-reactive-rx"
import { currentTickWrites } from "./symbolic-reactive-tick"
import { deferredWatchDecision } from "./symbolic-reactive-deferred"
import { vueWatchRacePaths } from "./symbolic-reactive-race"
import type { SmtRunOptions } from "./smt"

export interface ReactiveCheck {
  readonly kind: "purity" | "async-boundary" | "cleanup" | "watch-race" | "reference-update"
  readonly program: ReactiveProgram
  readonly fn: ReactiveFunction
  readonly args?: readonly PathValue[]
  readonly referenceRule?: "svelte-raw" | "angular-input" | "angular-signal"
  readonly onlyHooks?: boolean
  readonly watchEffect?: boolean
  readonly ownerEntry?: boolean
  readonly ownerPrefix?: ReactiveFunction
  readonly ownerDestroy?: ReactiveFunction
  readonly repeatableEntry?: boolean
}
export type ReactiveDecisionOptions = Pick<SmtRunOptions, "signal" | "timeoutMs" | "cache" | "z3Path"> & {
  readonly skipSmt?: boolean
  readonly solve?: typeof import("./smt").runZ3Smt2
}

const rules = new WeakMap<object, ReactiveCheck>()
export const setReactiveCheck = (obligation: object, check: ReactiveCheck): void => {
  rules.set(obligation, check)
}
export const getReactiveCheck = (obligation: object): ReactiveCheck | undefined => rules.get(obligation)

interface Issue {
  readonly facts: readonly Term[]
  readonly message: string
  readonly assumptions?: readonly string[]
}
export interface ReactivePathEvidence {
  readonly paths: readonly Flow[]
  readonly violations: readonly Issue[]
  readonly incomplete: readonly Issue[]
}

const firstWrite = (program: ReactiveProgram, e: readonly PathEvent[]): string | undefined => {
  for (const event of e) {
    if (event.kind === "write") return program.cells.get(event.target)?.subject ?? event.target
    if (event.kind === "mutation" && event.targetCells.length > 0) {
      const id = event.targetCells[0]!
      return program.cells.get(id)?.subject ?? id
    }
  }
  return undefined
}
const afterAwait = (e: readonly PathEvent[], onlyHooks: boolean): string | undefined => {
  let suspended = false
  for (const event of e) {
    if (event.kind === "await") suspended = true
    if (suspended && !onlyHooks && event.kind === "read" && !event.deliberatelyUntracked) return event.target
    if (suspended && (event.kind === "hook" || event.kind === "register")) return event.name
  }
  return undefined
}

const teardown = (m: PathModel, paths: readonly Flow[], check: ReactiveCheck): readonly Flow[] =>
  paths.flatMap((path) => {
    if (path.completion === "stop") return [path]
    const s = copyPath(path.state)
    s.suspended = false
    if (check.program.bindings.framework === "angular") {
      // DestroyRef is bound to the owning component. Automatic subscriptions
      // are disposed at owner destruction, independent of callback registration order.
      for (const id of [...s.managed]) releaseSubscription(s, id)
    }
    const hooks = [...s.cleanups]
    if (check.program.bindings.framework === "svelte" && check.fn.async !== true && path.value.kind === "closure") hooks.push(path.value)
    let current: readonly Flow[] = [{ state: s, value: path.value }]
    for (const hook of hooks) {
      current = current.flatMap((flow) => (flow.completion === "stop" ? [flow] : invokePath(m, flow.state, hook.fn, [], hook.frame)))
    }
    return current
  })

export const modeledArguments = (m: PathModel, fn: ReactiveFunction) =>
  fn.params.map((p, i): PathValue => {
    const type = fn.paramTypes?.[i]
    if (type === "event-target") return { kind: "event-target", id: m.nextId++ }
    if (type === "observable") return rxStream(m)
    if (type === "destroy-ref") return { kind: "destroy-ref", id: 0 }
    return type === "boolean" || type === "number"
      ? symbol(m, `arg:${p}`, type === "boolean" ? "Bool" : "Float64", p.split(":").at(-1) ?? p)
      : { kind: "unknown" as const, valueId: `arg:${p}`, reason: "Opaque callback argument" }
  })

const runPaths = (check: ReactiveCheck): readonly Flow[] => {
  if (check.kind === "watch-race") return vueWatchRacePaths(check.program, check.fn, check.watchEffect === true)
  const model = createPathModel(check.program)
  model.angularOwner = check.program.bindings.framework === "angular"
  const initial = initializePath(model)
  let prefixes: readonly Flow[] = [{ state: initial, value: pathValue(undefined) }]
  if (check.ownerPrefix !== undefined) prefixes = invokePath(model, initial, check.ownerPrefix, modeledArguments(model, check.ownerPrefix))
  model.angularOwner = check.ownerEntry === true
  const entered = prefixes.flatMap((r) => (r.completion === undefined ? invokePath(model, r.state, check.fn, check.args ?? modeledArguments(model, check.fn)) : [r]))
  const paths =
    check.repeatableEntry === true
      ? [
          ...entered,
          ...entered.flatMap((p) => (p.completion === undefined ? invokePath(model, copyPath(p.state), check.fn, check.args ?? modeledArguments(model, check.fn)) : [p])),
        ]
      : entered
  if (check.kind !== "cleanup") return paths
  const destroyed = check.ownerDestroy === undefined ? paths : paths.flatMap((p) => (p.completion === "stop" ? [p] : invokePath(model, p.state, check.ownerDestroy!, [])))
  return teardown(model, destroyed, check)
}

const subjectFor = (program: ReactiveProgram, id: string): string => program.cells.get(id)?.subject ?? id

const issueAt = (check: ReactiveCheck, s: PathState): string | undefined => {
  switch (check.kind) {
    case "purity": {
      const write = firstWrite(check.program, s.events)
      return write !== undefined ? `Evaluation writes reactive state "${write}".` : undefined
    }
    case "async-boundary": {
      const action = afterAwait(s.events, check.onlyHooks === true)
      return action !== undefined ? `After suspension, "${subjectFor(check.program, action)}" executes without the original reactive scope.` : undefined
    }
    case "cleanup": {
      if (s.unknown.length > 0) return undefined
      const live = [...s.live.values()]
      return live.length > 0 ? `At teardown, ${live.length} acquired resource(s) remain active (${live.join(", ")}).` : undefined
    }
    case "reference-update": {
      if (s.unknown.length > 0) return undefined
      const missed = new Map<string, string>()
      for (const event of s.events) {
        if (event.kind === "mutation") {
          for (const id of event.targetCells) {
            if (check.program.cells.get(id)?.referenceRule === check.referenceRule) missed.set(id, event.name)
          }
        }
        if (event.kind === "notify") missed.delete(event.target)
      }
      const first = [...missed][0]
      return first !== undefined ? `"${subjectFor(check.program, first[0])}" is changed by ${first[1]} without a reference update on this path.` : undefined
    }
    case "watch-race": {
      const stale = s.events.find((event) => event.kind === "stale-write")
      return stale?.kind === "stale-write" ? `The original watcher resumes and writes "${subjectFor(check.program, stale.target)}" after a newer run starts.` : undefined
    }
  }
}

export const collectReactivePathEvidence = (check: ReactiveCheck, paths: readonly Flow[] = runPaths(check)): ReactivePathEvidence => {
  const violations: Issue[] = []
  const incomplete: Issue[] = []
  for (const { state, value } of paths) {
    const asyncReturnedCleanup = check.kind === "async-boundary" && check.program.bindings.framework === "svelte" && check.fn.async === true && value.kind === "closure"
    const message = asyncReturnedCleanup ? "An async effect returns a Promise rather than registering a synchronous cleanup function." : issueAt(check, state)
    if (message !== undefined) {
      const assumptions = check.kind === "watch-race" && state.unknown.length > 0 ? [...new Set(state.unknown)] : undefined
      violations.push({ facts: state.facts, message, ...(assumptions !== undefined ? { assumptions } : {}) })
    }
    for (const reason of state.unknown) incomplete.push({ facts: state.facts, message: reason })
  }
  return { paths, violations, incomplete }
}

interface Feasible {
  readonly status: "sat" | "unsat" | "unknown"
  readonly level: "smt-proved" | "model-checked" | "unverified"
  readonly issue?: Issue
  readonly model?: string
}

const decideIssues = async (issues: readonly Issue[], ruleId: string, opts: ReactiveDecisionOptions): Promise<Feasible> => {
  const candidates = issues.filter((i) => constOf(all(i.facts)) !== false)
  const always = candidates.find((i) => constOf(all(i.facts)) === true)
  if (always !== undefined) return { status: "sat", level: "model-checked", issue: always }
  if (candidates.length === 0) return { status: "unsat", level: "model-checked" }
  if (!opts.solve || opts.skipSmt || opts.signal?.aborted) return { status: "unknown", level: "unverified", issue: candidates[0]! }
  const encoded = encodeTerms([], any(candidates.map((i) => all(i.facts))))
  const { solve, ...limits } = opts
  const res = await solve(encoded.script(), { ...limits, ruleId, logic: "QF_FP" })
  if (res.status === "unsat" && !encoded.refuteOnly) return { status: "unsat", level: "smt-proved" }
  if (res.status === "sat") {
    const bindings = readFloatBindings(res.model ?? "", "")
    const replayed = candidates.find((i) => i.facts.every((t) => evalTerm(t, bindings) === true))
    if (replayed !== undefined) {
      const model = [...encoded.symbols.values()]
        .flatMap((t) => {
          const v = bindings.get(t.id)
          return v === undefined ? [] : [`${t.label} = ${Object.is(v, -0) ? "-0" : String(v)}`]
        })
        .join(", ")
      return { status: "sat", level: "smt-proved", issue: replayed, ...(model !== "" ? { model } : {}) }
    }
  }
  return { status: "unknown", level: "unverified", issue: candidates[0]! }
}

export const decideReactiveEvidence = async (evidence: ReactivePathEvidence, ruleId: string, opts: ReactiveDecisionOptions, property: string): Promise<CycleDecision> => {
  if (opts.signal?.aborted) return { status: "unknown", level: "unverified", detail: "Verification was interrupted." }
  if (evidence.paths.length === 0) return { status: "unknown", level: "unverified", detail: "No executable entry path was established." }
  const bad = await decideIssues(evidence.violations, ruleId, opts)
  if (bad.status === "sat" && bad.issue !== undefined) {
    const assumed = bad.issue.assumptions?.length ? ` (assuming external call(s) resolve: ${bad.issue.assumptions.join("; ")})` : ""
    return {
      status: "refuted",
      level: bad.level,
      detail: `${bad.issue.message}${assumed}`,
      counterexample: `${bad.model === undefined ? bad.issue.message : `${bad.model}. ${bad.issue.message}`}${assumed}`,
    }
  }
  if (bad.status === "unknown") return { status: "unknown", level: "unverified", detail: "The solver did not decide the violation path or replay its witness." }
  const incomplete = await decideIssues(evidence.incomplete, ruleId, opts)
  if (incomplete.status !== "unsat")
    return {
      status: "unknown",
      level: "unverified",
      detail: incomplete.issue?.message ?? "A potentially reachable path has no complete model.",
    }
  const level = bad.level === "smt-proved" || incomplete.level === "smt-proved" ? "smt-proved" : "model-checked"
  return { status: "proved", level, detail: `${property} Checked ${evidence.paths.length} lowered path(s).` }
}

export const decideReactiveObligation = async (obligation: object, ruleId: string, opts: ReactiveDecisionOptions): Promise<CycleDecision | undefined> => {
  if (opts.signal?.aborted) return { status: "unknown", level: "unverified", detail: "Verification was interrupted." }
  const cycle = getReactiveCycleDecision(obligation)
  if (cycle !== undefined) {
    const fixed = getReactiveFixedPoint(obligation)
    if (cycle.status === "unknown" && fixed !== undefined) {
      const candidate = await decideReactiveEvidence(
        fixedPointPaths(fixed),
        ruleId,
        opts,
        "The isolated callback reaches a fixed point by its second execution for every modeled input."
      )
      if (candidate.status === "proved") return candidate
    }
    return cycle
  }
  const check = getReactiveCheck(obligation)
  if (check === undefined) return undefined
  if (check.kind === "watch-race" && !check.watchEffect) {
    const issue = currentTickWrites(check.program, check.fn) ?? (await deferredWatchDecision(check.program, check.fn))
    if (issue) return issue
  }
  const property =
    check.kind === "purity"
      ? "Evaluation performs no reactive writes."
      : check.kind === "async-boundary"
        ? "All tracked accesses and registrations occur in the original synchronous scope."
        : check.kind === "cleanup"
          ? "Teardown releases every modeled resource acquired on each path."
          : check.kind === "reference-update"
            ? "Every modeled in-place content change is followed by a changed object reference before observation."
            : "A superseded callback cannot post a stale write in the modeled schedule."
  return decideReactiveEvidence(collectReactivePathEvidence(check), ruleId, opts, property)
}

export const previewReactiveCheck = (check: ReactiveCheck): { readonly safe: boolean; readonly relevant: boolean; readonly message: string } => {
  const evidence = collectReactivePathEvidence(check)
  const e = evidence.violations.find((issue) => constOf(all(issue.facts)) !== false)
  const relevant =
    check.kind === "cleanup"
      ? evidence.paths.some((p) => p.state.events.some((event) => event.kind === "acquire"))
      : check.kind === "async-boundary"
        ? evidence.paths.some((p) => p.state.events.some((event) => event.kind === "await"))
        : check.kind === "reference-update"
          ? evidence.paths.some((p) =>
              p.state.events.some(
                (event) =>
                  (event.kind === "mutation" && event.targetCells.some((id) => check.program.cells.get(id)?.referenceRule === check.referenceRule)) ||
                  (event.kind === "notify" && check.program.cells.get(event.target)?.referenceRule === check.referenceRule)
              )
            )
          : check.kind === "watch-race"
            ? evidence.paths.some((p) => p.state.events.some((event) => event.kind === "await") && p.state.events.some((event) => event.kind === "write"))
            : true
  return { safe: e === undefined && evidence.incomplete.length === 0, relevant, message: e?.message ?? "Checks lowered reactive callback paths." }
}

export const cleanupCallbackArgument: PathValue = { kind: "cleanup-argument" }
export const absentCallbackArgument = pathValue(undefined)

export interface SourceReactiveCheck {
  readonly site: import("./symbolic-reactive-program").ReactiveCallback
  readonly check: ReactiveCheck
}

export const reactiveSourceChecks = (program: ReactiveProgram): readonly SourceReactiveCheck[] => {
  const out: SourceReactiveCheck[] = []
  for (const site of program.callbacks) {
    const { fn } = site
    const footprint = reactiveFootprint(program, fn)
    if (site.kind === "derived") out.push({ site, check: { kind: "purity", program, fn } })
    const fw = program.bindings.framework
    const effect = site.kind === "effect"
    const asynchronous = fn.async === true || footprint.hasAwait
    const ownerCheck = (fw === "solid" && (effect || site.kind === "derived")) || (fw === "svelte" && effect) || (fw === "vue" && (effect || site.kind === "watch"))
    const cleanupAt = effect ? 0 : 2
    const args =
      fw === "vue" && site.kind !== "derived" ? fn.params.map((_, i): PathValue => (i === cleanupAt ? cleanupCallbackArgument : unknown("Watcher source parameter"))) : undefined
    if (ownerCheck && asynchronous)
      out.push({ site, check: { kind: "async-boundary", program, fn, onlyHooks: fw === "vue" && site.kind === "watch", ...(args !== undefined ? { args } : {}) } })
    if ((fw === "solid" || fw === "svelte") && effect && (footprint.operations.has("acquire") || footprint.operations.has("listen") || footprint.operations.has("rxjs")))
      out.push({ site, check: { kind: "cleanup", program, fn } })
    if (fw === "vue" && site.kind !== "derived" && asynchronous && (footprint.writes.size > 0 || footprint.heapMutation || footprint.incomplete.length > 0)) {
      out.push({ site, check: { kind: "watch-race", program, fn, watchEffect: effect } })
    }
  }
  return out
}

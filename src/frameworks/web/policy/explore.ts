import { mapAsync } from "../../../lang/ts/async"
import type { Type } from "../../../lang/ts"
import type { AnalysisInput } from "../../../kernel/analysis"
import { Branch, Boundary, Decisions } from "../nav/model"
import { BrowserPromise, JavaScriptThrow, type Value } from "../nav/values"
import { isCallable } from "../nav/vm"
import { PolicyHost } from "./host"
import { location, type Issue, type Observation, type Rule } from "./model"
import type { PolicyOptions } from "./options"
import type { Plan, Project, Root } from "./source"
import { permits } from "./sandbox"

interface Replay {
  readonly plan: string
  readonly root: string | null
  readonly choices: readonly number[]
}

export interface Reachable extends Observation {
  readonly replay: Replay
}

interface Result {
  readonly rows: Reachable[]
  readonly issues: Issue[]
  readonly branch: Branch | undefined
}

const literals = async (host: PolicyHost, type: Type): Promise<Value[] | undefined> => {
  const { ts } = host.program
  const flags = type.flags
  if (flags & ts.TypeFlags.Boolean) return [false, true]
  if (flags & ts.TypeFlags.BooleanLiteral) return [(await host.program.checker.typeToString(type)) === "true"]
  if (flags & ts.TypeFlags.Undefined) return [undefined]
  if (flags & ts.TypeFlags.Null) return [null]
  if (type.isStringLiteral() || type.isNumberLiteral()) return [type.value]
  if (!type.isUnion()) return undefined
  const parts = await mapAsync(type.types, async (part) => await literals(host, part))
  if (parts.some((values) => values === undefined)) return undefined
  return [...new Set(parts.flat())]
}

const invoke = async (host: PolicyHost, root: Root): Promise<void> => {
  const args = await mapAsync(root.function.parameters, async (param) => {
    const values = await literals(host, await host.program.checker.getTypeAtLocation(param))
    if (values === undefined || values.length === 0 || values.length > 12 || param.dotDotDotToken)
      throw new Boundary("The exported entry needs a finite source input domain.", param)
    if (param.initializer && !values.includes(undefined)) values.push(undefined)
    return values[host.decisions.select(values.length, "input " + param.name.getText())]
  })
  const callable = root.binding === undefined ? host.vm.callable(root.function) : await host.vm.lookup(root.binding, host.vm.frame(root.binding.getSourceFile()))
  if (!isCallable(callable)) return
  if (host.options.activation.entries.has(root.name)) host.grant(`declared trusted activation before ${root.name}`)
  const result = await host.vm.invoke(callable, args, root.function)
  await host.queue.drain()
  if (result instanceof BrowserPromise && result.state !== "fulfilled") return
  const value = result instanceof BrowserPromise ? result.value : result
  await host.dom.mount(value)
  host.responseCookies(value, root.name, root.function)
}

const pendingIssues = (project: Project, plan: Plan, reason: string): Issue[] => {
  const first = new Map<Rule, Issue>()
  for (const candidate of plan.candidates) {
    if (!first.has(candidate.rule)) first.set(candidate.rule, { rule: candidate.rule, site: project.site(candidate.node), reason })
  }
  return [...first.values()]
}

const execute = async (
  project: Project,
  plan: Plan,
  root: Root | undefined,
  config: PolicyOptions,
  opts: AnalysisInput,
  active: ReadonlySet<Rule>,
  choices: readonly number[]
): Promise<Result> => {
  const replay = { plan: plan.path, root: root?.name ?? null, choices }
  const decisions = new Decisions(choices)
  const host = new PolicyHost(project.program, config, opts, active, decisions, project.site, plan.sourceSite, project.paths, plan.document?.html)
  let branch: Branch | undefined
  const issues: Issue[] = []
  try {
    if (plan.document?.html !== undefined) host.dom.loadMarkup(plan.document.html, plan.markupSite)
    const layers = host.dom.root.layers
    if (layers !== undefined && !permits(layers, "Scripts")) {
      await host.queue.drain()
      return { rows: host.rows.map((row) => ({ ...row, replay })), issues: host.issues, branch }
    }
    for (const [index, file] of plan.files.entries()) {
      const state = await host.vm.module(file)
      if (state.state === "pending") {
        if (index !== plan.files.length - 1) throw new Boundary("A dependency suspends during module initialization.", file)
        await host.queue.drain()
      }
      if (state.state === "rejected") return { rows: host.rows.map((row) => ({ ...row, replay })), issues: host.issues, branch }
      if (state.state === "pending") throw new Boundary("Module initialization cannot settle in the declared browser schedule.", file)
    }
    await host.queue.drain()
    await host.pageShow(false)
    await host.queue.drain()
    // Export entries are independent public calls, each on a fresh initialization.
    if (root !== undefined) {
      try {
        await invoke(host, root)
      } catch (error) {
        if (!(error instanceof JavaScriptThrow)) throw error
      }
    }
    if (!config.activation.inputsDeclared && host.dom.hasUserInputListeners())
      issues.push(...pendingIssues(project, plan, "Declare inputEvents to explore the document's registered user-input callbacks."))
    await host.inputEvents()
    await host.finishLifecycle()
    host.runtime.checkPendingApis()
  } catch (error) {
    if (error instanceof Branch) branch = error
    else if (error instanceof Boundary) {
      issues.push(...pendingIssues(project, plan, error.message))
      if (error.node !== undefined && !host.issues.some((issue) => issue.reason.includes(error.message))) {
        const errorSite = project.site(error.node)
        const relevant = new Set(plan.candidates.filter((entry) => project.site(entry.node).file === errorSite.file).map((entry) => entry.rule))
        for (const rule of relevant) issues.push({ rule, site: errorSite, reason: error.message })
      }
    } else if (!(error instanceof JavaScriptThrow)) {
      throw error
    }
  }
  return { rows: host.rows.map((row) => ({ ...row, replay })), issues: [...host.issues, ...issues], branch }
}

export const explore = async (project: Project, plan: Plan, config: PolicyOptions, opts: AnalysisInput, active: ReadonlySet<Rule>): Promise<Pick<Result, "issues" | "rows">> => {
  const invalid = plan.problems.filter((problem) => problem !== "")
  if (invalid.length > 0) return { rows: [], issues: invalid.flatMap((reason) => pendingIssues(project, plan, reason)) }
  const rows: Reachable[] = []
  const issues: Issue[] = []
  let runs = 0
  const cap = Math.max(1, Math.min(opts.maxStates ?? 128, 512))
  for (const root of [undefined, ...plan.roots]) {
    const queue: (readonly number[])[] = [[]]
    while (queue.length > 0) {
      if (opts.signal?.aborted || ++runs > cap) {
        issues.push(
          ...pendingIssues(project, plan, opts.signal?.aborted ? "Web policy projection was cancelled." : `The Web policy projection reached its ${cap}-execution bound.`)
        )
        return { rows, issues }
      }
      const path = queue.shift()!
      const next = await execute(project, plan, root, config, opts, active, path)
      if (next.branch !== undefined) {
        for (let index = 0; index < next.branch.count; index += 1) queue.push([...path, index])
      } else {
        rows.push(...next.rows)
        issues.push(...next.issues)
      }
    }
  }
  return { rows, issues }
}

export const replayObservation = async (project: Project, target: Reachable, config: PolicyOptions, opts: AnalysisInput, active: ReadonlySet<Rule>): Promise<boolean> => {
  const found = project.plans.find((plan) => plan.path === target.replay.plan)
  if (found === undefined) return false
  const root = found.roots.find((candidate) => candidate.name === target.replay.root)
  const result = await execute(project, found, root, config, opts, active, target.replay.choices)
  return (
    result.branch === undefined &&
    result.rows.some(
      (row) =>
        row.rule === target.rule &&
        location(row.site) === location(target.site) &&
        row.obligation === target.obligation &&
        row.proposition === target.proposition &&
        JSON.stringify(row.model) === JSON.stringify(target.model)
    )
  )
}

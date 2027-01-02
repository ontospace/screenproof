import { mapAsync } from "../../../lang/ts/async"
import { performance } from "node:perf_hooks"
import type { Node, ParameterDeclaration } from "../../../lang/ts"
import type { SourceBatch } from "../../../standard/define"
import { Host } from "./host"
import { raceProjections } from "./memory"
import { Opaque, siteOf, type Incomplete, type Projection, type StorageRule } from "./model"
import { Bound, Choice, Scheduler, type TraceStep } from "./scheduler"
import type { Project, Scene } from "./source"
import { Unknown, scalar, undef, type Run, type Value } from "./values"

export interface StorageReplay {
  readonly document: string
  readonly choices: readonly number[]
  readonly trace: readonly TraceStep[]
}

export interface Witnessed extends Projection {
  readonly replay: StorageReplay
}

interface Execution {
  readonly rows: readonly Projection[]
  readonly replay: StorageReplay
  readonly incomplete?: { readonly site: ReturnType<typeof siteOf>; readonly reason: string; readonly rule?: StorageRule }
}

const enterArgs = async (project: Project, schedule: Scheduler, parameter: ParameterDeclaration): Promise<Value> => {
  const { ts, checker } = project.df
  if (parameter.initializer !== undefined || parameter.questionToken !== undefined) return undef
  const type = await checker.getTypeAtLocation(parameter.name)
  if ((type.flags & ts.TypeFlags.Boolean) !== 0) return scalar(schedule.pick([false, true]))
  if ((type.flags & ts.TypeFlags.BooleanLiteral) !== 0) return scalar((await checker.typeToString(type)) === "true")
  if ((type.flags & ts.TypeFlags.StringLiteral) !== 0) return scalar(type.value as string)
  if ((type.flags & ts.TypeFlags.NumberLiteral) !== 0) return scalar(type.value as number)
  if (parameter.dotDotDotToken !== undefined) return undef
  return new Unknown("An external entry argument is outside the finite input projection.")
}

export const replayStorage = async (project: Project, scene: Scene, choices: readonly number[], signal?: AbortSignal, deadline?: number): Promise<Execution> => {
  const schedule = new Scheduler(choices, signal, deadline)
  // The closed fixture uses one secure storage key. Shared buffer operations
  // are conditional on cross-origin isolation and a successfully loaded worker.
  const host = new Host(project, schedule, true)
  const realm = host.messages.realm("window", scene.doc.path)
  const entry = scene.libraryEntry
  const source = scene.doc.scripts[0] === undefined ? undefined : project.df.getSourceFile(scene.doc.scripts[0].path)
  const fallback: Node = source ?? scene.candidates[0]!.node
  const callEntry = async function* (): Run<void> {
    if (entry === undefined) return
    const input = project.df.getSourceFile(entry)
    const module = realm.modules.get(entry)
    if (input === undefined || module === undefined) return
    const funcs = await host.vm.exported(input, realm)
    const selected = schedule.pick([undefined, ...funcs])
    if (selected === undefined) return
    const args = await mapAsync(selected.value.node.parameters, async (param) => await enterArgs(project, schedule, param))
    schedule.note("Invoke exported browser entry", selected.value.node, { export: selected.name })
    yield* host.vm.invoke(selected.value, args, undef, selected.value.node, host.vm.frame(realm, module.scope))
  }
  host.startDocument(realm, scene.doc, fallback, entry === undefined ? undefined : callEntry)
  try {
    await schedule.drain()
  } catch (error) {
    if (error instanceof Choice) throw error
    if (!(error instanceof Opaque || error instanceof Bound)) throw error
    return {
      rows: [...host.memory.transfer.observations, ...raceProjections(host.memory.events), ...host.idb.transactions.rows, ...host.storage.rows],
      replay: { document: scene.doc.path, choices, trace: schedule.trace },
      incomplete: {
        site: siteOf(error instanceof Opaque ? error.node : fallback),
        reason: error.message,
        ...(error instanceof Opaque && error.rule !== undefined ? { rule: error.rule } : {}),
      },
    }
  }
  return { rows: host.projections(), replay: { document: scene.doc.path, choices, trace: schedule.trace } }
}

export interface Exploration {
  readonly rows: readonly Witnessed[]
  readonly issues: readonly Incomplete[]
  readonly blocked: ReadonlySet<StorageRule>
}

export const exploreStorage = async (ctx: SourceBatch, project: Project, scene: Scene, active: ReadonlySet<StorageRule>): Promise<Exploration> => {
  const rows: Witnessed[] = []
  const issues: Incomplete[] = []
  const blocked = new Set<StorageRule>()
  const deadline = ctx.opts.timeoutMs === undefined ? undefined : performance.now() + ctx.opts.timeoutMs
  const cap = Math.min(ctx.opts.maxStates ?? 2600, 2600)
  const prefixes: number[][] = [[]]
  let closed = 0
  const report = (reason: string, rule?: StorageRule, site?: ReturnType<typeof siteOf>): void => {
    for (const id of active) {
      if (rule !== undefined && id !== rule) continue
      blocked.add(id)
      const where = site ?? siteOf(scene.candidates.find((candidate) => candidate.rules.includes(id))!.node)
      if (!issues.some((issue) => issue.rule === id && issue.reason === reason)) issues.push({ rule: id, site: where, reason })
    }
  }
  for (let index = 0; index < prefixes.length; index += 1) {
    const prefix = prefixes[index]!
    if (index >= cap) {
      report(`Browser scheduling reached the ${cap}-prefix exploration bound after ${closed} complete executions.`)
      break
    }
    if (ctx.opts.signal?.aborted) {
      report("Browser schedule exploration was cancelled.")
      break
    }
    if (deadline !== undefined && performance.now() >= deadline) {
      report("Browser schedule exploration timed out.")
      break
    }
    try {
      const execution = await replayStorage(project, scene, prefix, ctx.opts.signal, deadline)
      if (execution.incomplete === undefined) closed += 1
      else report(execution.incomplete.reason, undefined, execution.incomplete.site)
      for (const row of execution.rows) if (active.has(row.rule)) rows.push({ ...row, replay: execution.replay })
    } catch (error) {
      if (!(error instanceof Choice)) throw error
      if (error.count === 0) throw new Error("A schedule choice must have an available transition.")
      for (let branch = 0; branch < error.count; branch += 1) prefixes.push([...prefix, branch])
    }
  }
  return { rows, issues, blocked }
}

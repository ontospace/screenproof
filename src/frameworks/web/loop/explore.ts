import { mapAsync } from "../../../lang/ts/async"
import { performance } from "node:perf_hooks"
import type { Node, ParameterDeclaration, Type } from "../../../lang/ts"
import type { SourceBatch } from "../../../standard/define"
import { Bound } from "../storage/scheduler"
import { Opaque } from "../storage/model"
import { Unknown, ScriptThrow, scalar, undef, type Run, type Value } from "../storage/values"
import { LoopEvent } from "./dom-values"
import { LoopHost } from "./host"
import { InteractionPlan } from "./interactions"
import { locationOf, LoopOpaque, siteOf, type LoopRule, type Site } from "./model"
import { validateReplay } from "./replay"
import { LoopSchedule } from "./schedule"
import { LoopChoice, type Selection } from "./scheduler-model"
import type { LoopProject, LoopScene } from "./source"
import type { ClockReplay } from "./time"

export interface BrowserRun {
  readonly host: LoopHost
  readonly selection: readonly Selection[]
  readonly inputs: string
  readonly clocks?: ClockReplay
  readonly incomplete?: { readonly site: Site; readonly reason: string }
}

export interface Exploration {
  readonly runs: readonly BrowserRun[]
  readonly issues: readonly { readonly site: Site; readonly reason: string }[]
}

const literals = async (project: LoopProject, type: Type): Promise<readonly Value[] | undefined> => {
  const { ts, checker } = project.df
  if (type.isUnion()) {
    const members = await mapAsync(type.types, async (entry) => await literals(project, entry))
    return members.every((item) => item !== undefined) ? members.flatMap((item) => item!) : undefined
  }
  if (type.isNumberLiteral() || type.isStringLiteral()) return [scalar(type.value)]
  if (type.flags & ts.TypeFlags.BooleanLiteral) return [scalar((await checker.typeToString(type)) === "true")]
  if (type.flags & ts.TypeFlags.Boolean) return [scalar(false), scalar(true)]
  if (type.flags & ts.TypeFlags.Null) return [scalar(null)]
  if (type.flags & ts.TypeFlags.Undefined) return [undef]
  return undefined
}

const parameterValue = async (host: LoopHost, parameter: ParameterDeclaration, index: number): Promise<Value> => {
  const { checker, ts } = host.project.df
  if (parameter.initializer !== undefined || parameter.questionToken !== undefined || parameter.dotDotDotToken !== undefined) return undef
  const values = await literals(host.project, await checker.getTypeAtLocation(parameter.name))
  if (values !== undefined) return host.loop.choose(values, "input", "parameter " + index)
  const type = parameter.type
  if (type !== undefined && ts.isTypeReferenceNode(type) && ts.isIdentifier(type.typeName)) {
    const tags: Readonly<Record<string, string>> = {
      HTMLElement: "div",
      HTMLButtonElement: "button",
      HTMLInputElement: "input",
      HTMLDivElement: "div",
      HTMLAnchorElement: "a",
      Element: "div",
    }
    const tag = tags[type.typeName.text]
    if (tag !== undefined && (await host.project.df.symbolOf(type.typeName)) === undefined) {
      const element = host.tree.make(tag)
      host.tree.append(host.tree.body, element)
      return element
    }
  }
  return new Unknown("An external browser entry parameter lacks a supported finite input domain.")
}

const script = async function* (host: LoopHost, anchor: Node): Run<void> {
  const { scene, realm, vm, events, loop, tree } = host
  tree.styleAnchor = anchor
  for (const input of scene.plan.scripts) {
    const source = host.project.df.getSourceFile(input.path)
    if (source === undefined) throw new Opaque(anchor, "A selected browser script is unavailable.")
    const diagnostic = host.project.df.program.getSyntacticDiagnostics(source)[0]
    if (diagnostic !== undefined) throw new Opaque(source, "Browser script parsing failed: " + diagnostic.text)
    try {
      yield* vm.module(input.path, realm, input.module)
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      loop.mark("uncaught script exception", vm.site(source), { name: error.name })
    }
    await loop.callbackCheckpoint(realm)
    if (loop.stopped) return
  }
  if (scene.entry !== undefined) {
    const source = host.project.df.getSourceFile(scene.entry)
    const available = source === undefined ? [] : await vm.exported(source, realm)
    const entry = loop.choose([undefined, ...available], "input", "library entry")
    if (entry !== undefined) {
      const parameters = await mapAsync(entry.value.node.parameters, async (param, index) => await parameterValue(host, param, index))
      loop.mark("invoke exported browser entry", vm.site(entry.value.node), { export: entry.name })
      try {
        yield* vm.invoke(entry.value, parameters, undef, entry.value.node, events.frameFor(realm))
      } catch (error) {
        if (!(error instanceof ScriptThrow)) throw error
        loop.mark("uncaught entry exception", vm.site(entry.value.node), { name: error.name })
      }
      await loop.callbackCheckpoint(realm)
      if (loop.stopped) return
    }
  }
  host.ready = "interactive"
  const documentEvents = new Set(["DOMContentLoaded", "load", "readystatechange"])
  if (events.knownTargets.some((target) => target.listeners.some((item) => !item.removed && documentEvents.has(item.event)))) {
    loop.enqueue(
      realm,
      "DomManipulation",
      "Complete document loading",
      async function* () {
        yield* events.dispatch(host.document, new LoopEvent("DOMContentLoaded", true, false, true), realm, true)
        host.ready = "complete"
        yield* events.dispatch(host.document, new LoopEvent("readystatechange", false, false, true), realm, true)
        yield* events.dispatch(host.window, new LoopEvent("load", false, false, true), realm, true)
      },
      { site: vm.site(anchor) }
    )
  } else host.ready = "complete"
  const interactions = new InteractionPlan(host, anchor)
  interactions.queue()
  loop.afterCheckpoint(() => {
    if (!loop.stopped) interactions.queue()
  })
}

export const replayBrowser = async (
  ctx: SourceBatch,
  project: LoopProject,
  scene: LoopScene,
  active: ReadonlySet<LoopRule>,
  selection: readonly Selection[],
  deadline?: number
): Promise<BrowserRun> => {
  const loop = new LoopSchedule(selection, 130, 96, scene.wallClock ? 1 : 8, ctx.opts.signal, deadline)
  const host = new LoopHost(project, scene, loop, active, (path) => ctx.opts.project.readFile(path))
  const anchor = scene.candidates[0]!.node
  let incomplete: BrowserRun["incomplete"]
  if (scene.plan.incomplete !== undefined) incomplete = { site: siteOf(anchor, project.scriptUrls), reason: scene.plan.incomplete }
  else {
    loop.enqueue(host.realm, "Script", "Initialize browser script", () => script(host, anchor), { site: host.vm.site(anchor) })
    try {
      await loop.drain()
      loop.requireReplayConsumed()
    } catch (error) {
      if (error instanceof LoopChoice) throw error
      if (!(error instanceof Opaque || error instanceof LoopOpaque || error instanceof Bound)) throw error
      incomplete = { site: host.vm.site(error instanceof Bound ? anchor : error.node), reason: error.message }
    }
  }
  const sampled = loop.time.replay()
  const clocks = sampled !== undefined && validateReplay(loop.transitions, loop.ledger, sampled) ? sampled : undefined
  if (clocks === undefined) {
    incomplete = { site: host.vm.site(anchor), reason: "The clock or task projection did not replay as legal browser transitions." }
  }
  const inputs = JSON.stringify([...loop.inputs].sort(([a], [b]) => a.localeCompare(b)))
  return { host, selection, inputs, ...(clocks === undefined ? {} : { clocks }), ...(incomplete === undefined ? {} : { incomplete }) }
}

export const explore = async (ctx: SourceBatch, project: LoopProject, scene: LoopScene, active: ReadonlySet<LoopRule>, deadline?: number): Promise<Exploration> => {
  const selected: Selection[][] = [[]]
  const completed: BrowserRun[] = []
  const issues = new Map<string, { site: Site; reason: string }>()
  const maximum = Math.max(0, Math.min(1500, ctx.opts.maxStates ?? 320))
  const zones = Math.max(0, Math.min(1280, ctx.opts.maxZones ?? 220))
  let clockBranches = 0
  const fallback = siteOf(scene.candidates[0]!.node, project.scriptUrls)
  const note = (reason: string, site = fallback): void => {
    issues.set(JSON.stringify([locationOf(site), reason]), { site, reason })
  }
  for (let index = 0; index < selected.length; index += 1) {
    if (index >= maximum || ctx.opts.signal?.aborted || (deadline !== undefined && performance.now() >= deadline)) {
      note(
        ctx.opts.signal?.aborted
          ? "Browser schedule exploration was cancelled."
          : index >= maximum
            ? `The browser schedule reached its ${maximum}-prefix state bound.`
            : "Browser schedule exploration timed out."
      )
      break
    }
    const prefix = selected[index]!
    try {
      const run = await replayBrowser(ctx, project, scene, active, prefix, deadline)
      if (run.incomplete !== undefined) note(run.incomplete.reason, run.incomplete.site)
      if (run.clocks !== undefined) completed.push(run)
    } catch (error) {
      if (!(error instanceof LoopChoice)) throw error
      if (error.kind === "clock") {
        clockBranches += error.count
        if (clockBranches > zones) {
          note(`Timer guard exploration reached its ${zones}-zone bound.`)
          continue
        }
      }
      for (let branch = 0; branch < error.count; branch += 1) selected.push([...prefix, { kind: error.kind, key: error.key, index: branch }])
    }
  }
  return { runs: completed, issues: [...issues.values()] }
}

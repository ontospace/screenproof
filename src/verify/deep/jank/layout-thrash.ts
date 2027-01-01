import type { ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { lineOf, loadTypeScript, type SharedAstCache } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { siteId, type UiRun } from "./browser-schedule"
import { describeFacts, type Effect } from "./execution-values"
import {
  classifyLayoutRead,
  classifyLayoutWrite,
  DOM_MUT_METHODS,
  DOM_MUT_PROPS,
  joinPipelineState,
  LAYOUT_READ_PROPS,
  type LayoutThrashFinding,
  type PipelineState,
  type ThrashContext,
} from "./layout-thrash-smt"
import { browserProgram, runBrowserProgram, type BrowserProgram } from "./source-model"
import { LAYOUT_ITEM_BOUND } from "./execution-context"

export { classifyLayoutRead, classifyLayoutWrite, joinPipelineState, type LayoutThrashFinding, type PipelineState, type ThrashContext }

export interface LayoutThrashModuleInput {
  readonly source: string
  readonly fileName: string
  readonly sourceFile?: import("../../../lang/ts").SourceFile
  readonly astCache?: SharedAstCache
}
export interface LayoutThrashOptions {
  readonly sourceFile?: import("../../../lang/ts").SourceFile
  readonly astCache?: SharedAstCache
  readonly peerModules?: readonly LayoutThrashModuleInput[]
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
}
export interface LayoutThrashReport {
  readonly ok: boolean
  readonly file: string
  readonly proofLevel: ProofLevel
  readonly loopsChecked: number
  readonly findings: readonly LayoutThrashFinding[]
  readonly loopReflowCount: number
  readonly hotPathReflowCount: number
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly incomplete?: readonly string[]
}
const TRUST: readonly TrustBoundaryItem[] = [
  {
    surface: "Bounded rendering-pipeline execution",
    reason: `Model checks collection sizes 0–${LAYOUT_ITEM_BOUND} with browser API semantics on modeled DOM receivers. Each modeled task starts with a clean rendering pipeline. Browser CSS and render state can change whether a dirty read actually flushes.`,
    mitigation: "Pair with auditPageJank in Chromium to check the installed stylesheet and rendered page.",
  },
]

type PipelineInput =
  | { readonly kind: "read"; readonly read: "layout" | "style"; readonly property: string }
  | { readonly kind: "write"; readonly state: PipelineState; readonly property: string }

const camelCase = (name: string): string => name.replace(/-([a-z])/g, (_, ch: string) => ch.toUpperCase())
export const pipelineInput = (effect: Effect): PipelineInput | undefined => {
  if (effect.kind === "read") {
    if ((effect.receiver.kind === "dom" || effect.receiver.kind === "external") && LAYOUT_READ_PROPS.has(effect.key)) return { kind: "read", read: "layout", property: effect.key }
    if (effect.receiver.kind === "style" && effect.receiver.id.startsWith("getComputedStyle#")) {
      const layout = new Set(["width", "height", "top", "left", "bottom", "right", "margin", "padding"])
      return { kind: "read", read: layout.has(effect.key) ? "layout" : "style", property: `getComputedStyle().${effect.key}` }
    }
  }
  if (effect.kind === "write") {
    if (effect.receiver.kind === "style") {
      const state = classifyLayoutWrite("style", camelCase(effect.key))
      if (state) return { kind: "write", state, property: `style.${effect.key}` }
    }
    if (effect.receiver.kind === "dom" || effect.receiver.kind === "external") {
      if (effect.key === "className") return { kind: "write", state: "DirtyStyle", property: effect.key }
      if (DOM_MUT_PROPS.has(effect.key)) return { kind: "write", state: "DirtyLayout", property: effect.key }
    }
  }
  if (effect.kind !== "call") return undefined
  const { api } = effect
  if (api === "style.setProperty" || api === "style.removeProperty") {
    const prop = effect.args[0]
    const state = typeof prop === "string" ? classifyLayoutWrite("style", camelCase(prop)) : undefined
    if (state) return { kind: "write", state, property: `${api}(${String(prop)})` }
  }
  if (api.startsWith("classList.")) return { kind: "write", state: "DirtyStyle", property: api }
  if (api.startsWith("dom.")) {
    const member = api.slice(4)
    if (member === "getBoundingClientRect" || member === "getClientRects") return { kind: "read", read: "layout", property: `${member}()` }
    if (DOM_MUT_METHODS.has(member) || member === "remove") return { kind: "write", state: "DirtyLayout", property: `${member}()` }
    if (member === "setAttribute" || member === "removeAttribute" || member === "toggleAttribute") {
      const attr = effect.args[0]
      if (attr === "class") return { kind: "write", state: "DirtyStyle", property: `${member}("class")` }
      if (attr === "style") return { kind: "write", state: "DirtyLayout", property: `${member}("style")` }
    }
  }
  return undefined
}

export interface PipelineFlush {
  readonly reader: Effect
  readonly writer: Effect
  readonly property: string
  readonly writingProperty: string
  readonly readKind: "style" | "layout"
  readonly state: PipelineState
}

export const pipelineFlushes = (effects: readonly Effect[]): PipelineFlush[] => {
  let style: { effect: Effect; property: string } | undefined
  let layout: typeof style
  const flushes: PipelineFlush[] = []
  for (const effect of effects) {
    const input = pipelineInput(effect)
    if (!input) continue
    if (input.kind === "write") {
      if (input.state === "DirtyLayout") layout = { effect, property: input.property }
      else style = { effect, property: input.property }
      continue
    }
    const writer: typeof style = input.read === "layout" ? (layout ?? style) : (style ?? layout)
    if (writer) {
      flushes.push({
        reader: effect,
        writer: writer.effect,
        property: input.property,
        writingProperty: writer.property,
        readKind: input.read,
        state: layout ? "DirtyLayout" : "DirtyStyle",
      })
    }
    style = undefined
    if (input.read === "layout") layout = undefined
  }
  return flushes
}

const scopeOf = (run: UiRun): ThrashContext => (run.kind === "raf" || run.kind === "event-handler" || run.kind === "useLayoutEffect" ? run.kind : "function")

const analyzeRun = (run: UiRun, findings: Map<string, LayoutThrashFinding>, active: Set<string>, paths: ReadonlyMap<string, string>, items: number): boolean => {
  const iterations = new Map<string, number>()
  let sawDomEffect = false
  for (const effect of run.state.effects) {
    if (effect.kind === "iteration") {
      const id = siteId(effect.node)
      iterations.set(id, Math.max(iterations.get(id) ?? 0, (effect.loops.at(-1)?.index ?? 0) + 1))
    }
    if (pipelineInput(effect) === undefined) continue
    sawDomEffect = true
    for (const frame of effect.loops) active.add(siteId(frame.node))
  }
  if (run.state.issues.some((reason) => reason.startsWith("Guard depends on an opaque value"))) return sawDomEffect
  for (const hit of pipelineFlushes(run.state.effects)) {
    const loops = [...hit.reader.loops].reverse()
    const loop = loops.find((l) => (iterations.get(siteId(l.node)) ?? 0) > 1)
    const context = loop ? "loop" : scopeOf(run)
    if (context === "function") continue
    const loopCarried = loop !== undefined && hit.writer.loops.some((l) => l.node === loop.node && l.index < loop.index)
    const file = paths.get(hit.reader.node.getSourceFile().fileName) ?? hit.reader.node.getSourceFile().fileName
    const line = lineOf(hit.reader.node.getSourceFile(), hit.reader.node)
    const writeLine = lineOf(hit.writer.node.getSourceFile(), hit.writer.node)
    const code = context !== "loop" ? "forced-reflow-hot-path" : hit.readKind === "style" ? "forced-style-recalc-loop" : "forced-reflow-loop-cycle"
    const guards = describeFacts(run.state)
    const detail = `${hit.writingProperty} (line ${writeLine}) -> ${hit.property} (line ${line}); ${hit.state}, N=${items}${guards ? `; ${guards}` : ""}`
    const witness = loopCarried ? `Loop back-edge ${(loop?.index ?? 1) - 1} -> ${loop?.index}: ${detail}.` : detail
    const key = `${code}:${siteId(hit.reader.node)}:${context}`
    if (findings.get(key)?.loopCarried !== true)
      findings.set(key, {
        code,
        file,
        line,
        property: hit.property,
        severity: context === "loop" ? "error" : "warning",
        context,
        stateAtRead: hit.state,
        loopCarried,
        level: "bounded-model-checked",
        cycleWitness: witness,
        message: `Forced synchronous ${hit.readKind} flush in ${context}: ${witness}`,
      })
  }
  return sawDomEffect
}

/** Model check rendering-pipeline invalidation on the reachable bounded executions of each module. */
export const analyzeLayoutThrashModules = async (
  modules: readonly LayoutThrashModuleInput[],
  opts: Pick<LayoutThrashOptions, "z3Path" | "timeoutMs" | "cache" | "signal"> = {},
  shared?: BrowserProgram
): Promise<LayoutThrashReport> => {
  const ts = await loadTypeScript()
  const file = modules[0]?.fileName ?? "module.ts"
  const found = new Map<string, LayoutThrashFinding>()
  const loops = new Set<string>()
  const incomplete = new Set<string>()
  let relevant = false
  if (!ts) incomplete.add("TypeScript is unavailable.")
  else {
    const model =
      shared ??
      (await browserProgram(
        ts,
        modules.map((module) => ({ path: module.fileName, code: module.sourceFile?.text ?? module.source }))
      ))
    for (let items = 0; model.hasCandidates && items <= LAYOUT_ITEM_BOUND; items++) {
      const schedule = await runBrowserProgram(model, items, opts.signal)
      for (const run of schedule.runs) {
        if (!analyzeRun(run, found, loops, model.paths, items)) continue
        relevant = true
        run.state.issues.filter((message) => !message.includes("controls a branch across iterations")).forEach((message) => incomplete.add(message))
      }
      if (relevant) schedule.issues.forEach((message) => incomplete.add(message))
    }
  }
  if (opts.signal?.aborted === true) incomplete.add("Analysis was cancelled.")
  const findings = [...found.values()]
  const loopReflowCount = findings.filter((f) => f.context === "loop").length
  return {
    ok: findings.every((f) => f.severity !== "error"),
    file,
    proofLevel: relevant && incomplete.size === 0 ? "bounded-model-checked" : "property-checked",
    loopsChecked: loops.size,
    findings,
    loopReflowCount,
    hotPathReflowCount: findings.length - loopReflowCount,
    trustBoundary: relevant ? TRUST : [],
    ...(incomplete.size > 0 ? { incomplete: [...incomplete] } : {}),
  }
}

export const analyzeLayoutThrash = async (source: string, fileName = "module.ts", opts: LayoutThrashOptions = {}, shared?: BrowserProgram): Promise<LayoutThrashReport> =>
  analyzeLayoutThrashModules([{ source, fileName, ...(opts.sourceFile ? { sourceFile: opts.sourceFile } : {}) }, ...(opts.peerModules ?? [])], opts, shared)

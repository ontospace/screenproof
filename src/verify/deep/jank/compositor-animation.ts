import { readSmtInteger } from "../../smt-output"
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript, type TsSourceFile } from "../../ast-utils"
import type { VcCache } from "../../cache"
import { runZ3Smt2 } from "../../smt"
import { cancelableScroll, nodeLine, siteId, type UiRun } from "./browser-schedule"
import { isLayerHint, lowerCss, type AnimationTarget, type LayerTarget } from "./compositor-css"
import { classifyCompositorProperty, type CompositorFinding } from "./compositor-animation-model"
import { describeFacts, isReference, isScalar, type Effect, type Heap, type Value } from "./execution-values"
import { browserProgram, runBrowserProgram, type BrowserProgram } from "./source-model"
import { LAYOUT_ITEM_BOUND } from "./execution-context"

export { classifyCompositorProperty, type CompositorFinding, type CompositorFindingCode, type CompositorTier } from "./compositor-animation-model"

export interface CompositorAnimationOptions {
  readonly sourceFile?: TsSourceFile
  readonly flagPaintAnimations?: boolean
  readonly z3Path?: string
  readonly timeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  /** Maximum element count for CSS selector cardinality. */
  readonly maxItems?: number
  /** Modeled maximum per-layer dimensions in device pixels. */
  readonly layerSizePx?: { readonly width: number; readonly height: number }
  /** Layer memory budget in MiB. */
  readonly layerBudgetMb?: number
}
export interface CompositorAnimationReport {
  readonly ok: boolean
  readonly file: string
  readonly proofLevel: ProofLevel
  readonly animTargetsChecked: number
  readonly findings: readonly CompositorFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly smtQuery?: string
  readonly trustBoundary: readonly TrustBoundaryItem[]
  readonly incomplete?: readonly string[]
}
const TRUST: readonly TrustBoundaryItem[] = [
  {
    surface: "CSS, animation and listener model",
    reason:
      "CSS rules are checked for possible property changes when applicable. Browser eligibility, computed values, cascade across selectors, event listener defaults and registration APIs are modeled within the included CSS and JavaScript execution bounds.",
    mitigation: "Use the browser oracle to confirm timing and effective style on the rendered page.",
  },
  {
    surface: "Compositor layer budget",
    reason:
      "The model allocates one RGBA backing store of the configured size per simultaneously live promotion hint. The browser may choose a different layer policy or allocate different surface sizes.",
    mitigation: "Use measured layer dimensions to configure layerSizePx and verify browser layer allocation when needed.",
  },
]
const KEYFRAME_METADATA = new Set(["offset", "easing", "composite", "computedOffset"])
const exactFile = (name: string): boolean => /\.css$/i.test(name)
const VALID_ARRAY_CARDINALITY = 4294967295
const MAX_JS_LAYER_ITEMS = 16
export const layerItemCounts = (maxItems: number) => [
  ...new Set([
    ...Array.from({ length: LAYOUT_ITEM_BOUND + 1 }, (_, i) => i),
    ...(Number.isSafeInteger(maxItems) && maxItems > 0 && maxItems <= VALID_ARRAY_CARDINALITY ? [Math.min(maxItems, MAX_JS_LAYER_ITEMS)] : []),
  ]),
]

type Call = Extract<Effect, { kind: "call" }>
type AnimSite = AnimationTarget & { readonly level: ProofLevel; readonly witness?: string }

const ownValues = (heap: Heap, value: Value): ReadonlyMap<string, Value> | undefined =>
  isReference(value) && (value.kind === "array" || value.kind === "object") ? (heap.get(value.id) ?? new Map()) : undefined
const arrayValues = (heap: Heap, v: Value): readonly Value[] =>
  isReference(v) && v.kind === "array" ? Array.from({ length: v.length ?? 0 }, (_, i) => heap.get(v.id)?.get(String(i))) : [v]
const cssProperty = (name: string): boolean => name === "all" || classifyCompositorProperty(name) !== "unknown"

const lowerWaapi = (effect: Call, incomplete: Set<string>): AnimSite[] => {
  if (effect.api !== "dom.animate") return []
  const animation = effect.args[0]
  const opts = effect.args[1]
  const duration = typeof opts === "number" ? opts : (ownValues(effect.heap, opts)?.get("duration") ?? (opts === undefined ? 0 : undefined))
  const line = nodeLine(effect.node)
  if (typeof duration !== "number") {
    incomplete.add(`WAAPI duration at line ${line} is unresolved.`)
    return []
  }
  if (!Number.isFinite(duration) || duration <= 0) return []
  const rows = arrayValues(effect.heap, animation)
  const props = new Map<string, Value[]>()
  for (const row of rows) {
    const values = ownValues(effect.heap, row)
    if (values === undefined) {
      incomplete.add(`WAAPI keyframes at line ${line} are unresolved.`)
      continue
    }
    for (const [key, value] of values) {
      if (KEYFRAME_METADATA.has(key) || !cssProperty(key)) continue
      const list = arrayValues(effect.heap, value)
      props.set(key, [...(props.get(key) ?? []), ...list])
    }
  }
  return [...props].flatMap(([property, values]) => {
    if (values.some((value) => !isScalar(value))) {
      incomplete.add(`WAAPI value of ${property} at line ${line} is unresolved.`)
      return []
    }
    if (values.length === 0 || (values.length > 1 && new Set(values.map(String)).size === 1)) return []
    return [{ property, line, origin: "WAAPI animate()", level: "bounded-model-checked", witness: `${values.map(String).join(" -> ")} over ${duration}ms` }]
  })
}

type StyleWrite = { readonly property: string; readonly value: Value; readonly target: string; readonly prior?: Value }
const styleWrite = (effect: Effect): StyleWrite | undefined => {
  if (effect.kind === "write" && effect.receiver.kind === "style") return { property: effect.key, value: effect.value, prior: effect.prior, target: effect.receiver.id }
  if (effect.kind === "call" && (effect.api === "style.setProperty" || effect.api === "style.removeProperty") && typeof effect.args[0] === "string" && effect.receiver) {
    return { property: effect.args[0], value: effect.api === "style.removeProperty" ? "" : effect.args[1], target: effect.receiver.id }
  }
  return undefined
}
const detectPromotions = (run: UiRun): LayerTarget | undefined => {
  const live = new Map<string, { line: number; property: string }>()
  const key = (target: string, property: string): string => `${target}:${property === "willChange" ? "will-change" : property}`
  const use = (target: string, property: string, value: Value, line: number): void => {
    if (typeof value === "string" && isLayerHint(property, value)) live.set(key(target, property), { line, property })
    else live.delete(key(target, property))
  }
  for (const event of run.state.effects) {
    const write = styleWrite(event)
    if (write) use(write.target, write.property, write.value, nodeLine(event.node))
    if (event.kind === "jsx" && event.property === "style" && isReference(event.value)) {
      const style = event.value
      for (const [property, value] of ownValues(event.heap, style) ?? []) use(style.id, property, value, nodeLine(event.node))
    }
  }
  const returned = run.state.value
  if (isReference(returned) && returned.kind === "array") {
    for (const row of arrayValues(run.state.heap, returned)) {
      const props = ownValues(run.state.heap, row)
      const style = props?.get("style")
      if (!isReference(style)) continue
      const effect = run.state.effects.findLast((e) => e.kind === "iteration")
      for (const [property, value] of ownValues(run.state.heap, style) ?? []) use(style.id, property, value, effect ? nodeLine(effect.node) : 1)
    }
  }
  const first = live.values().next().value
  if (!first) return undefined
  const targets = new Set([...live.keys()].map((id) => id.slice(0, id.lastIndexOf(":"))))
  return { ...first, maxLayers: targets.size, origin: run.name }
}

const scrollFinding = (run: UiRun, file: string, issues: Set<string>): CompositorFinding | undefined => {
  const listener = run.listener
  if (!listener || !run.origin || !cancelableScroll(listener.event, listener.target)) return undefined
  const line = nodeLine(run.origin)
  if (listener.passive === undefined) {
    issues.add(`Passive option for ${listener.event} at line ${line} cannot be resolved.`)
    return undefined
  }
  if (listener.passive) return undefined
  const beforeYield = run.state.effects.findIndex((effect) => effect.kind === "yield")
  const dispatch = beforeYield < 0 ? run.state.effects : run.state.effects.slice(0, beforeYield)
  const cancellation = dispatch.find((effect) => effect.kind === "call" && effect.api === "event.preventDefault" && effect.receiver?.id === listener.eventId)
  const facts = describeFacts(run.state)
  const outcome = cancellation ? `preventDefault() at line ${nodeLine(cancellation.node)} cancels dispatch` : "default action waits for listener completion"
  const witness = `register ${listener.event} at line ${line}, passive=false, capture=${listener.capture} -> dispatch at ${listener.target} -> ${outcome}${facts ? `; ${facts}` : ""}`
  return {
    code: cancellation ? "scroll-blocking-prevent-default" : "non-passive-scroll-listener",
    severity: cancellation ? "warning" : "error",
    file,
    line,
    property: listener.event,
    message: `Cancelable ${listener.event}: ${witness}.`,
    level: "bounded-model-checked",
    witness,
  }
}

const checkedTarget = (site: AnimSite, file: string, flagPaint: boolean): CompositorFinding | undefined => {
  const tier = classifyCompositorProperty(site.property.replace(/^style\./, ""))
  const code =
    site.property === "all"
      ? "transition-all"
      : tier === "LayoutTriggering"
        ? "layout-triggering-animation"
        : tier === "PaintTriggering" && flagPaint
          ? "paint-triggering-animation"
          : undefined
  if (!code) return undefined
  return {
    code,
    severity: code === "layout-triggering-animation" ? "error" : "warning",
    file,
    line: site.line,
    property: site.property,
    ...(tier === "unknown" ? {} : { tier }),
    level: site.level,
    message:
      site.property === "all"
        ? `${site.origin} includes a positive-duration transition for all animatable properties.`
        : `${site.origin} can change ${site.property}, which requires ${tier === "LayoutTriggering" ? "layout" : "paint"} in the property model.`,
    ...(site.witness ? { witness: site.witness } : {}),
  }
}

const layerQuery = (maxLayers: number, bytesPerLayer: bigint, budgetBytes: bigint): string => {
  return [
    "(set-logic QF_LIA)",
    "(declare-const layers Int)",
    "(declare-const bytes Int)",
    `(assert (and (>= layers 0) (<= layers ${maxLayers})))`,
    `(assert (= bytes (* layers ${bytesPerLayer})))`,
    `(assert (> bytes ${budgetBytes}))`,
    "(check-sat)",
    "(get-model)",
  ].join("\n")
}

export const analyzeCompositorAnimations = async (
  source: string,
  fileName = "module.ts",
  opts: CompositorAnimationOptions = {},
  shared?: BrowserProgram
): Promise<CompositorAnimationReport> => {
  const checked = new Set<string>()
  const incomplete = new Set<string>()
  const findings = new Map<string, CompositorFinding>()
  const layers = new Map<string, LayerTarget>()
  const receipts: EngineReceipt[] = []
  let smtQuery: string | undefined
  let usedBoundedModel = false
  const maxItems = opts.maxItems ?? 500
  const validCount = Number.isSafeInteger(maxItems) && maxItems > 0 && maxItems <= VALID_ARRAY_CARDINALITY
  if (!validCount) incomplete.add("Layer item bound must be a positive JavaScript array length.")
  const record = (finding: CompositorFinding): void => {
    findings.set(`${finding.code}:${finding.line}:${finding.property}`, finding)
  }
  const addTarget = (target: AnimSite): void => {
    checked.add(`${target.line}:${target.property}:${target.origin}`)
    const finding = checkedTarget(target, fileName, opts.flagPaintAnimations ?? true)
    if (finding) record(finding)
  }
  const addLayer = (target: LayerTarget): void => {
    const key = `${target.line}:${target.property}:${target.origin}`
    checked.add(key)
    if ((layers.get(key)?.maxLayers ?? -1) < target.maxLayers) layers.set(key, target)
  }
  if (exactFile(fileName)) {
    if (validCount) {
      const model = lowerCss(source, maxItems)
      model.animations.forEach((target) => addTarget({ ...target, level: "static-ir-proved" }))
      for (const { line, property, origin } of model.discrete) checked.add(`${line}:${property}:${origin}`)
      model.layers.forEach(addLayer)
      model.incomplete.forEach((message) => incomplete.add(message))
    }
  } else {
    const ts = await loadTypeScript()
    if (!ts) incomplete.add("TypeScript is unavailable.")
    else {
      const model = shared ?? (await browserProgram(ts, [{ path: fileName, code: opts.sourceFile?.text ?? source }]))
      const counts = layerItemCounts(maxItems)
      for (const count of model.hasCandidates ? counts : []) {
        const schedule = await runBrowserProgram(model, count, opts.signal)
        schedule.issues.forEach((message) => incomplete.add(message))
        for (const run of schedule.runs) {
          const unresolvedGuard = run.state.issues.filter((reason) => reason.startsWith("Guard depends on an opaque value"))
          if (unresolvedGuard.length > 0) {
            unresolvedGuard.forEach((reason) => incomplete.add(reason))
            continue
          }
          let relevant = false
          if (run.listener && run.origin) {
            checked.add(siteId(run.origin))
            relevant = true
            const finding = scrollFinding(run, fileName, incomplete)
            if (finding) record(finding)
          }
          const promotions = detectPromotions(run)
          if (promotions) {
            relevant = true
            addLayer(promotions)
          }
          for (const effect of run.state.effects) {
            if (effect.kind === "call" && effect.api === "dom.animate") {
              relevant = true
              lowerWaapi(effect, incomplete).forEach(addTarget)
            }
            if (run.kind !== "raf") continue
            const write = styleWrite(effect)
            if (!write || !cssProperty(write.property)) continue
            relevant = true
            if (write.value === write.prior) continue
            addTarget({
              property: `style.${write.property}`,
              line: nodeLine(effect.node),
              origin: "requestAnimationFrame",
              level: "bounded-model-checked",
              witness: `${write.target} changes ${write.property} on a reachable animation-frame callback`,
            })
          }
          if (relevant) {
            usedBoundedModel = true
            run.state.issues.filter((message) => !message.includes("controls a branch across iterations")).forEach((message) => incomplete.add(message))
          }
        }
      }
    }
  }
  const { width, height } = opts.layerSizePx ?? { width: 3840, height: 2160 }
  const budgetBytes = (opts.layerBudgetMb ?? 256) * 1048576
  if (layers.size > 0 && (!Number.isSafeInteger(width) || width <= 0 || !Number.isSafeInteger(height) || height <= 0 || !Number.isSafeInteger(budgetBytes) || budgetBytes < 0)) {
    incomplete.add("Layer dimensions and layer budget must resolve to finite integer pixels and bytes.")
  } else if (layers.size > 0) {
    const bytesPerLayer = BigInt(width) * BigInt(height) * 4n
    const results = await Promise.all(
      [...layers.values()].map(async (target) => {
        const query = layerQuery(target.maxLayers, bytesPerLayer, BigInt(budgetBytes))
        const result = await runZ3Smt2(query, {
          logic: "QF_LIA",
          ruleId: "deep/jank/gpu-layer-explosion",
          ...(opts.z3Path === undefined ? {} : { z3Path: opts.z3Path }),
          ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
          ...(opts.cache === undefined ? {} : { cache: opts.cache }),
          ...(opts.signal === undefined ? {} : { signal: opts.signal }),
        })
        return { target, query, result }
      })
    )
    for (const { target, query, result } of results) {
      smtQuery ??= query
      if (result.receipt) receipts.push(result.receipt)
      if (result.status !== "sat") {
        if (result.status !== "unsat") incomplete.add(`Layer budget at line ${target.line}: ${result.reason ?? result.status}.`)
        continue
      }
      const count = readSmtInteger(result.model, "layers")
      if (count === undefined || count > BigInt(target.maxLayers) || count * bytesPerLayer <= BigInt(budgetBytes)) {
        incomplete.add(`Layer counterexample at line ${target.line} could not be replayed.`)
        continue
      }
      smtQuery = query
      const bytes = count * bytesPerLayer
      const witness = `${target.origin}: ${count} simultaneous ${width}×${height} RGBA layers require ${bytes} bytes (budget ${budgetBytes} bytes).`
      record({
        code: "gpu-layer-explosion",
        file: fileName,
        line: target.line,
        property: target.property,
        severity: target.universal || !exactFile(fileName) ? "error" : "warning",
        message: witness,
        witness,
        level: "smt-proved",
      })
    }
  }
  if (opts.signal?.aborted === true) incomplete.add("Analysis was cancelled.")
  const items = [...findings.values()]
  return {
    ok: items.every((f) => f.severity !== "error"),
    file: fileName,
    proofLevel: incomplete.size > 0 ? "property-checked" : usedBoundedModel ? "bounded-model-checked" : checked.size > 0 ? "static-ir-proved" : "property-checked",
    animTargetsChecked: checked.size,
    findings: items,
    receipts,
    ...(smtQuery ? { smtQuery } : {}),
    trustBoundary: checked.size > 0 ? TRUST : [],
    ...(incomplete.size > 0 ? { incomplete: [...incomplete] } : {}),
  }
}

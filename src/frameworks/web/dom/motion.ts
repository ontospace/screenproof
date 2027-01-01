import { cssText, isSymbol, type CssToken } from "../../../extract/css/syntax"
import { readTransitions, transitionDefaults, type Transition } from "../../../extract/css/transitions"
import { addRat, decimalRational, mulRat, type Rational } from "../../../check/layout/rational"
import { type DomNode, type DomSnapshot, Unsupported } from "./model"
import { displayOf, type DomStyles } from "./styles"
import { cssDecimal } from "../../../extract/css/scalar"

export const transitions = (styles: DomStyles, state: DomSnapshot, node: DomNode): readonly Transition[] => {
  const values = styles.values(state, node)
  const part = <K extends keyof Transition>(slot: K): readonly Transition[K][] => {
    const parsed = values.read("transition-" + slot, ["transition"], (tokens, declaration) => readTransitions(slot, tokens, declaration))
    if (parsed.kind === "unknown") throw new Unsupported(node.site, parsed.reason)
    return parsed.kind === "value" ? parsed.value : [transitionDefaults[slot]]
  }
  const properties = part("property")
  if (properties.every((item) => item === "none")) return []
  const duration = part("duration")
  const delay = part("delay")
  const behavior = part("behavior")
  return properties.map((property, index) => ({
    property,
    duration: duration[index % duration.length]!,
    delay: delay[index % delay.length]!,
    behavior: behavior[index % behavior.length]!,
  }))
}

const initialValues: Readonly<Record<string, string>> = {
  opacity: "1",
  transform: "none",
  translate: "none",
  rotate: "none",
  scale: "none",
  filter: "none",
  "backdrop-filter": "none",
  width: "auto",
  height: "auto",
  top: "auto",
  left: "auto",
  right: "auto",
  bottom: "auto",
  "font-size": "16px",
  "border-width": "medium",
  "border-radius": "0px",
  margin: "0px",
  padding: "0px",
  color: "currentcolor",
  "background-color": "transparent",
  "z-index": "auto",
  visibility: "visible",
  display: "block",
  "pointer-events": "auto",
  "background-position": "0% 0%",
  "clip-path": "none",
  "box-shadow": "none",
  flex: "0 1 auto",
  "max-height": "none",
  "max-width": "none",
  "min-height": "auto",
  "min-width": "auto",
}
const discrete = new Set(["display", "pointer-events"])
const knownNonAnimated = new Set(["all", "position", "will-change", "contain", "container-type", "content-visibility", "touch-action", "overflow", "cursor"])
const render = (styles: DomStyles, state: DomSnapshot, node: DomNode): boolean => {
  if (!state.tree.has(node)) return false
  for (let current = state.tree.get(node); current !== undefined; current = current.parent) {
    const target = state.nodes.get(current)!
    if (target.kind === "element" && displayOf(styles, state, target) === "none") return false
  }
  return true
}

const normalize = (property: string, tokens: readonly CssToken[]): string => {
  if (property === "opacity") {
    const ratio = tokens.length === 2 && isSymbol(tokens[1], "%")
    const numeric = tokens[0]?.kind === "number" ? cssDecimal(tokens[0].value, ratio ? -2 : 0) : undefined
    return numeric === undefined ? cssText(tokens) : numeric[0] <= 0n ? "0" : numeric[0] >= numeric[1] ? "1" : `${numeric[0]}/${numeric[1]}`
  }
  return cssText(tokens).toLowerCase()
}

const valueOfProperty = (styles: DomStyles, state: DomSnapshot, node: DomNode, property: string): string => {
  if (property === "display") return displayOf(styles, state, node)
  return normalize(property, styles.tokens(state, node, property, initialValues[property] ?? ""))
}

export interface MotionEvent {
  readonly node: DomNode
  readonly type: "animationend" | "transitionend"
  readonly name: string
  readonly instance?: number
  readonly end: Rational
  readonly duration: Rational
  readonly delay: Rational
  readonly before?: string
  readonly after?: string
}

export interface MotionProjection {
  readonly sources: readonly MotionEvent[]
  readonly blocked: readonly Record<string, unknown>[]
}

export const motionEvents = (
  styles: DomStyles,
  prior: DomSnapshot | undefined,
  state: DomSnapshot,
  previous: readonly MotionEvent[],
  subjects: readonly DomNode[] = state.connected
): MotionProjection => {
  const sources: MotionEvent[] = []
  const blocked: Record<string, unknown>[] = []
  const declared = new Set(styles.sheet.rules.flatMap((row) => row.declarations.map((item) => item.property)))
  for (const node of subjects) {
    const renderedAfter = render(styles, state, node)
    const renderedBefore = prior !== undefined && render(styles, prior, node)
    if (!renderedAfter && !renderedBefore) continue
    const list = transitions(styles, state, node)
    const display = list.findLast((row) => row.property === "display" || row.property === "all")
    const delayedDisplay =
      !renderedAfter &&
      renderedBefore &&
      display?.behavior === "allow-discrete" &&
      addRat(decimalRational(display.duration), decimalRational(display.delay))[0] > 0n &&
      displayOf(styles, state, node) === "none"
    if (!renderedAfter && !delayedDisplay) continue
    const animations = renderedAfter ? styles.animations(state, node) : []
    const oldAnimations = renderedBefore ? styles.animations(prior, node) : []
    for (const [instance, item] of animations.entries()) {
      if (item.name === null) continue
      const frame = styles.keyframes(state, node, item.name)
      if (frame.kind === "unknown") throw new Unsupported(node.site, frame.reason)
      if (frame.kind !== "value") continue
      const previousSlot = oldAnimations[instance]
      if (previousSlot?.name !== item.name && oldAnimations.some((old) => old.name === item.name))
        throw new Unsupported(node.site, "An existing CSS animation moved to a new slot; its current playback clock must be remapped.")
      if (previousSlot?.name === item.name) {
        if (
          previousSlot.duration !== item.duration ||
          previousSlot.delay !== item.delay ||
          previousSlot.iteration !== item.iteration ||
          previousSlot.play !== item.play ||
          previousSlot.timeline !== item.timeline
        )
          throw new Unsupported(node.site, "An already running CSS animation changes timing or playback state.")
        const previousEvent = previous.find((old) => old.node === node && old.type === "animationend" && old.instance === instance && old.name === item.name)
        if (previousEvent !== undefined) sources.push(previousEvent)
        continue
      }
      const activeDuration = item.iteration === "infinite" ? undefined : mulRat(decimalRational(item.duration), decimalRational(item.iteration))
      if (item.play !== "running" || item.timeline !== "auto" || activeDuration === undefined) {
        blocked.push({ node: node.id, name: item.name, event: "animationend", play: item.play, timeline: item.timeline, iterations: item.iteration })
        continue
      }
      const delay = decimalRational(item.delay)
      // A zero-length active interval still visits the after phase. A
      // sufficiently negative delay starts in the after phase and fires end.
      let end = addRat(delay, activeDuration)
      if (end[0] < 0n) end = [0n, 1n]
      sources.push({ node, type: "animationend", name: item.name, instance, end, duration: activeDuration, delay })
    }
    const possible = new Set<string>()
    for (const transition of list) {
      if (transition.property === "none") continue
      if (transition.property === "all") {
        for (const property of [...declared, ...Object.keys(initialValues)]) {
          if (!property.startsWith("transition") && !property.startsWith("animation") && !knownNonAnimated.has(property)) possible.add(property)
        }
      } else possible.add(transition.property)
    }
    for (const property of possible) {
      const chosen = list.findLast((transition) => transition.property === property || transition.property === "all")
      if (chosen === undefined) continue
      const duration = decimalRational(chosen.duration)
      const delay = decimalRational(chosen.delay)
      const end = addRat(duration, delay)
      if (end[0] <= 0n) {
        blocked.push({ node: node.id, name: property, event: "transitionend", durationMs: chosen.duration, delayMs: chosen.delay })
        continue
      }
      if (!renderedBefore) {
        blocked.push({ node: node.id, name: property, event: "transitionend", reason: "no before-change rendered style" })
        continue
      }
      const before = valueOfProperty(styles, prior, node, property)
      const after = valueOfProperty(styles, state, node, property)
      const previousEvent = previous.find((item) => item.node === node && item.type === "transitionend" && item.name === property)
      if (before === after) {
        if (previousEvent !== undefined) sources.push(previousEvent)
        continue
      }
      if (previousEvent !== undefined) throw new Unsupported(node.site, "An in-flight transition is interrupted by a new value.")
      if (discrete.has(property) && chosen.behavior !== "allow-discrete") continue
      if (!Object.hasOwn(initialValues, property)) throw new Unsupported(node.site, `Interpolation and transition events for '${property}' need a computed-value model.`)
      if ((before === "auto" || after === "auto") && chosen.behavior !== "allow-discrete") {
        throw new Unsupported(node.site, `Transition of '${property}' to or from auto depends on interpolation policy.`)
      }
      sources.push({ node, type: "transitionend", name: property, end, duration, delay, before, after })
    }
  }
  return { sources, blocked }
}

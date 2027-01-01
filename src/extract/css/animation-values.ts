import { compareRat, decimalRational, mulRat } from "../../check/layout/rational"
import type { MotionDirection, MotionTiming } from "../../check/motion/timeline"
import { cssExactNumber } from "./scalar"
import { cssWide, invalid, unknown, unset, valueOf, type Reading } from "./cascade"
import { cssWords, isIdent, isSymbol, matchingEnd, splitCss, trimCss, type CssToken, type Declaration } from "./syntax"
import { cssValueText } from "./values"

export interface AnimationValues {
  readonly name: string | null
  readonly duration: number
  readonly delay: number
  readonly iteration: number | "infinite"
  readonly timing: MotionTiming
  readonly direction: MotionDirection
  readonly fill: "none" | "forwards" | "backwards" | "both"
  readonly play: "paused" | "running"
  readonly timeline: "auto" | "none"
  readonly composition: "replace" | "add" | "accumulate"
  readonly range: "normal"
}

export const initialAnimation: AnimationValues = {
  name: null,
  duration: 0,
  delay: 0,
  iteration: 1,
  timing: "smooth",
  direction: "normal",
  fill: "none",
  play: "running",
  timeline: "auto",
  composition: "replace",
  range: "normal",
}

const validTimeToken = (tokens: readonly CssToken[]): boolean =>
  tokens.length === 2 && tokens[0]?.kind === "number" && tokens[1]?.gap !== true && (isIdent(tokens[1], "ms") || isIdent(tokens[1], "s"))

const animationTime = (tokens: readonly CssToken[]): number | undefined => (validTimeToken(tokens) ? cssExactNumber(tokens[0]!.value, isIdent(tokens[1], "s") ? 3 : 0) : undefined)

const cssNumber = (tokens: readonly CssToken[]): number | undefined => (tokens.length === 1 && tokens[0]?.kind === "number" ? cssExactNumber(tokens[0].value) : undefined)

export const timingFunction = (tokens: readonly CssToken[]): Reading<MotionTiming> => {
  const first = tokens[0]
  if (tokens.length === 1) {
    if (["linear", "ease", "ease-in", "ease-out", "ease-in-out"].some((name) => isIdent(first, name))) return valueOf("smooth")
    if (isIdent(first, "step-start")) return valueOf("step-start")
    if (isIdent(first, "step-end")) return valueOf("step-end")
  }
  if (first?.kind !== "ident" || !isSymbol(tokens[1], "(") || matchingEnd(tokens, 1) !== tokens.length - 1) return invalid
  const parts = splitCss(tokens.slice(2, -1), (token) => isSymbol(token, ","))
  if (isIdent(first, "cubic-bezier") && parts.length === 4) {
    const [x1, y1, x2, y2] = parts.map(cssNumber)
    if (x1 === undefined || x2 === undefined || y1 === undefined || y2 === undefined) {
      return parts.every((part) => part.length === 1 && part[0]?.kind === "number") ? unknown("cubic-bezier control point exceeds the supported exact decimal range") : invalid
    }
    if (x1 < 0 || x1 > 1 || x2 < 0 || x2 > 1) return invalid
    return y1 >= 0 && y1 <= y2 && y2 <= 1 ? valueOf("smooth") : unknown("cubic-bezier easing may reverse or overshoot its endpoints")
  }
  if (isIdent(first, "steps") && (parts.length === 1 || parts.length === 2)) {
    const steps = cssNumber(parts[0]!)
    if (steps === undefined || !Number.isSafeInteger(steps) || steps < 1) return invalid
    const position = parts.length === 1 ? "end" : cssValueText(parts[1]!).toLowerCase()
    if (steps === 1 && (position === "start" || position === "jump-start")) return valueOf("step-start")
    if (steps === 1 && (position === "end" || position === "jump-end")) return valueOf("step-end")
    if (steps === 1 && position === "jump-none") return invalid
    return ["start", "end", "jump-start", "jump-end", "jump-none", "jump-both"].includes(position) ? valueOf("smooth") : invalid
  }
  if (isIdent(first, "linear")) return unknown("linear() easing requires examination of its output stops")
  return unknown(`unsupported easing '${cssValueText(tokens)}'`)
}

const animationName = (tokens: readonly CssToken[]): Reading<string | null> => {
  const name = tokens[0]
  if (tokens.length !== 1 || name === undefined) return invalid
  if (name.kind === "string") return valueOf(name.value)
  if (name.kind !== "ident" || isIdent(name, "default") || cssWide(tokens) !== undefined) return invalid
  return valueOf(isIdent(name, "none") ? null : name.value)
}

const splitDirection = (token: string): token is MotionDirection => ["normal", "reverse", "alternate", "alternate-reverse"].includes(token)
const splitFill = (token: string): token is AnimationValues["fill"] => ["none", "forwards", "backwards", "both"].includes(token)

const libraryShorthand = (tokens: readonly CssToken[]): Reading<AnimationValues> => {
  const data: { -readonly [Key in keyof AnimationValues]: AnimationValues[Key] } = { ...initialAnimation }
  const set = new Set<keyof AnimationValues>()
  for (const item of cssWords(tokens)) {
    const word = item.length === 1 && item[0]?.kind === "ident" ? item[0].value.toLowerCase() : undefined
    const time = animationTime(item)
    if (time === undefined && validTimeToken(item)) return unknown("animation time exceeds the supported exact decimal range")
    const timing = timingFunction(item)
    const numeric = cssNumber(item)
    if (time !== undefined || word === "auto") {
      const slot = set.has("duration") ? "delay" : "duration"
      if (set.has(slot) || (slot === "duration" && (time ?? 0) < 0) || (slot === "delay" && time === undefined)) return invalid
      data[slot] = time ?? 0
      set.add(slot)
    } else if (timing.kind === "unknown") return timing
    else if (timing.kind === "value" && !set.has("timing")) {
      data.timing = timing.value
      set.add("timing")
    } else if ((numeric !== undefined || word === "infinite") && !set.has("iteration")) {
      if (numeric !== undefined && (numeric < 0 || numeric > 1e12)) return numeric < 0 ? invalid : unknown("animation iteration count exceeds the supported bound")
      data.iteration = numeric ?? "infinite"
      set.add("iteration")
    } else if (word !== undefined && splitDirection(word) && !set.has("direction")) {
      data.direction = word
      set.add("direction")
    } else if (word !== undefined && splitFill(word) && !set.has("fill")) {
      data.fill = word
      set.add("fill")
    } else if ((word === "paused" || word === "running") && !set.has("play")) {
      data.play = word
      set.add("play")
    } else {
      if (item.length === 1 && item[0]?.kind === "number" && numeric === undefined) return unknown("animation iteration count exceeds the supported exact decimal range")
      const name = animationName(item)
      if (name.kind !== "value" || set.has("name")) return invalid
      data.name = name.value
      set.add("name")
    }
  }
  return valueOf(data)
}

const longhand = (slot: keyof AnimationValues, tokens: readonly CssToken[]): Reading<AnimationValues[keyof AnimationValues]> => {
  const first = tokens[0]
  const word = tokens.length === 1 && first?.kind === "ident" ? first.value.toLowerCase() : undefined
  if (slot === "name") return animationName(tokens)
  if (slot === "timing") return timingFunction(tokens)
  if (slot === "duration" || slot === "delay") {
    if (slot === "duration" && word === "auto") return valueOf(0)
    const time = animationTime(tokens)
    if (time !== undefined) return slot === "duration" && time < 0 ? invalid : valueOf(time)
    if (validTimeToken(tokens)) return unknown("animation time exceeds the supported exact decimal range")
    return isSymbol(tokens[1], "(") ? unknown(`time expression '${cssValueText(tokens)}' needs CSS math evaluation`) : invalid
  }
  if (slot === "iteration") {
    if (word === "infinite") return valueOf("infinite")
    const n = cssNumber(tokens)
    if (n === undefined) return tokens.length === 1 && first?.kind === "number" ? unknown("animation iteration count exceeds the supported exact decimal range") : invalid
    if (n < 0) return invalid
    return n <= 1e12 ? valueOf(n) : unknown("animation iteration count exceeds the supported bound")
  }
  if (slot === "direction") return word !== undefined && splitDirection(word) ? valueOf(word) : invalid
  if (slot === "fill") return word !== undefined && splitFill(word) ? valueOf(word) : invalid
  if (slot === "play") return word === "running" || word === "paused" ? valueOf(word) : invalid
  if (slot === "composition") return word === "replace" || word === "add" || word === "accumulate" ? valueOf(word) : invalid
  if (slot === "timeline") return word === "auto" || word === "none" ? valueOf(word) : unknown(`timeline '${cssValueText(tokens)}' is not a document time animation`)
  return word === "normal" ? valueOf(word) : unknown(`animation range '${cssValueText(tokens)}' needs timeline geometry`)
}

export const animationSlot = <Slot extends keyof AnimationValues>(slot: Slot, tokens: readonly CssToken[], declaration: Declaration): Reading<readonly AnimationValues[Slot][]> => {
  const wide = cssWide(tokens)
  if (wide === "initial" || wide === "unset") return unset
  if (wide !== undefined) return unknown(`animation ${slot} depends on ${wide}`)
  const entries = splitCss(tokens, (token) => isSymbol(token, ","))
  const out: AnimationValues[Slot][] = []
  for (const entry of entries) {
    if (entry.length === 0) return invalid
    const result = declaration.property === "animation" ? libraryShorthand(entry) : longhand(slot, trimCss(entry))
    if (result.kind !== "value") return result
    out.push((declaration.property === "animation" ? (result.value as AnimationValues)[slot] : result.value) as AnimationValues[Slot])
  }
  return valueOf(out)
}

/** CSS animation-name determines the number of entries. Other lists repeat and truncate. */
export const resolvedAnimations = (values: import("./values").StyleValues): import("./cascade").CssValue<readonly AnimationValues[]> => {
  const read = <Slot extends keyof AnimationValues>(slot: Slot, property: string, shorthands = ["animation"]) =>
    values.read(property, shorthands, (tokens, declaration) => animationSlot(slot, tokens, declaration))
  const name = read("name", "animation-name")
  if (name.kind === "unknown") return name
  if (name.kind !== "value" || name.value.every((entry) => entry === null)) return valueOf([])
  const withName = (animations: readonly AnimationValues[]): import("./cascade").CssValue<readonly AnimationValues[]> =>
    name.declaration === undefined ? valueOf(animations) : { kind: "value", value: animations, declaration: name.declaration }
  const duration = read("duration", "animation-duration")
  if (duration.kind === "unknown") return duration
  const iteration = read("iteration", "animation-iteration-count")
  if (iteration.kind === "unknown") return iteration
  const play = read("play", "animation-play-state")
  if (play.kind === "unknown") return play
  const timeline = read("timeline", "animation-timeline")
  if (timeline.kind === "unknown") return timeline

  const at = <Slot extends keyof AnimationValues>(value: import("./cascade").CssValue<readonly AnimationValues[Slot][]>, slot: Slot, index: number): AnimationValues[Slot] =>
    value.kind === "value" ? value.value[index % value.value.length]! : initialAnimation[slot]
  const bound = name.value.map((entry, index): AnimationValues => ({
    ...initialAnimation,
    name: entry,
    duration: at(duration, "duration", index),
    iteration: at(iteration, "iteration", index),
    play: at(play, "play", index),
    timeline: at(timeline, "timeline", index),
  }))
  if (bound.every(isInactiveAnimation)) return withName(bound)
  const timing = read("timing", "animation-timing-function")
  if (timing.kind === "unknown") return timing
  const delay = read("delay", "animation-delay")
  if (delay.kind === "unknown") return delay
  const direction = read("direction", "animation-direction")
  if (direction.kind === "unknown") return direction
  const fill = read("fill", "animation-fill-mode")
  if (fill.kind === "unknown") return fill
  const composition = read("composition", "animation-composition")
  if (composition.kind === "unknown") return composition
  for (const property of ["animation-range-start", "animation-range-end"]) {
    const range = read("range", property, ["animation", "animation-range"])
    if (range.kind === "unknown") return range
  }
  return withName(
    bound.map((entry, index) => ({
      ...entry,
      timing: at(timing, "timing", index),
      delay: at(delay, "delay", index),
      direction: at(direction, "direction", index),
      fill: at(fill, "fill", index),
      composition: at(composition, "composition", index),
    }))
  )
}

export const isInactiveAnimation = (animation: AnimationValues): boolean =>
  animation.name === null ||
  animation.duration === 0 ||
  animation.iteration === 0 ||
  animation.play === "paused" ||
  animation.timeline === "none" ||
  (animation.delay < 0 &&
    animation.iteration !== "infinite" &&
    compareRat(decimalRational(-animation.delay), mulRat(decimalRational(animation.duration), decimalRational(animation.iteration))) >= 0)

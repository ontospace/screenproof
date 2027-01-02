import type { AnimationIterationCount, AnimationName, EasingFunction, Time } from "lightningcss"
import { compareRat, decimalRational, mulRat } from "../../check/layout/rational"
import type { MotionDirection, MotionTiming } from "../../check/motion/timeline"
import { typedValue } from "../../lang/css/declaration"
import { authoredNumbers, type AuthoredNumbers } from "../../lang/css/math"
import { cssExactNumber } from "./scalar"
import { cssWide, invalid, unknown, unset, valueOf, type Reading } from "./cascade"
import { cssText, isIdent, isSymbol, splitCss, trimCss, type CssToken, type Declaration } from "./syntax"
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

export const exactTime = (time: Time, numbers: AuthoredNumbers): number | undefined => {
  const seconds = time.type === "seconds"
  const lexeme = numbers.decimal(time.value, seconds ? "s" : "ms")
  return lexeme === undefined ? undefined : cssExactNumber(lexeme, seconds ? 3 : 0)
}

const exactNumber = (value: number, numbers: AuthoredNumbers): number | undefined => {
  const lexeme = numbers.decimal(value, "")
  return lexeme === undefined ? undefined : cssExactNumber(lexeme)
}

export const easing = (value: EasingFunction, numbers: AuthoredNumbers): Reading<MotionTiming> => {
  if (value.type === "cubic-bezier") {
    const [x1, y1, x2, y2] = [value.x1, value.y1, value.x2, value.y2].map((point) => exactNumber(point, numbers))
    if (x1 === undefined || x2 === undefined || y1 === undefined || y2 === undefined) return unknown("cubic-bezier control point exceeds the supported exact decimal range")
    if (x1 < 0 || x1 > 1 || x2 < 0 || x2 > 1) return invalid
    return y1 >= 0 && y1 <= y2 && y2 <= 1 ? valueOf("smooth") : unknown("cubic-bezier easing may reverse or overshoot its endpoints")
  }
  if (value.type !== "steps") return valueOf("smooth")
  const position = value.position?.type ?? "end"
  if (value.count < 1 || (value.count === 1 && position === "jump-none")) return invalid
  return valueOf(value.count === 1 && position === "start" ? "step-start" : value.count === 1 && position === "end" ? "step-end" : "smooth")
}

const single = <Item>(items: readonly Item[] | undefined): Item | undefined => (items?.length === 1 ? items[0] : undefined)

/** A value that the parser rejects is invalid when it is one plain component, and unknown when a function can give it meaning. */
const rejected = (tokens: readonly CssToken[], subject: string): Reading<never> =>
  tokens.some((token) => isSymbol(token, "(")) ? unknown(`unsupported ${subject} '${cssValueText(tokens)}'`) : invalid

export const timingFunction = (tokens: readonly CssToken[]): Reading<MotionTiming> => {
  const typed = single(typedValue("animation-timing-function", cssText(tokens)))
  if (typed !== undefined) return easing(typed, authoredNumbers(tokens))
  return isIdent(tokens[0], "linear") ? unknown("linear() easing requires examination of its output stops") : rejected(tokens, "easing")
}

const animationName = (name: AnimationName): Reading<string | null> => {
  if (name.type === "none") return valueOf(null)
  return name.type === "ident" && name.value.toLowerCase() === "default" ? invalid : valueOf(name.value)
}

const iterationCount = (count: AnimationIterationCount, numbers: AuthoredNumbers): Reading<number | "infinite"> => {
  if (count.type === "infinite") return valueOf("infinite")
  const value = exactNumber(count.value, numbers)
  if (value === undefined) return unknown("animation iteration count exceeds the supported exact decimal range")
  if (value < 0) return invalid
  return value <= 1e12 ? valueOf(value) : unknown("animation iteration count exceeds the supported bound")
}

export const inexactTime = unknown("animation time exceeds the supported exact decimal range")

const libraryShorthand = (tokens: readonly CssToken[]): Reading<AnimationValues> => {
  // The `auto` duration equals zero for a document timeline.
  const timed = tokens.map((token) => (isIdent(token, "auto") ? { ...token, value: "0s", text: "0s" } : token))
  const typed = single(typedValue("animation", cssText(timed)))
  if (typed === undefined)
    return tokens.some((token) => isIdent(token, "linear")) && tokens.some((token) => isSymbol(token, "("))
      ? unknown("linear() easing requires examination of its output stops")
      : rejected(tokens, "animation")
  const numbers = authoredNumbers(tokens)
  const timing = easing(typed.timingFunction, numbers)
  if (timing.kind !== "value") return timing
  const iteration =
    typed.iterationCount.type === "number" && typed.iterationCount.value === 1 && numbers.decimal(1, "") === undefined ? valueOf(1) : iterationCount(typed.iterationCount, numbers)
  if (iteration.kind !== "value") return iteration
  const name = animationName(typed.name)
  if (name.kind !== "value") return name
  const duration = typed.duration.value === 0 ? 0 : exactTime(typed.duration, numbers)
  const delay = typed.delay.value === 0 ? 0 : exactTime(typed.delay, numbers)
  if (duration === undefined || delay === undefined) return inexactTime
  if (duration < 0) return invalid
  return valueOf({
    ...initialAnimation,
    name: name.value,
    duration,
    delay,
    iteration: iteration.value,
    timing: timing.value,
    direction: typed.direction,
    fill: typed.fillMode,
    play: typed.playState,
  })
}

const longhand = (slot: keyof AnimationValues, tokens: readonly CssToken[]): Reading<AnimationValues[keyof AnimationValues]> => {
  const text = cssText(tokens)
  const numbers = authoredNumbers(tokens)
  const keyword = <Value extends string>(value: Value | undefined): Reading<Value> => (value === undefined ? rejected(tokens, `animation ${slot}`) : valueOf(value))
  switch (slot) {
    case "name": {
      const name = single(typedValue("animation-name", text))
      return name === undefined ? rejected(tokens, "animation name") : animationName(name)
    }
    case "timing":
      return timingFunction(tokens)
    case "duration":
    case "delay": {
      if (slot === "duration" && tokens.length === 1 && isIdent(tokens[0], "auto")) return valueOf(0)
      const typed = single(typedValue(slot === "duration" ? "animation-duration" : "animation-delay", text))
      if (typed === undefined) return tokens.some((token) => isSymbol(token, "(")) ? unknown(`time expression '${cssValueText(tokens)}' needs CSS math evaluation`) : invalid
      const time = exactTime(typed, numbers)
      if (time === undefined) return inexactTime
      return slot === "duration" && time < 0 ? invalid : valueOf(time)
    }
    case "iteration": {
      const count = single(typedValue("animation-iteration-count", text))
      return count === undefined ? rejected(tokens, "animation iteration count") : iterationCount(count, numbers)
    }
    case "direction":
      return keyword(single(typedValue("animation-direction", text)))
    case "fill":
      return keyword(single(typedValue("animation-fill-mode", text)))
    case "play":
      return keyword(single(typedValue("animation-play-state", text)))
    case "composition":
      return keyword(single(typedValue("animation-composition", text)))
    case "timeline": {
      const timeline = single(typedValue("animation-timeline", text))
      return timeline?.type === "auto" || timeline?.type === "none" ? valueOf(timeline.type) : unknown(`timeline '${cssValueText(tokens)}' is not a document time animation`)
    }
    default:
      return tokens.length === 1 && isIdent(tokens[0], "normal") ? valueOf("normal") : unknown(`animation range '${cssValueText(tokens)}' needs timeline geometry`)
  }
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

// Typed readers for the transition shorthand and its longhands, shared by the DOM and compositor models.
import { propertyName, typedValue } from "../../lang/css/declaration"
import { authoredNumbers } from "../../lang/css/math"
import { easing, exactTime, inexactTime } from "./animation-values"
import { cssWide, invalid, unknown, unset, valueOf, type Reading } from "./cascade"
import { cssText, cssWords, isIdent, isSymbol, splitCss, type CssToken, type Declaration } from "./syntax"

export interface Transition {
  readonly property: string
  readonly duration: number
  readonly delay: number
  readonly behavior: "normal" | "allow-discrete"
}

export const transitionDefaults: Transition = { property: "all", duration: 0, delay: 0, behavior: "normal" }

const lowerName = (id: object): string => {
  const name = propertyName(id)
  return name.startsWith("--") ? name : name.toLowerCase()
}

const needsMath = (tokens: readonly CssToken[], subject: string): Reading<never> =>
  tokens.some((token) => isSymbol(token, "(")) ? unknown(`A CSS ${subject} expression needs browser computation.`) : invalid

const transitionItem = (tokens: readonly CssToken[]): Reading<Transition> => {
  // lightningcss has no transition-behavior component. It can appear once, in any position.
  const isBehavior = (word: readonly CssToken[]): boolean => word.length === 1 && (isIdent(word[0], "normal") || isIdent(word[0], "allow-discrete"))
  const words = cssWords(tokens)
  const behaviors = words.filter(isBehavior)
  if (behaviors.length > 1) return invalid
  const behavior = isIdent(behaviors[0]?.[0], "allow-discrete") ? "allow-discrete" : "normal"
  // The output stops of linear() do not change the time of an event.
  const rest = words.filter((word) => !isBehavior(word)).map((word) => (isIdent(word[0], "linear") && isSymbol(word[1], "(") ? "linear" : cssText(word)))
  if (rest.length === 0) return valueOf({ ...transitionDefaults, behavior })
  const items = typedValue("transition", rest.join(" "))
  const item = items?.[0]
  if (item === undefined || items?.length !== 1) return needsMath(tokens, "transition")
  const numbers = authoredNumbers(tokens)
  if (easing(item.timingFunction, numbers).kind === "invalid") return invalid
  const duration = item.duration.value === 0 ? 0 : exactTime(item.duration, numbers)
  const delay = item.delay.value === 0 ? 0 : exactTime(item.delay, numbers)
  if (duration === undefined || delay === undefined) return inexactTime
  return duration < 0 ? invalid : valueOf({ property: lowerName(item.property), duration, delay, behavior })
}

const longhand = <K extends keyof Transition>(key: K, tokens: readonly CssToken[]): Reading<Transition[K]> => {
  const text = cssText(tokens)
  const read = (): Reading<Transition[keyof Transition]> => {
    if (key === "delay" || key === "duration") {
      const [time] = typedValue(key === "delay" ? "transition-delay" : "transition-duration", text) ?? []
      if (time === undefined) return needsMath(tokens, "time")
      const value = exactTime(time, authoredNumbers(tokens))
      return value === undefined ? inexactTime : key === "duration" && value < 0 ? invalid : valueOf(value)
    }
    if (key === "property") {
      const [id] = typedValue("transition-property", text) ?? []
      return id === undefined ? invalid : valueOf(lowerName(id))
    }
    const word = tokens.length === 1 ? text.toLowerCase() : ""
    return word === "normal" || word === "allow-discrete" ? valueOf(word) : invalid
  }
  return read() as Reading<Transition[K]>
}

/** One component of every item in a transition list. Times are in milliseconds. */
export const readTransitions = <K extends keyof Transition>(key: K, tokens: readonly CssToken[], declaration: Declaration): Reading<readonly Transition[K][]> => {
  const wide = cssWide(tokens)
  if (wide === "initial" || wide === "unset") return unset
  if (wide !== undefined) return { kind: "unknown", reason: `Transition '${key}' depends on '${wide}'.` }
  const result: Transition[K][] = []
  for (const item of splitCss(tokens, (token) => isSymbol(token, ","))) {
    if (item.length === 0) return invalid
    if (declaration.property === "transition") {
      const parsed = transitionItem(item)
      if (parsed.kind !== "value") return parsed
      result.push(parsed.value[key])
    } else {
      const parsed = longhand(key, item)
      if (parsed.kind !== "value") return parsed
      result.push(parsed.value)
    }
  }
  if (key === "property" && result.length > 1 && result.some((item) => item === "none")) return invalid
  return valueOf(result)
}

import { parseColor, type ColorInput } from "../../check/color/contrast"
import { compareRat, formatRat, type Rational } from "../../check/layout/rational"
import { parseAnimationOffset, type KeyframeStop, type MotionAnimationSpec } from "../../check/motion/flash"
import { isInactiveAnimation, resolvedAnimations, timingFunction, type AnimationValues } from "./animation-values"
import { cssWide, styleAnchors, invalid, unknown, unset, valueOf, type CssValue, type Reading } from "./cascade"
import { colorPropertyValue, effectiveColorInput, paintIssue, readBackgroundColor, readBackgroundImage, singleColor, usesCurrentColor } from "./color"
import { caseId, lowerCases, type CssCaseSite, type Modeled, type ModelInput } from "./model"
import { isSymbol, tokenizeCss, type CssToken, type Declaration, type KeyframesRule } from "./syntax"
import { cssValueText, type StyleValues } from "./values"

export type MotionFlashInput = MotionAnimationSpec

interface AnimationTrack {
  readonly property: string
  readonly spec: MotionAnimationSpec
}

export interface CssMotionCase {
  readonly site: CssCaseSite
  readonly tracks: readonly AnimationTrack[]
  readonly incomplete: readonly string[]
  readonly reducedMotion: boolean
  readonly running: readonly AnimationValues[]
  readonly inactive: boolean
}

const tracked = new Set(["color", "background-color", "background", "opacity"])
const keyframeMetadata = new Set(["animation-timing-function", "animation-composition"])

interface Frame {
  readonly offset: Rational
  readonly declarations: readonly Declaration[]
}

const mergeFrames = (keyframes: KeyframesRule): CssValue<readonly Frame[]> => {
  const frames = new Map<string, Frame>()
  for (const { offsets, declarations } of keyframes.frames) {
    const parsed = offsets.map(parseAnimationOffset)
    if (parsed.some((offset) => offset === undefined)) {
      if (offsets.map((offset) => tokenizeCss(offset)).some((tokens) => tokens[0]?.kind === "ident" && isSymbol(tokens.at(-1), "%")))
        return unknown("relative keyframe offsets need an animation attachment range")
      // Invalid keyframe selector lists are ignored, including their declarations.
      continue
    }
    for (const offset of parsed) {
      const key = formatRat(offset!)
      const previous = frames.get(key)
      frames.set(key, { offset: offset!, declarations: [...(previous?.declarations ?? []), ...declarations.filter((declaration) => !declaration.important)] })
    }
  }
  return valueOf([...frames.values()].sort((a, b) => compareRat(a.offset, b.offset)))
}

const readOpacity = (tokens: readonly CssToken[]): Reading<number> => {
  const keyword = cssWide(tokens)
  if (keyword === "initial" || keyword === "unset") return unset
  if (keyword !== undefined) return unknown(`opacity ${keyword} needs an inherited value`)
  const first = tokens[0]
  if (first?.kind !== "number" || tokens.length > 2 || (tokens.length === 2 && !isSymbol(tokens[1], "%"))) return unknown(`opacity '${cssValueText(tokens)}' needs computed values`)
  const opacity = Number(first.value) / (tokens.length === 2 ? 100 : 1)
  return Number.isFinite(opacity) ? valueOf(Math.max(0, Math.min(1, opacity))) : invalid
}

const localPaint = (values: StyleValues, paint: "color" | "background-color"): CssValue<string> =>
  paint === "color" ? values.read("color", [], singleColor) : values.read("background-color", ["background"], readBackgroundColor)

const runFrame = <T>(
  frame: Frame,
  values: StyleValues,
  selector: (declaration: Declaration) => boolean,
  read: (tokens: readonly CssToken[], declaration: Declaration) => Reading<T>
): CssValue<T> => {
  for (let i = frame.declarations.length - 1; i >= 0; i -= 1) {
    const declaration = frame.declarations[i]!
    if (!selector(declaration)) continue
    const supplied = values.specified(declaration.value)
    if (supplied.kind !== "value") return supplied
    const lowered = read(supplied.value, declaration)
    if (lowered.kind !== "invalid") return lowered
  }
  return { kind: "missing" }
}

const getOpacityBackdrop = (values: StyleValues, own: string | undefined): CssValue<{ readonly foreground: ColorInput; readonly background: ColorInput }> => {
  const ownColor = own === undefined ? undefined : parseColor(own)
  if (!ownColor?.ok || ownColor.value.a.lo < 1) return unknown("opacity keyframes need a known opaque animated surface")
  const rootPaint = paintIssue(values, true, true)
  if (rootPaint !== undefined) return unknown(rootPaint)
  const rootBg = values.read("background-color", ["background"], readBackgroundColor, true)
  if (rootBg.kind === "unknown") return rootBg
  const rootColor = values.read("color", [], singleColor, true)
  const backdrop = colorPropertyValue(rootBg, colorPropertyValue(rootColor, undefined))
  if (backdrop === undefined || !parseColor(backdrop).ok) return unknown("opacity keyframes need a known opaque scrollport backdrop")
  return valueOf({ foreground: ownColor.value, background: backdrop })
}

const animatedPaint = (
  animation: AnimationValues,
  frames: readonly Frame[],
  values: StyleValues,
  property: "color" | "background-color" | "opacity",
  name: string
): CssValue<MotionAnimationSpec> => {
  const readProperty = (declaration: Declaration): boolean => declaration.property === property || (property === "background-color" && declaration.property === "background")
  if (!frames.some((frame) => frame.declarations.some(readProperty))) return { kind: "missing" }

  const underlying = property === "opacity" ? values.read("opacity", [], readOpacity) : localPaint(values, property)
  if ((underlying.kind === "value" || underlying.kind === "unset") && underlying.declaration?.important) return { kind: "missing" }
  if (underlying.kind === "unknown") return underlying
  const current = localPaint(values, "color")
  const base = property === "opacity" ? values.read("background-color", ["background"], readBackgroundColor) : undefined
  const backdrop = base === undefined ? undefined : getOpacityBackdrop(values, colorPropertyValue(base, colorPropertyValue(current, undefined)))
  if (backdrop !== undefined && backdrop.kind !== "value") return backdrop.kind === "unknown" ? backdrop : unknown("opacity backdrop cannot be modeled")
  const toColor = (value: CssValue<number | string>): CssValue<ColorInput> => {
    if (value.kind !== "value") return value
    if (typeof value.value === "number") {
      if (backdrop?.kind !== "value") return unknown("opacity backdrop cannot be modeled")
      const fg = parseColor(backdrop.value.foreground)
      if (!fg.ok) return unknown(fg.reason)
      return effectiveColorInput(fg.value, backdrop.value.background, value.value)
    }
    if (usesCurrentColor(value.value)) {
      const color = property === "color" ? undefined : colorPropertyValue(value as CssValue<string>, colorPropertyValue(current, undefined))
      return color === undefined ? unknown("currentcolor in a keyframe depends on inherited color") : valueOf(color)
    }
    if (value.value === "inherit") return unknown("keyframe uses inherited paint without an actual ancestor")
    return valueOf(value.value)
  }

  const points: KeyframeStop[] = []
  const visit = (frame: Frame, sample: CssValue<number | string>): CssValue<KeyframeStop> => {
    const paint = toColor(sample)
    if (paint.kind !== "value") return paint
    const timing = runFrame(frame, values, (declaration) => declaration.property === "animation-timing-function", timingFunction)
    if (timing.kind === "unknown") return timing
    return valueOf({
      offset: Number(frame.offset[0]) / Number(frame.offset[1]),
      offsetExact: formatRat(frame.offset),
      color: paint.value,
      ...(timing.kind === "value" ? { timing: timing.value } : {}),
    })
  }
  for (const frame of frames) {
    const sample =
      property === "opacity" ? runFrame(frame, values, readProperty, readOpacity) : runFrame(frame, values, readProperty, property === "color" ? singleColor : readBackgroundColor)
    if (sample.kind === "missing") continue
    const point = visit(frame, sample.kind === "unset" ? underlying : sample)
    if (point.kind !== "value") return point.kind === "unknown" ? point : unknown(`'${property}' keyframe has no computed paint value`)
    points.push(point.value)
  }
  if (points.length === 0) return { kind: "missing" }
  for (const offset of [0, 1] as const) {
    if (points.some((point) => point.offsetExact === String(offset))) continue
    const sample = property === "opacity" && (underlying.kind === "missing" || underlying.kind === "unset") ? valueOf(1) : underlying
    const endpoint = visit({ offset: [BigInt(offset), 1n], declarations: [] }, sample)
    if (endpoint.kind !== "value")
      return endpoint.kind === "unknown" ? endpoint : unknown(`'${property}' needs the underlying paint of its implicit ${offset === 0 ? "start" : "end"} keyframe`)
    points.push(endpoint.value)
  }
  const boundaryTransitions = animation.iteration === "infinite" || animation.fill === "forwards" || animation.fill === "both" ? 1 : 2
  return valueOf({
    name,
    keyframes: points,
    durationMs: animation.duration,
    iterationCount: animation.iteration,
    delayMs: animation.delay,
    direction: animation.direction,
    timing: animation.timing,
    boundaryTransitions,
  })
}

export const lowerMotion = (input: ModelInput): readonly Modeled<CssMotionCase>[] =>
  lowerCases<CssMotionCase>(
    "motion",
    input,
    styleAnchors(input.rules, (property) => property === "animation" || property === "animation-name"),
    (values, cascade, site) => {
      const resolved = resolvedAnimations(values)
      if (resolved.kind === "unknown") return resolved.reason
      if (resolved.kind !== "value") return undefined
      if (
        resolved.declaration !== undefined &&
        !input.rules.some((rule) => rule.file === site.file && rule.line === site.line && rule.declarations.some(({ order }) => order === resolved.declaration!.order))
      )
        return undefined
      const reducedMotion = cascade.input.environment.reducedMotion === "reduce"
      const running: AnimationValues[] = []
      const tracks: AnimationTrack[] = []
      const incomplete: string[] = []
      for (const entry of resolved.value) {
        if (isInactiveAnimation(entry) || entry.name === null) continue
        const definition = cascade.keyframes(entry.name)
        if (definition.kind === "missing") continue
        if (definition.kind !== "value") {
          if (definition.kind === "unknown") incomplete.push(definition.reason)
          continue
        }
        const merged = mergeFrames(definition.value)
        if (merged.kind === "unknown") {
          incomplete.push(merged.reason)
          continue
        }
        if (merged.kind !== "value" || merged.value.length === 0) continue

        const allProperties = new Set(merged.value.flatMap((frame) => frame.declarations.map((declaration) => declaration.property)))
        if (allProperties.size === 0) continue
        running.push(entry)
        if (entry.composition !== "replace" || allProperties.has("animation-composition")) {
          incomplete.push(`animation '${entry.name}' uses composited keyframes`)
          continue
        }
        const other = [...allProperties].filter((property) => !tracked.has(property) && !keyframeMetadata.has(property))
        if (other.length > 0) incomplete.push(`animation '${entry.name}' needs rendered paint for ${other.join(", ")}`)
        if ([...allProperties].some((property) => tracked.has(property))) {
          const paint = paintIssue(values, false, true)
          if (paint !== undefined && !paint.startsWith("paint effect 'opacity:")) {
            incomplete.push(paint)
            continue
          }
        }
        if (
          merged.value.some((frame) => {
            const layer = runFrame(frame, values, (decl) => decl.property === "background" || decl.property === "background-image", readBackgroundImage)
            return layer.kind === "unknown" || (layer.kind === "value" && layer.value)
          })
        ) {
          incomplete.push(`animation '${entry.name}' may paint an image or gradient in a keyframe`)
          continue
        }
        if (allProperties.has("opacity") && cascade.hasAncestorDeclaration("background-color", ["background"])) {
          incomplete.push("opacity keyframes may composite over an intermediate ancestor")
          continue
        }
        for (const property of ["background-color", "color", "opacity"] as const) {
          const track = animatedPaint(entry, merged.value, values, property, `${caseId(site)} @keyframes ${entry.name} [${property}]`)
          if (track.kind === "value") tracks.push({ property, spec: track.value })
          else if (track.kind === "unknown") incomplete.push(track.reason)
        }
      }
      const overlappingTrack = tracks.some((track, index) => tracks.slice(index + 1).some((next) => next.property === track.property))
      if (running.length > 1) incomplete.push("concurrent animation layers need a combined visible transition trace")
      if (tracks.length > 1 && running.length === 1) incomplete.push("multiple animated paint tracks need a combined visible transition trace")
      return {
        site,
        tracks: overlappingTrack || (running.length > 1 && tracks.length < running.length) ? [] : tracks,
        incomplete,
        reducedMotion,
        running,
        inactive: running.length === 0 && incomplete.length === 0,
      }
    }
  )

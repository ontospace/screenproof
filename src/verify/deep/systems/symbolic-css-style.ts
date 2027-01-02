// Style properties and stacking-context classification.
import { typedValue } from "../../../lang/css/declaration"
import { baseProperty, propertyKeywords } from "../../../lang/css/shorthand"
import { componentValues, cssText, cssWords, isIdent } from "../../../lang/css/tokens"

export interface StyleProps {
  position?: string
  zIndex?: number | "auto"
  opacity?: number
  transform?: string
  willChange?: string
  filter?: string
  isolation?: string
  contain?: string
  overflow?: string
  overflowX?: string
  overflowY?: string
  top?: string
  left?: string
  width?: string
  minWidth?: string
  maxWidth?: string
  height?: string
  minHeight?: string
  maxHeight?: string
  display?: string
  visibility?: string
  background?: string
  geometryUnknown?: boolean
  /** Effects that make a stacking context or a containing block for fixed descendants. */
  effects?: Map<string, string>
  /** An effect whose result differs between browsers or cannot be read. */
  uncertainEffect?: string
}

const sides = (prefix: string): readonly string[] => ["top", "right", "bottom", "left"].map((side) => `${prefix}${side}`)
const logicalNames: Readonly<Record<string, string>> = {
  "block-size": "height",
  "inline-size": "width",
  "min-block-size": "min-height",
  "min-inline-size": "min-width",
  "max-block-size": "max-height",
  "max-inline-size": "max-width",
  "inset-block-start": "top",
  "inset-block-end": "bottom",
  "inset-inline-start": "left",
  "inset-inline-end": "right",
  "overflow-block": "overflow-y",
  "overflow-inline": "overflow-x",
}
const logicalPairs: Readonly<Record<string, readonly [string, string]>> = { "inset-block": ["top", "bottom"], "inset-inline": ["left", "right"] }

/** Split a box shorthand and map logical names. Every pair of names that sets one used value then shares one cascade slot. */
export const physicalDeclarations = (name: string, value: string, initialFlow: boolean): readonly (readonly [string, string])[] => {
  if (name.startsWith("--")) return [[name, value]]
  const property = baseProperty(name)
  const words = cssWords(componentValues(value) ?? []).map(cssText)
  const at = (index: number, fallback: number): string => words[index] ?? words[fallback] ?? words[0] ?? value
  // A substitution can supply several words of a shorthand.
  const whole = words.length === 1 && value.includes("(") && value.toLowerCase().startsWith("var(")
  if (property === "overflow") return [["overflow-x", at(0, 0)], ["overflow-y", at(1, 0)]] // prettier-ignore
  if (property === "inset") return whole ? [["geometry-unknown", value]] : sides("").map((side, index) => [side, at(index, index === 3 ? 1 : 0)])
  const pair = logicalPairs[property]
  const single = logicalNames[property]
  if (pair === undefined && single === undefined) return [[property, value]]
  if (!initialFlow || (whole && pair !== undefined)) return [["geometry-unknown", value]]
  return single !== undefined ? [[single, value]] : [[pair![0], at(0, 0)], [pair![1], at(1, 0)]] // prettier-ignore
}

/** Values that have no effect on stacking or containment. */
const neutralEffects: Readonly<Record<string, string>> = {
  translate: "none",
  rotate: "none",
  scale: "none",
  perspective: "none",
  "backdrop-filter": "none",
  "offset-path": "none",
  "transform-style": "flat",
  "content-visibility": "visible",
  "clip-path": "none",
  mask: "none",
  "mask-image": "none",
  "mix-blend-mode": "normal",
  "view-transition-name": "none",
}
const trappingEffects = new Set(["translate", "rotate", "scale", "perspective", "backdrop-filter", "offset-path", "transform-style", "content-visibility"])

const isNeutral = (property: string, value: string): boolean => [neutralEffects[property], "initial"].includes(value.trim().toLowerCase())

const applyEffect = (property: string, value: string, o: StyleProps): void => {
  // `hidden` skips the contents, so a fixed descendant is not painted, and `auto` contains layout and paint.
  if (propertyKeywords(property, componentValues(value) ?? []) === undefined) o.uncertainEffect = `${property}: ${value}`
  else (o.effects ??= new Map()).set(property, value)
}

/** Properties that change a box in a way that the geometry does not model. Font properties are absent, because no modeled length uses them. */
const geometryNames =
  /^(?:padding|margin|border(?!.*(?:color|radius|collapse|spacing|image))|inset|right|bottom|boxsizing|grid|flex|writingmode|perspective|scal|rotat|translat|clip|mask|contentvisibility|container|zoom|mixblendmode)/
const modeledNames = new Set(
  "zindex,opacity,position,transform,willchange,filter,isolation,contain,overflow,overflowx,overflowy,top,left,width,minwidth,maxwidth,height,minheight,maxheight,display,visibility,background,backgroundcolor,direction,all".split(
    ","
  )
)

/** Whether a declaration can change the modeled style. */
export const isModeledProperty = (name: string): boolean => {
  if (name.startsWith("--")) return true
  const property = baseProperty(name)
  const key = property.replaceAll("-", "")
  return property in neutralEffects || property in logicalNames || property in logicalPairs || modeledNames.has(key) || geometryNames.test(key)
}

/** A zero margin, padding or border keeps the declared size. A border box keeps it in all cases. */
const keepsBox = (key: string, value: string): boolean => {
  const words = cssWords(componentValues(value) ?? []).map((word) => cssText(word).toLowerCase())
  const zeros = words.filter((word) => word === "0" || word === "0px")
  if (key === "boxsizing") return words[0] === "border-box"
  if (key.startsWith("border")) return zeros.length === 1 && !words.some((word) => word.includes("("))
  return /^(?:margin|padding)/.test(key) && words.length > 0 && zeros.length === words.length
}

export const applyCssProp = (prop: string, value: string, o: StyleProps): void => {
  const property = prop.toLowerCase()
  if (property in neutralEffects) {
    if (isNeutral(property, value)) return
    applyEffect(property, value, o)
  }
  // Older browsers apply layout containment to a size container, and newer ones do not.
  const sizeContainer = (componentValues(value) ?? []).some((token) => isIdent(token, "size") || isIdent(token, "inline-size"))
  if ((property === "container-type" || property === "container") && sizeContainer) o.uncertainEffect = `${property}: ${value}`
  const k = property.replaceAll("-", "")
  if (k === "zindex") {
    const index = typedValue("z-index", value)
    if (index === undefined) o.geometryUnknown = true
    else o.zIndex = index.type === "auto" ? "auto" : index.value
  } else if (k === "opacity") {
    const opacity = typedValue("opacity", value)
    if (opacity === undefined) o.geometryUnknown = true
    else o.opacity = opacity
  } else if (k === "position") o.position = value
  else if (k === "transform") o.transform = value
  else if (k === "willchange") o.willChange = value
  else if (k === "filter") o.filter = value
  else if (k === "isolation") o.isolation = value
  else if (k === "contain") o.contain = value
  else if (k === "overflow") o.overflow = value
  else if (k === "overflowx") o.overflowX = value
  else if (k === "overflowy") o.overflowY = value
  else if (k === "top") o.top = value
  else if (k === "left") o.left = value
  else if (k === "width") o.width = value
  else if (k === "minwidth") o.minWidth = value
  else if (k === "maxwidth") o.maxWidth = value
  else if (k === "height") o.height = value
  else if (k === "minheight") o.minHeight = value
  else if (k === "maxheight") o.maxHeight = value
  else if ((k === "right" || k === "bottom") && value.toLowerCase() === "auto") return
  else if (k === "geometryunknown") o.geometryUnknown = true
  else if (k === "display") o.display = value
  else if (k === "visibility") o.visibility = value
  else if (k === "background" || k === "backgroundcolor") o.background = value
  else if (geometryNames.test(k) && !keepsBox(k, value)) o.geometryUnknown = true
}

const keywords = (property: string, text: string): readonly string[] => [...(propertyKeywords(property, componentValues(text) ?? []) ?? [])]
/** A non-initial value of these properties makes the element a containing block for fixed descendants. */
const containingProperties = new Set(["transform", "translate", "rotate", "scale", "perspective", "filter", "backdrop-filter"])
const stackingProperties = new Set([...containingProperties, "opacity", "clip-path", "mask", "mask-image", "mix-blend-mode", "isolation"])
const effectReasons = (s: StyleProps, applies: (property: string) => boolean): readonly string[] =>
  [...(s.effects ?? [])].flatMap(([property, value]) => (applies(property) ? [`${property}: ${value}`] : []))
const containment = new Set(["layout", "paint", "strict", "content"])

export const getStackingReasons = (s: StyleProps): string[] => {
  const r: string[] = []
  const pos = s.position ?? "static"
  if (pos === "fixed" || pos === "sticky") r.push(`position: ${pos}`)
  if (pos !== "static" && typeof s.zIndex === "number") r.push(`position: ${pos}; z-index: ${s.zIndex}`)
  if (s.opacity !== undefined && s.opacity < 1) r.push(`opacity: ${s.opacity}`)
  if (s.transform !== undefined && s.transform !== "none") r.push(`transform: ${s.transform}`)
  if (s.willChange !== undefined && keywords("will-change", s.willChange).some((name) => stackingProperties.has(baseProperty(name)))) r.push(`will-change: ${s.willChange}`)
  if (s.filter !== undefined && s.filter !== "none") r.push(`filter: ${s.filter}`)
  if (s.isolation === "isolate") r.push("isolation: isolate")
  if (s.contain !== undefined && keywords("contain", s.contain).some((name) => containment.has(name))) r.push(`contain: ${s.contain}`)
  r.push(...effectReasons(s, () => true))
  return r
}

export const getFixedTrapReasons = (s: StyleProps): string[] => {
  const r: string[] = []
  if (s.transform !== undefined && s.transform !== "none") r.push(`transform: ${s.transform}`)
  if (s.willChange !== undefined && keywords("will-change", s.willChange).some((name) => containingProperties.has(baseProperty(name)))) r.push(`will-change: ${s.willChange}`)
  if (s.filter !== undefined && s.filter !== "none") r.push(`filter: ${s.filter}`)
  if (s.contain !== undefined && keywords("contain", s.contain).some((name) => containment.has(name))) r.push(`contain: ${s.contain}`)
  r.push(...effectReasons(s, (property) => trappingEffects.has(property)))
  return r
}

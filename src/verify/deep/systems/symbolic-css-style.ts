// Tailwind utility mapping, style properties, and stacking-context classification.
import { typedValue } from "../../../lang/css/declaration"
import { baseProperty, propertyKeywords } from "../../../lang/css/shorthand"
import { componentValues } from "../../../lang/css/tokens"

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
  paddingX?: string
}

export const TW_PROP_MAP: readonly (readonly [RegExp, (m: RegExpExecArray, o: StyleProps) => void])[] = [
  [
    /^(relative|absolute|fixed|sticky|static)$/,
    (m, o) => {
      o.position = m[1]
    },
  ],
  [
    /^(?:isolate|isolation-isolate)$/,
    (_, o) => {
      o.isolation = "isolate"
    },
  ],
  [
    /^overflow-(hidden|clip)$/,
    (m, o) => {
      o.overflow = m[1]
    },
  ],
  [
    /^overflow-(x|y)-(hidden|clip)$/,
    (m, o) => {
      if (m[1] === "x") o.overflowX = m[2]
      else o.overflowY = m[2]
    },
  ],
  [
    /^will-change-(?:(\[.+?\])|(transform|opacity|filter))$/,
    (m, o) => {
      o.willChange = (m[1] ?? m[2])?.replace(/^\[|\]$/g, "")
    },
  ],
  [
    /^(?:transform|(?:-)?(?:translate|scale|rotate)-.+)$/,
    (m, o) => {
      o.transform = m[0]
    },
  ],
  [
    /^(?:filter|(?:blur|brightness|contrast|drop-shadow|grayscale|invert|sepia)(?:-.*)?)$/,
    (m, o) => {
      o.filter = m[0]
    },
  ],
  [
    /^contain-(layout|paint|strict|content)$/,
    (m, o) => {
      o.contain = m[1]
    },
  ],
  [
    /^z-auto$/,
    (_, o) => {
      o.zIndex = "auto"
    },
  ],
  [
    /^(-)?z-(?:\[(-?\d+)\]|(\d+))$/,
    (m, o) => {
      const v = Number(m[2] ?? m[3])
      o.zIndex = m[1] === "-" ? -v : v
    },
  ],
  [
    /^opacity-(\d+)$/,
    (m, o) => {
      o.opacity = Number(m[1]) / 100
    },
  ],
  [
    /^opacity-\[([0-9.]+)\]$/,
    (m, o) => {
      o.opacity = Number(m[1])
    },
  ],
  [
    /^top-(?:\[(.+)\]|(\d+))$/,
    (m, o) => {
      o.top = m[1] ?? `${Number(m[2]) * 4}px`
    },
  ],
  [
    /^left-(?:\[(.+)\]|(\d+))$/,
    (m, o) => {
      o.left = m[1] ?? `${Number(m[2]) * 4}px`
    },
  ],
  [
    /^w-\[(.+)\]$/,
    (m, o) => {
      o.width = m[1]
    },
  ],
  [
    /^min-w-\[(.+)\]$/,
    (m, o) => {
      o.minWidth = m[1]
    },
  ],
  [
    /^max-w-\[(.+)\]$/,
    (m, o) => {
      o.maxWidth = m[1]
    },
  ],
  [
    /^h-\[(.+)\]$/,
    (m, o) => {
      o.height = m[1]
    },
  ],
  [
    /^max-h-\[(.+)\]$/,
    (m, o) => {
      o.maxHeight = m[1]
    },
  ],
  [
    /^w-full$/,
    (_, o) => {
      o.width = "100%"
    },
  ],
  [
    /^w-screen$/,
    (_, o) => {
      o.width = "100vw"
    },
  ],
  [
    /^px-(\d+)$/,
    (m, o) => {
      o.paddingX = `${Number(m[1]) * 4}px`
    },
  ],
]

export const applyCssProp = (prop: string, value: string, o: StyleProps): void => {
  const k = prop.toLowerCase().replaceAll("-", "")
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
  else if (k === "display") o.display = value
  else if (k === "visibility") o.visibility = value
  else if (k === "background" || k === "backgroundcolor") o.background = value
  else if (
    /^(?:padding|margin|border|inset|right|bottom|font|boxsizing|grid|flex|writingmode|perspective|scal|rotat|translat|clip|mask|contentvisibility|container|zoom|mixblendmode)/.test(
      k
    )
  )
    o.geometryUnknown = true
}

const keywords = (property: string, text: string): readonly string[] => [...(propertyKeywords(property, componentValues(text) ?? []) ?? [])]
/** A non-initial value of these properties makes the element a containing block for fixed descendants. */
const containingProperties = new Set(["transform", "translate", "rotate", "scale", "perspective", "filter", "backdrop-filter"])
const stackingProperties = new Set([...containingProperties, "opacity", "clip-path", "mask", "mask-image", "mix-blend-mode", "isolation"])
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
  return r
}

export const getFixedTrapReasons = (s: StyleProps): string[] => {
  const r: string[] = []
  if (s.transform !== undefined && s.transform !== "none") r.push(`transform: ${s.transform}`)
  if (s.willChange !== undefined && keywords("will-change", s.willChange).some((name) => containingProperties.has(baseProperty(name)))) r.push(`will-change: ${s.willChange}`)
  if (s.filter !== undefined && s.filter !== "none") r.push(`filter: ${s.filter}`)
  if (s.contain !== undefined && keywords("contain", s.contain).some((name) => containment.has(name))) r.push(`contain: ${s.contain}`)
  return r
}

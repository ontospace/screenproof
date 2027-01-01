// CSS rule cascade, Tailwind utility mapping, stacking-context classification, and calc()/clamp() SMT lowering helpers.
export interface ParsedCssRule {
  readonly selector: string
  readonly specificity: readonly [number, number, number]
  readonly order: number
  readonly conditions: readonly string[]
  readonly decls: ReadonlyMap<string, { readonly value: string; readonly important: boolean }>
}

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

export interface CssMatchNode {
  readonly tag: string
  readonly classes: readonly string[]
  readonly elemId?: string
}

export const computeSpecificity = (selector: string): readonly [number, number, number] => {
  const c = selector.replace(/:not\(([^)]*)\)/g, " $1 ")
  const ids = (c.match(/#[A-Za-z_-][A-Za-z0-9_-]*/g) ?? []).length
  const cls = (c.match(/\.[A-Za-z_-][A-Za-z0-9_-]*|\[[^\]]+\]|:(?!:)[A-Za-z_-]+/g) ?? []).length
  const tags = (c.replace(/#[A-Za-z0-9_-]+|\.[A-Za-z0-9_-]+|\[[^\]]+\]|::?[A-Za-z0-9_-]+/g, " ").match(/\b[a-z][a-z0-9-]*\b/gi) ?? []).length
  return [ids, cls, tags]
}

export const cmpSpecificity = (a: readonly [number, number, number], b: readonly [number, number, number]): number => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]

const SIMPLE_SELECTOR = /^(?:[A-Za-z][A-Za-z0-9-]*|\*)?(?:[.#][A-Za-z_-][A-Za-z0-9_-]*)*$/

export const selectorParts = (selector: string): string[] | undefined => {
  const parts = selector
    .trim()
    .replace(/\s*>\s*/g, ">")
    .split(/(>|\s+)/)
    .map((p) => p.trim() || " ")
  return parts.length % 2 === 1 && parts.every((p, i) => (i % 2 === 1 ? p === ">" || p === " " : p !== "" && SIMPLE_SELECTOR.test(p))) ? parts : undefined
}

const simpleMatches = (part: string, n: CssMatchNode): boolean => {
  const tag = /^[a-zA-Z][a-zA-Z0-9-]*/.exec(part)?.[0]
  if (tag !== undefined && tag.toLowerCase() !== n.tag.toLowerCase()) return false
  for (const match of part.matchAll(/([#.])([A-Za-z0-9_-]+)/g)) {
    if (match[1] === "#" ? match[2] !== n.elemId : !n.classes.includes(match[2]!)) return false
  }
  return true
}

export const selectorMatches = (sel: string, n: CssMatchNode, anc: readonly CssMatchNode[]): boolean => {
  const parts = selectorParts(sel)
  if (!parts) return false
  const match = (part: number, node: CssMatchNode, parent: number): boolean => {
    if (!simpleMatches(parts[part]!, node)) return false
    if (part === 0) return true
    if (parts[part - 1] === ">") return parent >= 0 && match(part - 2, anc[parent]!, parent - 1)
    for (let i = parent; i >= 0; i -= 1) if (match(part - 2, anc[i]!, i - 1)) return true
    return false
  }
  return match(parts.length - 1, n, anc.length - 1)
}

const mediaConditions = (header: string): string[] | undefined => {
  const terms = header
    .replace(/^@media\s+/i, "")
    .replace(/^(?:all|screen)\s+and\s+/i, "")
    .split(/\s+and\s+/i)
  if (terms.length === 1 && /^(?:all|screen)$/i.test(terms[0]!)) return []
  const conditions: string[] = []
  for (const term of terms) {
    const match = /^\(\s*(min|max)-(width|height)\s*:\s*(\d+(?:\.\d+)?px)\s*\)$/i.exec(term)
    if (!match) return undefined
    const bound = lowerCssExprToSmt(match[3])
    conditions.push(`(${match[1]!.toLowerCase() === "min" ? ">=" : "<="} ${match[2]!.toLowerCase() === "width" ? "vw" : "vh"} ${bound})`)
  }
  return conditions
}

export const parseCssRules = (css: string): { readonly rules: readonly ParsedCssRule[]; readonly unsupported: readonly string[] } => {
  const rules: ParsedCssRule[] = []
  const unsupported = new Set<string>()
  const read = (text: string, conditions: readonly string[]): void => {
    let pos = 0
    while (pos < text.length) {
      const open = text.indexOf("{", pos)
      const semicolon = text.indexOf(";", pos)
      if (semicolon >= 0 && (open < 0 || semicolon < open)) {
        unsupported.add(text.slice(pos, semicolon).trim())
        pos = semicolon + 1
        continue
      }
      if (open < 0) {
        if (text.slice(pos).trim()) unsupported.add(text.slice(pos).trim())
        break
      }
      const header = text.slice(pos, open).trim()
      let depth = 1
      let end = open + 1
      for (; end < text.length && depth !== 0; end += 1) {
        if (text[end] === "{") depth += 1
        if (text[end] === "}") depth -= 1
      }
      if (depth !== 0) {
        unsupported.add("unbalanced CSS block")
        break
      }
      const body = text.slice(open + 1, end - 1)
      pos = end
      if (header.startsWith("@")) {
        if (/^@(?:font-face|(?:-webkit-)?keyframes)\b/i.test(header)) continue
        const media = /^@media\s+/i.test(header) ? mediaConditions(header) : undefined
        if (!media) unsupported.add(header)
        else read(body, [...conditions, ...media])
        continue
      }
      const decls = new Map<string, { value: string; important: boolean }>()
      if (/[{}]/.test(body)) unsupported.add(`nested selector in ${header}`)
      for (const item of body.split(";")) {
        const idx = item.indexOf(":")
        if (idx < 0) continue
        const prop = item.slice(0, idx).trim().toLowerCase()
        const raw = item.slice(idx + 1).trim()
        const important = /!important$/i.test(raw)
        const value = important ? raw.replace(/!important$/i, "").trim() : raw
        if (value && (important || !decls.get(prop)?.important)) decls.set(prop, { value, important })
      }
      for (const part of header.split(",")) {
        const selector = part.trim()
        if (!selectorParts(selector) && selector !== ":root") unsupported.add(selector)
        else rules.push({ selector, specificity: computeSpecificity(selector), order: rules.length, decls, conditions })
      }
    }
  }
  read(css.replace(/\/\*[\s\S]*?\*\//g, " "), [])
  return { rules, unsupported: [...unsupported] }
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
  if (k === "zindex") o.zIndex = value === "auto" ? "auto" : Number(value)
  else if (k === "opacity") o.opacity = Number(value)
  else if (k === "position") o.position = value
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

export const getStackingReasons = (s: StyleProps): string[] => {
  const r: string[] = []
  const pos = s.position ?? "static"
  if (pos === "fixed" || pos === "sticky") r.push(`position: ${pos}`)
  if (pos !== "static" && typeof s.zIndex === "number") r.push(`position: ${pos}; z-index: ${s.zIndex}`)
  if (s.opacity !== undefined && s.opacity < 1) r.push(`opacity: ${s.opacity}`)
  if (s.transform !== undefined && s.transform !== "none") r.push(`transform: ${s.transform}`)
  if (s.willChange !== undefined && /\b(transform|opacity|filter)\b/.test(s.willChange)) r.push(`will-change: ${s.willChange}`)
  if (s.filter !== undefined && s.filter !== "none") r.push(`filter: ${s.filter}`)
  if (s.isolation === "isolate") r.push("isolation: isolate")
  if (s.contain !== undefined && /\b(layout|paint|strict|content)\b/.test(s.contain)) r.push(`contain: ${s.contain}`)
  return r
}

export const getFixedTrapReasons = (s: StyleProps): string[] => {
  const r: string[] = []
  if (s.transform !== undefined && s.transform !== "none") r.push(`transform: ${s.transform}`)
  if (s.willChange !== undefined && /\b(transform|filter|perspective)\b/.test(s.willChange)) r.push(`will-change: ${s.willChange}`)
  if (s.filter !== undefined && s.filter !== "none") r.push(`filter: ${s.filter}`)
  if (s.contain !== undefined && /\b(paint|layout|strict|content)\b/.test(s.contain)) r.push(`contain: ${s.contain}`)
  return r
}

export const lowerCssExprToSmt = (raw: string | undefined, parentWidth = "vw"): string | undefined => {
  if (raw === undefined) return undefined
  const s = raw.trim().replaceAll("_", " ")
  if (/^(auto|none|inherit|initial|unset|fit-content|max-content|min-content)$/i.test(s)) return undefined
  const fnM = /^(calc|min|max|clamp)\(([\s\S]+)\)$/i.exec(s)
  if (fnM && fnM[1] !== undefined && fnM[2] !== undefined) {
    const fn = fnM[1].toLowerCase()
    const body = fnM[2]
    const parts: string[] = []
    let depth = 0
    let start = 0
    for (let i = 0; i < body.length; i += 1) {
      if (body[i] === "(") depth += 1
      else if (body[i] === ")") depth -= 1
      else if (body[i] === "," && depth === 0) {
        parts.push(body.slice(start, i).trim())
        start = i + 1
      }
    }
    parts.push(body.slice(start).trim())
    const args = parts.map((a) => lowerCssExprToSmt(a, parentWidth))
    if (fn === "min" && args.length >= 2 && args.every(Boolean)) return args.reduce((a, b) => `(ite (<= ${a} ${b}) ${a} ${b})`)!
    if (fn === "max" && args.length >= 2 && args.every(Boolean)) return args.reduce((a, b) => `(ite (>= ${a} ${b}) ${a} ${b})`)!
    if (fn === "clamp" && args.length === 3 && args.every(Boolean))
      return `(ite (or (< ${args[1]} ${args[0]}) (< ${args[2]} ${args[0]})) ${args[0]} (ite (> ${args[1]} ${args[2]}) ${args[2]} ${args[1]}))`
    if (fn === "calc") {
      const addParts = body.split(/\s+([+-])\s+/)
      if (addParts.length >= 3) {
        let acc = lowerCssExprToSmt(addParts[0], parentWidth)
        for (let i = 1; i + 1 < addParts.length; i += 2) {
          const rhs = lowerCssExprToSmt(addParts[i + 1], parentWidth)
          if (!acc || !rhs) return undefined
          acc = `(${addParts[i]} ${acc} ${rhs})`
        }
        return acc
      }
      return lowerCssExprToSmt(body, parentWidth)
    }
  }
  const numM = /^(-?[0-9]*\.?[0-9]+)(px|rem|em|vw|vh|%)?$/i.exec(s)
  if (!numM) return undefined
  const value = numM[1]!
  const magnitude = value.replace(/^-/, "").replace(/^\./, "0.")
  const exact = value.startsWith("-") ? `(- ${magnitude})` : magnitude
  const unit = numM[2]?.toLowerCase()
  if (unit === undefined) return Number(value) === 0 ? "0.0" : undefined
  if (unit === "px") return exact
  if (unit === "rem") return `(* ${exact} 16 fontScale)`
  if (unit === "em") return undefined
  if (unit === "vw" || unit === "vh") return `(* (/ ${exact} 100) ${unit})`
  return `(* (/ ${exact} 100) ${parentWidth})`
}

export const parseSmtReal = (model: string | undefined, name: string): number | undefined => {
  const m = model ? new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+Real\\s+([^)]*(?:\\([^)]*\\)[^)]*)*)\\)`).exec(model) : null
  if (!m || m[1] === undefined) return undefined
  const e = m[1].trim()
  const divM = /^\(\/\s+(-?\d+(?:\.\d+)?|\(-\s+\d+(?:\.\d+)?\))\s+(\d+(?:\.\d+)?)\)$/.exec(e)
  if (divM && divM[1] !== undefined) {
    const rawNum = divM[1]
    const num = rawNum.startsWith("(-") ? -Number(rawNum.replace(/[^\d.]/g, "")) : Number(rawNum)
    return num / Number(divM[2])
  }
  const negM = /^\(-\s+(\d+(?:\.\d+)?)\)$/.exec(e)
  const val = negM ? -Number(negM[1]) : Number(e)
  return Number.isFinite(val) ? val : undefined
}

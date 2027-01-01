// CSS rule cascade, Tailwind utility mapping, stacking-context classification, and calc()/clamp() SMT lowering helpers.
export interface ParsedCssRule {
  readonly selector: string
  readonly specificity: readonly [number, number, number]
  readonly order: number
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
  maxHeight?: string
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

export const parseCssRules = (css: string, vars: Readonly<Record<string, string>> = {}): ParsedCssRule[] => {
  const resolveVar = (val: string): string => val.replace(/var\(\s*(--[A-Za-z0-9_-]+)(?:\s*,\s*([^)]+))?\s*\)/g, (m, name: string, fb?: string) => vars[name] ?? fb?.trim() ?? m)
  const stripped = css.replace(/\/\*[\s\S]*?\*\//g, " ")
  const rules: ParsedCssRule[] = []
  let pos = 0
  let order = 0
  while (pos < stripped.length) {
    const open = stripped.indexOf("{", pos)
    if (open < 0) break
    let depth = 0
    let close = stripped.length
    for (let i = open; i < stripped.length; i += 1) {
      if (stripped[i] === "{") depth += 1
      else if (stripped[i] === "}" && --depth === 0) {
        close = i
        break
      }
    }
    const header = stripped.slice(pos, open).trim()
    const body = stripped.slice(open + 1, close)
    pos = close + 1
    if (header.startsWith("@")) {
      if (/^@(?:media|supports|layer|container)\b/i.test(header)) rules.push(...parseCssRules(body, vars).map((r) => ({ ...r, order: order++ })))
      continue
    }
    const decls = new Map<string, { readonly value: string; readonly important: boolean }>()
    for (const part of body.split(";")) {
      const idx = part.indexOf(":")
      if (idx <= 0) continue
      const prop = part.slice(0, idx).trim().toLowerCase()
      const raw = part.slice(idx + 1).trim()
      const important = /!important$/i.test(raw)
      const value = resolveVar(important ? raw.replace(/!important$/i, "").trim() : raw)
      if (prop.length > 0 && value.length > 0) decls.set(prop, { value, important })
    }
    for (const sel of header.split(",")) {
      const s = sel.trim()
      if (s.length > 0) rules.push({ selector: s, specificity: computeSpecificity(s), order: order++, decls })
    }
  }
  return rules
}

const simpleMatches = (part: string, n: CssMatchNode): boolean => {
  if (part === "*") return true
  const tagM = /^[a-zA-Z][a-zA-Z0-9-]*/.exec(part)
  if (tagM && tagM[0].toLowerCase() !== n.tag.toLowerCase()) return false
  for (const idM of part.matchAll(/#([A-Za-z0-9_-]+)/g)) if (n.elemId !== idM[1]) return false
  for (const clsM of part.matchAll(/\.([A-Za-z0-9_-]+)/g)) {
    const cls = clsM[1]
    if (cls !== undefined && !n.classes.includes(cls)) return false
  }
  return true
}

export const selectorMatches = (sel: string, n: CssMatchNode, anc: readonly CssMatchNode[]): boolean => {
  const parts = sel.replace(/>/g, " ").trim().split(/\s+/).filter(Boolean)
  if (parts.length === 0 || !simpleMatches(parts[parts.length - 1]!, n)) return false
  let ancIdx = anc.length - 1
  for (let i = parts.length - 2; i >= 0; i -= 1) {
    let ok = false
    while (ancIdx >= 0) {
      if (simpleMatches(parts[i]!, anc[ancIdx--]!)) {
        ok = true
        break
      }
    }
    if (!ok) return false
  }
  return true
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
  else if (k === "maxheight") o.maxHeight = value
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
    if (fn === "clamp" && args.length === 3 && args.every(Boolean)) return `(ite (< ${args[1]} ${args[0]}) ${args[0]} (ite (> ${args[1]} ${args[2]}) ${args[2]} ${args[1]}))`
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
  const n = Number(numM[1])
  const fmt = (v: number): string => (v < 0 ? `(- ${Math.abs(v).toFixed(2)})` : v.toFixed(2))
  const unit = (numM[2] ?? "px").toLowerCase()
  if (unit === "px") return fmt(n)
  if (unit === "rem" || unit === "em") return `(* ${fmt(n * 16)} fontScale)`
  if (unit === "vw") return `(* ${fmt(n / 100)} vw)`
  if (unit === "vh") return `(* ${fmt(n / 100)} vh)`
  return `(* ${fmt(n / 100)} ${parentWidth})`
}

export const parseSmtReal = (model: string | undefined, name: string): number | undefined => {
  const m = model ? new RegExp(`\\(define-fun\\s+${name}\\s+\\(\\)\\s+Real\\s+([^)]*(?:\\([^)]*\\)[^)]*)*)\\)`).exec(model) : null
  if (!m || m[1] === undefined) return undefined
  const e = m[1].trim()
  const divM = /^\(\/\s+(-?\d+(?:\.\d+)?|\(-\s+\d+(?:\.\d+)?\))\s+(\d+(?:\.\d+)?)\)$/.exec(e)
  if (divM && divM[1] !== undefined) {
    const rawNum = divM[1]
    const num = rawNum.startsWith("(-") ? -Number(rawNum.replace(/[^\d.]/g, "")) : Number(rawNum)
    return Math.round((num / Number(divM[2])) * 100) / 100
  }
  const negM = /^\(-\s+(\d+(?:\.\d+)?)\)$/.exec(e)
  const val = negM ? -Number(negM[1]) : Number(e)
  return Number.isFinite(val) ? Math.round(val * 100) / 100 : undefined
}

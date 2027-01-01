import { classifyCompositorProperty } from "./compositor-animation-model"

export interface AnimationTarget {
  readonly property: string
  readonly line: number
  readonly origin: string
}
export interface LayerTarget {
  readonly property: string
  readonly line: number
  readonly origin: string
  readonly maxLayers: number
  readonly universal?: boolean
}
export interface CssModel {
  readonly animations: readonly AnimationTarget[]
  readonly layers: readonly LayerTarget[]
  readonly incomplete: readonly string[]
}
interface Block {
  readonly head: string
  readonly body: string
  readonly line: number
}
interface Declaration {
  readonly key: string
  readonly value: string
  readonly line: number
}
const lineAt = (text: string, index: number): number => 1 + (text.slice(0, index).match(/\n/g)?.length ?? 0)

// Token boundaries account for strings and function arguments in declaration values.
const split = (text: string, delimiter: string): { readonly text: string; readonly at: number }[] => {
  const fragments: { text: string; at: number }[] = []
  let at = 0
  let depth = 0
  let quote = ""
  for (let i = 0; i < text.length; i++) {
    const c = text[i]
    if (c === "\\") {
      i++
      continue
    }
    if (quote) {
      if (c === quote) quote = ""
      continue
    }
    if (c === "'" || c === '"') {
      quote = c
      continue
    }
    if (c === "(" || c === "[") depth++
    else if (c === ")" || c === "]") depth--
    else if (c === delimiter && depth === 0) {
      fragments.push({ text: text.slice(at, i), at })
      at = i + 1
    }
  }
  fragments.push({ text: text.slice(at), at })
  return fragments
}

const blocks = (css: string, baseLine = 1): Block[] => {
  const out: Block[] = []
  let after = 0
  let body = 0
  let start = 0
  let depth = 0
  let quote = ""
  let parens = 0
  for (let i = 0; i < css.length; i++) {
    const c = css[i]
    if (c === "\\") {
      i++
      continue
    }
    if (quote) {
      if (c === quote) quote = ""
      continue
    }
    if (c === "'" || c === '"') {
      quote = c
      continue
    }
    if (c === "(" || c === "[") parens++
    else if (c === ")" || c === "]") parens--
    if (parens !== 0) continue
    if (c === ";" && depth === 0) after = i + 1
    if (c === "{") {
      if (depth === 0) {
        const rawHead = css.slice(after, i)
        start = after + rawHead.length - rawHead.trimStart().length
        body = i + 1
      }
      depth++
    } else if (c === "}" && depth > 0) {
      depth--
      if (depth === 0) {
        out.push({ head: css.slice(start, body - 1).trim(), body: css.slice(body, i), line: baseLine + lineAt(css, start) - 1 })
        after = i + 1
      }
    }
  }
  return out
}

const declarations = (body: string, baseLine: number): Declaration[] => {
  return split(body, ";").flatMap((part) => {
    const colon = part.text.indexOf(":")
    if (colon < 1) return []
    const key = part.text.slice(0, colon).trim().toLowerCase()
    if (!/^[-a-z][\w-]*$/.test(key)) return []
    const start = part.at + part.text.length - part.text.trimStart().length
    return [{ key, value: part.text.slice(colon + 1).trim(), line: baseLine + lineAt(body, start) - 1 }]
  })
}

const TIME = /^[-+]?(?:\d+\.?\d*|\.\d+)(?:ms|s)$/i
const millis = (text: string): number | undefined => (TIME.test(text) ? Number.parseFloat(text) * (text.endsWith("ms") ? 1 : 1000) : undefined)
const cssItems = (text: string): string[] => split(text.replace(/\s*!important\s*$/i, ""), ",").map((item) => item.text.trim().toLowerCase())
const timingKeyword = /^(?:ease(?:-in|-out|-in-out)?|linear|step-start|step-end|normal|allow-discrete|(?:cubic-bezier|steps|linear)\()/i
const transitionParts = (text: string): readonly { property: string; ms: number }[] =>
  cssItems(text).map((entry) => {
    const parts = split(entry.replace(/\s+/g, " "), " ")
      .map((item) => item.text)
      .filter(Boolean)
    const property = parts.find((token) => !TIME.test(token) && !timingKeyword.test(token)) ?? "all"
    return { property, ms: parts.map(millis).find((time) => time !== undefined) ?? 0 }
  })

export const isLayerHint = (key: string, value: string): boolean => {
  if (key === "will-change" || key === "willChange") return cssItems(value).some((item) => item === "transform" || item === "opacity" || item === "filter")
  return key === "transform" && /\b(?:translateZ|translate3d|rotate3d|matrix3d)\(/i.test(value)
}

const chooseDeclaration = (previous: Declaration | undefined, next: Declaration): Declaration =>
  previous && /!important\s*$/i.test(previous.value) && !/!important\s*$/i.test(next.value) ? previous : next

const cssProperties = (declarations: readonly Declaration[], origin: string, animations: AnimationTarget[], layers: LayerTarget[], issues: string[], maxItems: number): void => {
  const values = new Map<string, Declaration>()
  for (const declaration of declarations) {
    values.set(declaration.key, chooseDeclaration(values.get(declaration.key), declaration))
    if (declaration.key === "transition" && values.get("transition") === declaration) {
      if (/\bvar\(/i.test(declaration.value)) issues.push(`Dynamic transition shorthand at line ${declaration.line}.`)
      const expanded = transitionParts(declaration.value)
      const important = /!important\s*$/i.test(declaration.value) ? " !important" : ""
      const prop = { ...declaration, value: expanded.map((part) => part.property).join(",") + important }
      const duration = { ...declaration, value: expanded.map((part) => `${part.ms}ms`).join(",") + important }
      values.set("transition-property", chooseDeclaration(values.get("transition-property"), prop))
      values.set("transition-duration", chooseDeclaration(values.get("transition-duration"), duration))
    }
  }
  const property = values.get("transition-property")
  const duration = values.get("transition-duration")
  if (duration && /\b(?:var|calc)\(/i.test(duration.value)) issues.push(`Dynamic transition duration at line ${duration.line}.`)
  const times = cssItems(duration?.value ?? "0s").map(millis)
  cssItems(property?.value ?? "all").forEach((name, i) => {
    if (name === "none" || (times[i % times.length] ?? 0) <= 0) return
    if (/\bvar\(/i.test(name)) issues.push(`Dynamic transition property at line ${property?.line ?? duration?.line ?? 1}.`)
    else animations.push({ property: name, origin: `CSS transition on ${origin}`, line: property?.line ?? duration?.line ?? 1 })
  })
  const promoted = ["will-change", "transform"].map((key) => values.get(key)).find((entry) => entry && isLayerHint(entry.key, entry.value))
  if (promoted) {
    const singleton = /^(?:html|:root|body)$/.test(origin.trim())
    const universal = origin.trim() === "*"
    layers.push({ line: promoted.line, property: promoted.key, origin, maxLayers: singleton ? 1 : maxItems, universal })
  }
}

export const lowerCss = (css: string, maxItems: number): CssModel => {
  const stripped = css.replace(/\/\*[\s\S]*?\*\//g, (comment) => comment.replace(/[^\n]/g, " "))
  const animations: AnimationTarget[] = []
  const layers: LayerTarget[] = []
  const incomplete: string[] = []
  const visit = (blocksInScope: readonly Block[]): void => {
    const style = new Map<string, Declaration[]>()
    const keyframes = new Map<string, Block>()
    for (const block of blocksInScope) {
      if (/^@(?:-webkit-)?keyframes\s+/i.test(block.head)) {
        keyframes.set(block.head.replace(/^@(?:-webkit-)?keyframes\s+/i, ""), block)
      } else if (block.head.startsWith("@")) {
        if (/^@(?:media|supports|layer|container|scope|starting-style)\b/i.test(block.head)) visit(blocks(block.body, block.line))
      } else {
        for (const selector of split(block.head, ",")) {
          const key = selector.text.trim()
          style.set(key, [...(style.get(key) ?? []), ...declarations(block.body, block.line)])
        }
      }
    }
    for (const [selector, rules] of style) cssProperties(rules, selector, animations, layers, incomplete, maxItems)
    for (const [name, block] of keyframes) {
      const byProperty = new Map<string, Declaration[]>()
      for (const frame of blocks(block.body, block.line)) {
        for (const declaration of declarations(frame.body, frame.line)) {
          if (classifyCompositorProperty(declaration.key) === "unknown" || /!important\s*$/i.test(declaration.value)) continue
          byProperty.set(declaration.key, [...(byProperty.get(declaration.key) ?? []), declaration])
        }
      }
      for (const [property, values] of byProperty) {
        const first = values[0]
        if (first && (values.length === 1 || new Set(values.map((d) => d.value)).size > 1)) animations.push({ property, line: first.line, origin: `@keyframes ${name}` })
      }
    }
  }
  visit(blocks(stripped))
  return { animations, layers, incomplete }
}

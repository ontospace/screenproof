// lemmascript-exempt(io-adapter): Dependency-free CSS scanner extracting contrast pairs, motion flash specs, fixed-header scroll-padding, and min-width hints.
import { parseColor } from "../check/color/contrast"
import type { checkContrast } from "../check/color/contrast"
import type { FocusNotObscuredSpec, TroikaComponentContract } from "../check/layout/index"
import type { KeyframeStop, MotionAnimationSpec, MotionStyleRule } from "../check/motion/flash"

/** Exact input type expected by `checkContrast`. */
export type ContrastCheckInput = Parameters<typeof checkContrast>[0]

/** Exact input type expected by `analyzeMotionFlash`. */
export type MotionFlashInput = MotionAnimationSpec

/** Detected fixed or sticky top header hint for scroll-padding checks. */
export interface FixedHeaderHint {
  readonly selector: string
  readonly file: string
  readonly line: number
  readonly position: "fixed" | "sticky"
  readonly top: string
  readonly heightPx?: number
  readonly hasScrollPaddingTop: boolean
  readonly scrollPaddingTopPx?: number
}

/** Detected explicit `min-width` layout constraint hint. */
export interface MinWidthHint {
  readonly selector: string
  readonly file: string
  readonly line: number
  readonly minWidthPx: number
}

/** Combined CSS extraction output ready for Screenproof's color, motion, and layout verifiers. */
export interface CssExtractionResult {
  readonly file: string
  readonly customProperties: Readonly<Record<string, string>>
  readonly contrastChecks: readonly ContrastCheckInput[]
  readonly motionChecks: readonly MotionFlashInput[]
  readonly fixedHeaders: readonly FixedHeaderHint[]
  readonly minWidthHints: readonly MinWidthHint[]
  readonly focusObscuredSpecs: readonly FocusNotObscuredSpec[]
  readonly troikaContracts: readonly TroikaComponentContract[]
}

interface CssDecl {
  readonly prop: string
  readonly value: string
  readonly important: boolean
  readonly line: number
}
interface CssRuleBlock {
  readonly selector: string
  readonly decls: readonly CssDecl[]
  readonly line: number
  readonly inReducedMotion: boolean
}
interface RawKeyframes {
  readonly name: string
  readonly line: number
  readonly stops: readonly { readonly offsets: readonly number[]; readonly decls: readonly CssDecl[] }[]
}
interface AnimBinding {
  readonly name: string
  readonly selector: string
  readonly inReducedMotion: boolean
  readonly important: boolean
  readonly animation?: string
  readonly durationMs?: number
  readonly iterationCount?: number | "infinite"
}

const ANIM_KEYWORDS = new Set([
  "ease",
  "ease-in",
  "ease-out",
  "ease-in-out",
  "linear",
  "step-start",
  "step-end",
  "normal",
  "reverse",
  "alternate",
  "alternate-reverse",
  "forwards",
  "backwards",
  "both",
  "running",
  "paused",
])

const stripComments = (css: string): string => css.replace(/\/\*[\s\S]*?\*\//g, (m) => m.replace(/[^\n]/g, " "))
const lineAt = (text: string, idx: number): number => {
  let line = 1
  for (let i = 0; i < idx && i < text.length; i += 1) if (text[i] === "\n") line += 1
  return line
}

const parseDecls = (body: string, baseLine: number): CssDecl[] => {
  const decls: CssDecl[] = []
  let line = baseLine
  for (const part of body.split(";")) {
    const start = line
    for (let i = 0; i < part.length; i += 1) if (part[i] === "\n") line += 1
    const trimmed = part.trim()
    const colon = trimmed.indexOf(":")
    if (colon <= 0) continue
    const prop = trimmed.slice(0, colon).trim().toLowerCase()
    const raw = trimmed.slice(colon + 1).trim()
    const important = /!important$/i.test(raw)
    const value = important ? raw.replace(/!important$/i, "").trim() : raw
    if (prop.length > 0 && value.length > 0) decls.push({ prop, value, important, line: start })
  }
  return decls
}

const parseOffsets = (raw: string): number[] => {
  const out: number[] = []
  for (const part of raw.split(",")) {
    const t = part.trim().toLowerCase()
    if (t === "from") out.push(0)
    else if (t === "to") out.push(100)
    else if (t.endsWith("%")) {
      const n = Number.parseFloat(t.slice(0, -1))
      if (Number.isFinite(n)) out.push(n)
    }
  }
  return out
}

const parseDurationMs = (raw: string): number | undefined => {
  const m = /^([0-9]*\.?[0-9]+)(ms|s)$/i.exec(raw.trim())
  if (m === null || m[1] === undefined || m[2] === undefined) return undefined
  const num = Number.parseFloat(m[1])
  return Number.isFinite(num) ? (m[2].toLowerCase() === "s" ? num * 1000 : num) : undefined
}

const parsePx = (raw: string): number | undefined => {
  const m = /^([0-9]*\.?[0-9]+)px$/i.exec(raw.trim())
  const n = m !== null && m[1] !== undefined ? Number.parseFloat(m[1]) : Number.NaN
  return Number.isFinite(n) ? n : undefined
}

const findBrace = (text: string, openIdx: number): number => {
  let depth = 0
  for (let i = openIdx; i < text.length; i += 1) {
    if (text[i] === "{") depth += 1
    else if (text[i] === "}") {
      depth -= 1
      if (depth === 0) return i
    }
  }
  return text.length
}

const parseBlocks = (text: string, baseLine: number, inReduced: boolean, rules: CssRuleBlock[], keyframes: RawKeyframes[]): void => {
  let pos = 0
  while (pos < text.length) {
    const open = text.indexOf("{", pos)
    if (open < 0) break
    const header = text.slice(pos, open).trim()
    const close = findBrace(text, open)
    const body = text.slice(open + 1, close)
    const line = baseLine + lineAt(text, open) - 1
    pos = close + 1
    if (header.length === 0) continue
    if (/^@media\b/i.test(header)) {
      parseBlocks(body, line, inReduced || /prefers-reduced-motion\s*:\s*reduce/i.test(header), rules, keyframes)
    } else if (/^@(?:-[a-z]+-)?keyframes\b/i.test(header)) {
      const name = /^@(?:-[a-z]+-)?keyframes\s+([A-Za-z0-9_-]+)/i.exec(header)?.[1]
      if (name === undefined) continue
      const stops: { offsets: number[]; decls: CssDecl[] }[] = []
      let kp = 0
      while (kp < body.length) {
        const ko = body.indexOf("{", kp)
        if (ko < 0) break
        const kc = findBrace(body, ko)
        const offsets = parseOffsets(body.slice(ko === 0 ? 0 : kp, ko).trim())
        if (offsets.length > 0) stops.push({ offsets, decls: parseDecls(body.slice(ko + 1, kc), line + lineAt(body, ko) - 1) })
        kp = kc + 1
      }
      keyframes.push({ name, line, stops })
    } else if (header.startsWith("@")) {
      if (/^@(?:supports|layer|container|scope)\b/i.test(header)) parseBlocks(body, line, inReduced, rules, keyframes)
    } else {
      rules.push({ selector: header, decls: parseDecls(body, line), line, inReducedMotion: inReduced })
    }
  }
}

const resolveVars = (raw: string, vars: Readonly<Record<string, string>>, seen = new Set<string>()): string => {
  const m = /^var\(\s*(--[A-Za-z0-9_-]+)(?:\s*,\s*([\s\S]+))?\s*\)$/.exec(raw.trim())
  if (m === null || m[1] === undefined || seen.has(m[1])) return raw.trim()
  const resolved = vars[m[1]]
  if (resolved !== undefined) {
    const next = new Set(seen)
    next.add(m[1])
    return resolveVars(resolved, vars, next)
  }
  return m[2] !== undefined ? resolveVars(m[2], vars, seen) : raw.trim()
}

const resolveColor = (raw: string, vars: Readonly<Record<string, string>>): string | undefined => {
  const v = resolveVars(raw, vars)
  if (/^(transparent|inherit|initial|unset|currentcolor)$/i.test(v) || /(?:gradient|url)\(/i.test(v)) return undefined
  return parseColor(v).ok ? v : undefined
}

const extractBg = (decls: readonly CssDecl[], vars: Readonly<Record<string, string>>): string | undefined => {
  let out: string | undefined
  for (const d of decls) {
    if (d.prop === "background-color" || d.prop === "background") {
      const c = resolveColor(d.value, vars)
      if (c !== undefined) out = c
    }
  }
  return out
}

const extractCustomProps = (rules: readonly CssRuleBlock[]): Record<string, string> => {
  const props: Record<string, string> = {}
  for (const r of rules) {
    if (!/(^|,|\s)(:root|html|\[data-theme[^\]]*\])(\s|,|$)/i.test(r.selector)) continue
    for (const d of r.decls) if (d.prop.startsWith("--")) props[d.prop] = d.value
  }
  return props
}

const parseAnimShorthand = (value: string): { name?: string; durationMs?: number; iterationCount?: number | "infinite" } => {
  const trimmed = value.trim()
  if (trimmed.toLowerCase() === "none") return { name: "none", durationMs: 0 }
  let durationMs: number | undefined
  let iterationCount: number | "infinite" | undefined
  let name: string | undefined
  for (const tok of trimmed.split(/\s+/)) {
    const lower = tok.toLowerCase()
    const d = parseDurationMs(tok)
    if (d !== undefined) {
      if (durationMs === undefined) durationMs = d
      continue
    }
    if (lower === "infinite") iterationCount = "infinite"
    else if (/^\d+(?:\.\d+)?$/.test(tok)) iterationCount = Number.parseFloat(tok)
    else if (!ANIM_KEYWORDS.has(lower) && !lower.startsWith("cubic-bezier(") && !lower.startsWith("steps(")) name = tok
  }
  return { ...(name !== undefined ? { name } : {}), ...(durationMs !== undefined ? { durationMs } : {}), ...(iterationCount !== undefined ? { iterationCount } : {}) }
}

const extractAnimBindings = (rules: readonly CssRuleBlock[]): readonly AnimBinding[] => {
  const out: AnimBinding[] = []
  for (const r of rules) {
    const animDecl = r.decls.find((d) => d.prop === "animation")
    const nameDecl = r.decls.find((d) => d.prop === "animation-name")
    const durDecl = r.decls.find((d) => d.prop === "animation-duration")
    const iterDecl = r.decls.find((d) => d.prop === "animation-iteration-count")
    if (animDecl === undefined && nameDecl === undefined && !(r.inReducedMotion && (durDecl !== undefined || iterDecl !== undefined))) continue
    if (animDecl !== undefined) {
      const p = parseAnimShorthand(animDecl.value)
      if (p.name === "none") {
        out.push({ name: "*", selector: r.selector, inReducedMotion: r.inReducedMotion, important: animDecl.important, animation: "none", durationMs: 0 })
      } else if (p.name !== undefined) {
        out.push({
          name: p.name,
          selector: r.selector,
          inReducedMotion: r.inReducedMotion,
          important: animDecl.important,
          animation: animDecl.value,
          ...(p.durationMs !== undefined ? { durationMs: p.durationMs } : {}),
          ...(p.iterationCount !== undefined ? { iterationCount: p.iterationCount } : {}),
        })
      }
      continue
    }
    const name = nameDecl?.value.trim() ?? "*"
    const durationMs = durDecl !== undefined ? parseDurationMs(durDecl.value) : undefined
    const iterRaw = iterDecl?.value.trim().toLowerCase()
    const iterationCount: number | "infinite" | undefined =
      iterRaw === "infinite" ? "infinite" : iterRaw !== undefined && Number.isFinite(Number.parseFloat(iterRaw)) ? Number.parseFloat(iterRaw) : undefined
    out.push({
      name,
      selector: r.selector,
      inReducedMotion: r.inReducedMotion,
      important: Boolean(nameDecl?.important || durDecl?.important || iterDecl?.important),
      ...(name === "none" ? { animation: "none" } : {}),
      ...(durationMs !== undefined ? { durationMs } : {}),
      ...(iterationCount !== undefined ? { iterationCount } : {}),
    })
  }
  return out
}

const buildStops = (kf: RawKeyframes, vars: Readonly<Record<string, string>>): readonly KeyframeStop[] => {
  const stops: KeyframeStop[] = []
  for (const s of kf.stops) {
    const backgroundColor = extractBg(s.decls, vars)
    const colorDecl = s.decls.find((d) => d.prop === "color")
    const color = colorDecl !== undefined ? resolveColor(colorDecl.value, vars) : undefined
    const opDecl = s.decls.find((d) => d.prop === "opacity")
    const opVal = opDecl !== undefined ? Number.parseFloat(opDecl.value) : undefined
    const luminance = backgroundColor === undefined && color === undefined && opVal !== undefined && Number.isFinite(opVal) ? Math.max(0, Math.min(1, opVal)) : undefined
    if (backgroundColor === undefined && color === undefined && luminance === undefined) continue
    for (const offset of s.offsets) {
      stops.push({
        offset,
        ...(backgroundColor !== undefined ? { backgroundColor } : {}),
        ...(color !== undefined ? { color } : {}),
        ...(luminance !== undefined ? { luminance } : {}),
      })
    }
  }
  return stops
}

const toMotionStyleRule = (b: AnimBinding): MotionStyleRule => ({
  selector: b.selector,
  inReducedMotionMedia: b.inReducedMotion,
  important: b.important,
  ...(b.animation !== undefined ? { animation: b.animation } : {}),
  ...(b.durationMs !== undefined ? { animationDurationMs: b.durationMs } : {}),
  ...(b.iterationCount !== undefined ? { animationIterationCount: b.iterationCount } : {}),
})

/** Parse one CSS file into contrast, motion, fixed-header, and min-width verifier inputs. */
export const extractCss = (cssSource: string, filePath: string, sharedCustomProps?: Readonly<Record<string, string>>): CssExtractionResult => {
  const rules: CssRuleBlock[] = []
  const keyframes: RawKeyframes[] = []
  parseBlocks(stripComments(cssSource), 1, false, rules, keyframes)

  const localProps = extractCustomProps(rules)
  const vars: Record<string, string> = { ...sharedCustomProps, ...localProps }
  const contrastChecks: ContrastCheckInput[] = []
  const fixedHeaders: FixedHeaderHint[] = []
  const minWidthHints: MinWidthHint[] = []
  const troikaContracts: TroikaComponentContract[] = []

  let scrollPaddingTopPx: number | undefined
  for (const r of rules) {
    if (r.inReducedMotion) continue
    for (const d of r.decls) {
      if (d.prop === "scroll-padding-top") {
        const px = parsePx(d.value)
        if (px !== undefined) scrollPaddingTopPx = px
      }
    }
    const colorDecl = r.decls.find((d) => d.prop === "color")
    const fg = colorDecl !== undefined ? resolveColor(colorDecl.value, vars) : undefined
    const bg = extractBg(r.decls, vars)
    if (fg !== undefined && bg !== undefined) contrastChecks.push({ id: `${filePath}:${r.line} (${r.selector})`, foreground: fg, background: bg })

    const pos = r.decls.find((d) => d.prop === "position")?.value
    const top = r.decls.find((d) => d.prop === "top")?.value
    if ((pos === "fixed" || pos === "sticky") && top !== undefined && /^0(?:px|rem|em|%)?$/.test(top.trim())) {
      const hVal = r.decls.find((d) => d.prop === "height" || d.prop === "min-height")?.value
      const heightPx = hVal !== undefined ? parsePx(hVal) : undefined
      fixedHeaders.push({ selector: r.selector, file: filePath, line: r.line, position: pos, top, ...(heightPx !== undefined ? { heightPx } : {}), hasScrollPaddingTop: false })
    }
    const minWDecl = r.decls.find((d) => d.prop === "min-width")
    const minWidthPx = minWDecl !== undefined ? parsePx(minWDecl.value) : undefined
    if (minWDecl !== undefined && minWidthPx !== undefined && minWidthPx > 0) {
      minWidthHints.push({ selector: r.selector, file: filePath, line: minWDecl.line, minWidthPx })
      troikaContracts.push({ id: `${filePath}:${r.line} (${r.selector})`, relyMinWidth: minWidthPx, guaranteeMaxWidth: minWidthPx })
    }
  }

  const resolvedHeaders: FixedHeaderHint[] = fixedHeaders.map((h) => ({
    ...h,
    hasScrollPaddingTop: scrollPaddingTopPx !== undefined,
    ...(scrollPaddingTopPx !== undefined ? { scrollPaddingTopPx } : {}),
  }))
  const focusObscuredSpecs: FocusNotObscuredSpec[] = resolvedHeaders
    .filter((h) => h.heightPx !== undefined)
    .map((h) => ({ viewportHeight: 720, scrollPaddingTop: h.scrollPaddingTopPx ?? 0, scrollPaddingBottom: 0, fixedTopHeight: h.heightPx!, fixedBottomHeight: 0, targets: [] }))

  const bindings = extractAnimBindings(rules)
  const motionChecks: MotionFlashInput[] = []
  for (const kf of keyframes) {
    const stops = buildStops(kf, vars)
    const matching = bindings.filter((b) => !b.inReducedMotion && b.name === kf.name)
    const primary = matching[0]
    if (stops.length < 2 || primary === undefined || (primary.durationMs ?? 0) <= 0) continue
    const selectors = new Set(matching.map((m) => m.selector))
    const reduced = bindings.filter((b) => b.inReducedMotion && (b.name === "*" || b.name === "none" || selectors.has(b.selector) || b.selector === "*"))
    const styleRules = [...matching.map(toMotionStyleRule), ...reduced.map(toMotionStyleRule)]
    motionChecks.push({
      name: `${filePath}:${kf.line} (@keyframes ${kf.name})`,
      durationMs: primary.durationMs!,
      iterationCount: primary.iterationCount ?? 1,
      keyframes: stops,
      ...(styleRules.length > 0 ? { styleRules } : {}),
    })
  }

  return { file: filePath, customProperties: localProps, contrastChecks, motionChecks, fixedHeaders: resolvedHeaders, minWidthHints, focusObscuredSpecs, troikaContracts }
}

/** Parse a bundle of CSS files, sharing `:root`/theme custom properties across files before resolving `var(--name)`. */
export const extractCssBundle = (files: readonly { readonly filePath: string; readonly source: string }[]): readonly CssExtractionResult[] => {
  const shared: Record<string, string> = {}
  for (const f of files) {
    const rules: CssRuleBlock[] = []
    parseBlocks(stripComments(f.source), 1, false, rules, [])
    Object.assign(shared, extractCustomProps(rules))
  }
  return files.map((f) => extractCss(f.source, f.filePath, shared))
}

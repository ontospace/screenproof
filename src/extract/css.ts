import { readCssDocument } from "./css/document"
import { lowerDocumentFocus, type DocumentFocusReport } from "./css/focus-document"
import type { FocusNotObscuredSpec, TroikaComponentContract } from "../check/layout/index"
import { cssWide, indexStyleRules, styleAnchors, valueOf, type Reading } from "./css/cascade"
import { lowerContrast, type ContrastCheckInput, type CssContrastCase } from "./css/contrast"
import { lowerFocus, toFocusHints, type CssFocusCase, type FixedHeaderHint } from "./css/focus"
import { buildMediaModel } from "./css/media"
import { lowerCases, type CssIncomplete, type CssRuleKind, type Modeled, type ModelInput } from "./css/model"
import { lowerMotion, type CssMotionCase, type MotionFlashInput } from "./css/motion"
import { parseStylesheets, type CssSource, type CssToken } from "./css/syntax"
import { cssValueText, nonnegativePx } from "./css/values"

export type { ContrastCheckInput, FixedHeaderHint, MotionFlashInput }

export interface MinWidthHint {
  readonly selector: string
  readonly file: string
  readonly line: number
  readonly minWidthPx: number
}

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

export interface CssBundleOptions {
  readonly rules?: ReadonlySet<CssRuleKind>
  /** Treat the supplied list as an explicit cascade order. */
  readonly knownFileOrder?: boolean
  readonly maxStates?: number
  readonly sharedCustomProperties?: Readonly<Record<string, string>>
  readonly signal?: AbortSignal
}

export interface LoweredCssBundle {
  readonly contrast: readonly CssContrastCase[]
  readonly motion: readonly CssMotionCase[]
  readonly focus: readonly CssFocusCase[]
  readonly incomplete: readonly CssIncomplete[]
}

const model = (files: readonly CssSource[], options: CssBundleOptions, available: readonly CssSource[] = files): ModelInput => {
  const sheet = parseStylesheets(files, available)
  const bound = options.maxStates ?? 2048
  const maxStates = Number.isFinite(bound) ? Math.min(16_384, Math.max(1, Math.floor(bound))) : 2048
  return {
    sheet,
    rules: indexStyleRules(sheet),
    media: buildMediaModel([...sheet.rules, ...sheet.keyframes], maxStates, options.rules?.has("motion") !== false),
    options: {
      knownFileOrder: options.knownFileOrder !== false,
      maxStates,
      sharedCustomProperties: options.sharedCustomProperties ?? {},
      ...(options.signal === undefined ? {} : { signal: options.signal }),
    },
  }
}

const results = (input: ModelInput, kinds?: ReadonlySet<CssRuleKind>): LoweredCssBundle => {
  const contrast: CssContrastCase[] = []
  const motion: CssMotionCase[] = []
  const focus: CssFocusCase[] = []
  const incomplete: CssIncomplete[] = []
  const fill = <T>(records: readonly Modeled<T>[], cases: T[]): void => {
    for (const record of records) {
      if (record.kind === "case") cases.push(record.case)
      else incomplete.push(record.issue)
    }
  }
  if (kinds?.has("contrast") !== false) fill(lowerContrast(input), contrast)
  if (kinds?.has("motion") !== false) fill(lowerMotion(input), motion)
  if (kinds?.has("focus") !== false) fill(lowerFocus(input), focus)
  return { contrast, motion, focus, incomplete }
}

export const lowerCssBundle = (files: readonly CssSource[], options: CssBundleOptions = {}): LoweredCssBundle => results(model(files, options), options.rules)

const distinct = <T>(items: readonly T[]): T[] => [...new Map(items.map((item) => [JSON.stringify(item), item])).values()]

const minWidthHints = (input: ModelInput): readonly MinWidthHint[] =>
  lowerCases<MinWidthHint>(
    "focus",
    input,
    styleAnchors(input.rules, (property) => property === "min-width"),
    (styles, _cascade, site) => {
      const read = styles.read("min-width", [], nonnegativePx)
      if (read.kind !== "value" || read.value <= 0) return undefined
      return { selector: site.selector, file: site.file, line: read.declaration?.line ?? site.line, minWidthPx: read.value }
    }
  ).flatMap((entry) => (entry.kind === "case" ? [entry.case] : []))

const rootVariables = (input: ModelInput, file: string): Readonly<Record<string, string>> => {
  const properties = new Set(
    input.rules.flatMap((rule) => rule.declarations.filter((declaration) => declaration.file === file && declaration.property.startsWith("--")).map(({ property }) => property))
  )
  const out: Record<string, string> = {}
  // The compatibility map only records unconditional, unambiguous source values.
  const lower = (tokens: readonly CssToken[]): Reading<string> => valueOf(cssValueText(tokens))
  const anchors = styleAnchors(input.rules, (property) => properties.has(property)).filter(({ rule }) => rule.file === file)
  if (anchors.length === 0) return out
  for (const property of properties) {
    const cases = lowerCases<string[]>("contrast", input, anchors.slice(0, 1), (_styles, cascade) => {
      const value = cascade.rootValue(property, [], (declaration) => (cssWide(declaration.value) === undefined ? lower(declaration.value) : { kind: "missing" }))
      return value.kind === "unknown" ? value.reason : value.kind === "value" ? [value.value] : []
    })
    const resolved = cases.flatMap((entry) => (entry.kind === "case" ? [entry.case] : []))
    const value = resolved[0]?.[0]
    if (value !== undefined && resolved.length === cases.length && resolved.every((list) => list[0] === value)) out[property] = value
  }
  return out
}

const extract = (files: readonly CssSource[], options: CssBundleOptions): readonly CssExtractionResult[] => {
  const input = model(files, options)
  const lowered = results(input, options.rules)
  const widths = minWidthHints(input)
  return files.map(({ filePath: file }) => {
    const focus = lowered.focus.filter((entry) => entry.site.file === file).map(toFocusHints)
    const minWidth = distinct(widths.filter((entry) => entry.file === file))
    return {
      file,
      customProperties: rootVariables(input, file),
      contrastChecks: distinct(lowered.contrast.filter((entry) => entry.site.file === file).map((entry) => entry.input)),
      motionChecks: distinct(lowered.motion.filter((entry) => entry.site.file === file && !entry.reducedMotion).flatMap((entry) => entry.tracks.map((track) => track.spec))),
      fixedHeaders: distinct(focus.flatMap(({ header }) => (header === undefined ? [] : [header]))),
      minWidthHints: minWidth,
      focusObscuredSpecs: distinct(focus.flatMap(({ spec }) => (spec === undefined ? [] : [spec]))),
      troikaContracts: minWidth.map(({ line, selector, minWidthPx }) => ({ id: `${file}:${line} (${selector})`, relyMinWidth: minWidthPx, guaranteeMaxWidth: minWidthPx })),
    }
  })
}

/** Lower one CSS file, optionally with initial custom properties supplied by a caller. */
export const extractCss = (source: string, filePath: string, sharedCustomProps?: Readonly<Record<string, string>>): CssExtractionResult =>
  extract([{ filePath, source }], sharedCustomProps === undefined ? {} : { sharedCustomProperties: sharedCustomProps })[0]!

/** Lower the supplied stylesheets as one author cascade, in the given order. */
export const extractCssBundle = (files: readonly CssSource[]): readonly CssExtractionResult[] => extract(files, {})

export const lowerCssDocumentFocus = (html: readonly CssSource[], files: readonly CssSource[], options: CssBundleOptions): DocumentFocusReport => {
  const available = new Map(files.map((file) => [file.filePath.replace(/^\.\//, ""), file]))
  const all: DocumentFocusReport[] = []
  for (const entry of html) {
    const document = readCssDocument(entry, available)
    if (document === undefined || document.sheets.length === 0) continue
    const input = model(document.sheets, { ...options, rules: new Set(["focus"]), knownFileOrder: true }, files)
    all.push(lowerDocumentFocus(input, document))
  }
  return { decisions: all.flatMap((item) => item.decisions), incomplete: all.flatMap((item) => item.incomplete) }
}

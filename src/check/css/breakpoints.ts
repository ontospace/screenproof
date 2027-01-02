// css/breakpoint-gap: exact interval sets of the widths where rules with one selector set one property.
import type { MediaCondition, MediaFeatureComparison, MediaFeatureValue, MediaQuery } from "lightningcss"
import type { CssCondition, CssProject, StyleEntry } from "../../extract/css-rules/model"
import { shortestSingle } from "../../lang/css/exact"
import { cssText } from "../../lang/css/tokens"
import { isOrdinary, isValidDeclaration, settersOf } from "./cascade"
import { Verdicts, type CssVerdicts } from "./solver"

/** An interval of widths. `low` and `high` are closed when the matching flag is true. */
interface Span {
  readonly low: number
  readonly high: number
  readonly closedLow: boolean
  readonly closedHigh: boolean
}
const line: Span = { low: 0, high: Infinity, closedLow: true, closedHigh: false }

const isEmpty = ({ low, high, closedLow, closedHigh }: Span): boolean => low > high || (low === high && !(closedLow && closedHigh))

const meet = (a: Span, b: Span): Span => ({
  low: Math.max(a.low, b.low),
  high: Math.min(a.high, b.high),
  closedLow: a.low === b.low ? a.closedLow && b.closedLow : a.low > b.low ? a.closedLow : b.closedLow,
  closedHigh: a.high === b.high ? a.closedHigh && b.closedHigh : a.high < b.high ? a.closedHigh : b.closedHigh,
})

const meetAll = (a: readonly Span[], b: readonly Span[]): readonly Span[] => a.flatMap((x) => b.map((y) => meet(x, y))).filter((span) => !isEmpty(span))

const compared = (operator: MediaFeatureComparison, value: number): Span => {
  if (operator === "equal") return { low: value, high: value, closedLow: true, closedHigh: true }
  if (operator === "less-than" || operator === "less-than-equal") return { ...line, high: value, closedHigh: operator === "less-than-equal" }
  return { ...line, low: value, closedLow: operator === "greater-than-equal" }
}

const mirrored: Readonly<Record<MediaFeatureComparison, MediaFeatureComparison>> = {
  equal: "equal",
  "greater-than": "less-than",
  "greater-than-equal": "less-than-equal",
  "less-than": "greater-than",
  "less-than-equal": "greater-than-equal",
}

type Unit = "px" | "em"
/** The widths of one query, in its own unit, and a key for the remaining parts. */
interface Region {
  readonly spans: readonly Span[]
  readonly units: ReadonlySet<Unit>
  readonly rest: readonly string[]
}

const length = (value: MediaFeatureValue): { readonly amount: number; readonly unit?: Unit } | undefined => {
  if ((value.type === "number" || value.type === "integer") && value.value === 0) return { amount: 0 }
  if (value.type !== "length" || value.value.type !== "value") return undefined
  const { unit, value: amount } = value.value.value
  // Both font units use the initial font size in a media query.
  return unit === "px" ? { amount: shortestSingle(amount), unit } : unit === "em" || unit === "rem" ? { amount: shortestSingle(amount), unit: "em" } : undefined
}

const other = (rest: string): Region => ({ spans: [line], units: new Set(), rest: [rest] })

const region = (condition: MediaCondition): Region => {
  if (condition.type === "operation" && condition.operator === "and") return join(condition.conditions.map(region))
  if (condition.type !== "feature" || condition.value.name.toLowerCase() !== "width" || condition.value.type === "boolean") return other(JSON.stringify(condition))
  const query = condition.value
  const limits =
    query.type === "interval"
      ? [
          { operator: mirrored[query.startOperator], value: length(query.start) },
          { operator: query.endOperator, value: length(query.end) },
        ]
      : [{ operator: query.type === "range" ? query.operator : ("equal" as const), value: length(query.value) }]
  return join(
    limits.map(({ operator, value }) =>
      value === undefined ? other(JSON.stringify(condition)) : { spans: [compared(operator, value.amount)], units: new Set(value.unit === undefined ? [] : [value.unit]), rest: [] }
    )
  )
}

const join = (regions: readonly Region[]): Region => ({
  spans: regions.reduce<readonly Span[]>((spans, item) => meetAll(spans, item.spans), [line]),
  units: new Set(regions.flatMap((item) => [...item.units])),
  rest: regions.flatMap((item) => item.rest),
})

const queryRegion = ({ mediaType, qualifier, condition }: MediaQuery): Region => {
  if (qualifier === "not") return other(JSON.stringify({ mediaType, qualifier, condition }))
  const type = mediaType.toLowerCase()
  return join([...(type === "all" ? [] : [other(type)]), ...(condition === undefined || condition === null ? [] : [region(condition)])])
}

const conditionRegion = (condition: CssCondition): Region => {
  if (condition.kind !== "media" || !condition.precise || condition.queries.length !== 1) return other(condition.text)
  return queryRegion(condition.queries[0]!)
}

/** One text for the width range, in the unit of the author. */
const at = (value: number, unit: Unit): string => `${Number(value.toFixed(6))}${unit}`

/** One pixel at the default font size of 16px. Each wider distance is a deliberate range. */
const widest: Readonly<Record<Unit, number>> = { px: 1, em: 1 / 16 }
/** Distances up to 0.02px are the usual spacing for browsers that round the width. */
const narrowest: Readonly<Record<Unit, number>> = { px: 0.02, em: 0.02 / 16 }
const slack = 1e-9

interface Piece extends Span {
  readonly entry: StyleEntry
}

const place = ({ declaration }: StyleEntry): string => `${declaration.file}:${declaration.line}`

/** The property holds when adjacent ranges meet: no width up to one pixel wide lies between them, and no two of them share one. */
export const checkBreakpoints = (project: CssProject): CssVerdicts => {
  const out = new Verdicts()
  for (const sheet of project.sheets) {
    const groups = new Map<string, { readonly units: Set<Unit>; readonly pieces: Piece[] }>()
    for (const entry of sheet.entries) {
      const { declaration, conditions, selector, rule } = entry
      if (!isOrdinary(entry) || !isValidDeclaration(declaration.property, declaration.value)) continue
      const { spans, units, rest } = join(conditions.map(conditionRegion))
      const key = JSON.stringify([selector.components, declaration.property, declaration.important, rule.layer, [...new Set(rest)].sort()])
      const group = groups.get(key) ?? { units: new Set<Unit>(), pieces: [] }
      groups.set(key, group)
      for (const unit of units) group.units.add(unit)
      for (const span of spans) group.pieces.push({ ...span, entry })
    }
    const seen = new Set<string>()
    for (const { units, pieces } of groups.values()) {
      const bounded = pieces.filter(({ low, high }) => low > 0 || high < Infinity)
      if (bounded.length < 2) continue
      const { file, line: first } = bounded[0]!.entry.declaration
      const { property } = bounded[0]!.entry.declaration
      const selector = bounded[0]!.entry.selector.text
      if (units.size !== 1) {
        out.report({
          file,
          line: first,
          subject: selector,
          severity: "inconclusive",
          message: `Cannot compare the breakpoints of '${property}' on '${selector}': they use both 'px' and 'em' widths.`,
        })
        continue
      }
      const unit = [...units][0]!
      let clean = true
      for (const before of bounded)
        for (const after of bounded) {
          if (before === after || before.high === Infinity || after.low === 0) continue
          const distance = after.low - before.high
          if (Math.abs(distance) > widest[unit] + slack) continue
          const middle = distance === 0 ? before.high : before.high + distance / 2
          const covering = pieces.filter((piece) => !isEmpty(meet(piece, { low: middle, high: middle, closedLow: true, closedHigh: true })))
          const gap = (distance > narrowest[unit] + slack || (distance === 0 && !before.closedHigh && !after.closedLow)) && covering.length === 0
          const overlap =
            (distance < 0 || (distance === 0 && before.closedHigh && after.closedLow)) &&
            before.low < after.low &&
            before.high < after.high &&
            cssText(before.entry.declaration.value) !== cssText(after.entry.declaration.value)
          if (!gap && !overlap) continue
          const inherited =
            gap &&
            settersOf(property)
              .slice(1)
              .some((name) => sheet.entries.some((item) => item.declaration.property === name && item.conditions.length === 0 && item.selector.text === selector))
          if (inherited) continue
          clean = false
          const { declaration } = after.entry
          const key = `${declaration.file}:${after.entry.rule.line}:${selector}:${at(middle, unit)}`
          if (seen.has(key)) continue
          seen.add(key)
          out.report({
            file: declaration.file,
            line: declaration.line,
            subject: selector,
            severity: "warning",
            message: gap
              ? `No rule sets '${property}' on '${selector}' at a width of ${at(middle, unit)}. The ranges at ${place(before.entry)} and ${place(after.entry)} leave a gap between ${at(before.high, unit)} and ${at(after.low, unit)}.`
              : `Two rules set '${property}' on '${selector}' at a width of ${at(middle, unit)}: ${place(before.entry)} and ${place(after.entry)}.`,
            witness: JSON.stringify({ element: selector, property, width: at(middle, unit), ranges: [place(before.entry), place(after.entry)] }),
          })
        }
      if (clean) out.pass(file)
    }
  }
  return out
}

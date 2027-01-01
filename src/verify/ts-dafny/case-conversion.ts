// Build the Unicode default case mappings supplied by the verifier's JavaScript runtime.
import { escapeDafnyString } from "../emitter"

const isCased = /\p{Cased}/u
const isIgnorable = /\p{Case_Ignorable}/u
const MAX_CODE_POINT = 0x10ffff

interface UnicodeCaseData {
  readonly upper: readonly (readonly [number, string])[]
  readonly lower: readonly (readonly [number, string])[]
  readonly cased: readonly (readonly [number, number])[]
  readonly ignorable: readonly (readonly [number, number])[]
}
let caseData: UnicodeCaseData | undefined

const addRangePoint = (ranges: [number, number][], point: number): void => {
  const last = ranges.at(-1)
  if (last !== undefined && last[1] + 1 === point) last[1] = point
  else ranges.push([point, point])
}

const collectCaseData = (): UnicodeCaseData => {
  if (caseData !== undefined) return caseData
  const upper: [number, string][] = []
  const lower: [number, string][] = []
  const cased: [number, number][] = []
  const ignorable: [number, number][] = []
  for (let point = 0; point <= MAX_CODE_POINT; point += 1) {
    const input = String.fromCodePoint(point)
    const up = input.toUpperCase()
    const down = input.toLowerCase()
    if (up !== input) upper.push([point, up])
    if (down !== input) lower.push([point, down])
    if (isCased.test(input)) addRangePoint(cased, point)
    if (isIgnorable.test(input)) addRangePoint(ignorable, point)
  }
  caseData = { upper, lower, cased, ignorable }
  return caseData
}

export const escapeDafnyUtf16 = (s: string): string => {
  const text = escapeDafnyString(s)
  const units: string[] = []
  for (let i = 0; i < text.length; i += 1) {
    const code = text.charCodeAt(i)
    units.push(code < 32 || (code >= 0xd800 && code <= 0xdfff) ? `\\u${code.toString(16).padStart(4, "0")}` : text[i]!)
  }
  return `"${units.join("")}"`
}

const mapTree = (mappings: readonly (readonly [number, string])[]): string => {
  if (mappings.length === 0) return "source"
  const pivot = Math.floor(mappings.length / 2)
  const [point, value] = mappings[pivot]!
  if (mappings.length === 1) return `if cp == ${point} then ${escapeDafnyUtf16(value)} else source`
  return `if cp < ${point} then (${mapTree(mappings.slice(0, pivot))}) else if cp == ${point} then ${escapeDafnyUtf16(value)} else (${mapTree(mappings.slice(pivot + 1))})`
}

const rangeTree = (ranges: readonly (readonly [number, number])[]): string => {
  if (ranges.length === 0) return "false"
  const pivot = Math.floor(ranges.length / 2)
  const [start, end] = ranges[pivot]!
  if (ranges.length === 1) return start === end ? `cp == ${start}` : `${start} <= cp <= ${end}`
  return `if cp < ${start} then (${rangeTree(ranges.slice(0, pivot))}) else if cp <= ${end} then true else (${rangeTree(ranges.slice(pivot + 1))})`
}

export const UTF16_CASE_DECODER = `function StrCodeUnits(s: string): (width: int)
  requires |s| > 0
  ensures 1 <= width <= 2 && width <= |s|
  { if |s| > 1 && 55296 <= (s[0] as int) <= 56319 && 56320 <= (s[1] as int) <= 57343 then 2 else 1 }
function StrCodePoint(s: string, width: int): int
  requires 1 <= width <= 2 && width <= |s|
  { if width == 2 then 65536 + ((s[0] as int) - 55296) * 1024 + ((s[1] as int) - 56320) else s[0] as int }`

export const upperCaseDefinition = (): string => `function StrUpperMapping(cp: int, source: string): string
  { ${mapTree(collectCaseData().upper)} }
function StrToUpper(s: string): string decreases |s|
  { if |s| == 0 then "" else var width := StrCodeUnits(s); StrUpperMapping(StrCodePoint(s, width), s[..width]) + StrToUpper(s[width..]) }`

export const lowerCaseDefinition = (): string => {
  const data = collectCaseData()
  return `predicate StrIsCased(cp: int) { ${rangeTree(data.cased)} }
predicate StrIsCaseIgnorable(cp: int) { ${rangeTree(data.ignorable)} }
function StrLowerMapping(cp: int, source: string): string { ${mapTree(data.lower)} }
predicate StrFollowedByCased(s: string) decreases |s| {
  if |s| == 0 then false else var width := StrCodeUnits(s); var cp := StrCodePoint(s, width);
  if StrIsCaseIgnorable(cp) then StrFollowedByCased(s[width..]) else StrIsCased(cp)
}
function StrToLowerAt(s: string, followsCased: bool): string decreases |s| {
  if |s| == 0 then "" else var width := StrCodeUnits(s); var cp := StrCodePoint(s, width); var rest := s[width..];
  (if cp == 931 && followsCased && !StrFollowedByCased(rest) then "ς" else StrLowerMapping(cp, s[..width])) +
    StrToLowerAt(rest, if StrIsCaseIgnorable(cp) then followsCased else StrIsCased(cp))
}
function StrToLower(s: string): string { StrToLowerAt(s, false) }`
}

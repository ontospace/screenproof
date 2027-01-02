import { parse } from "css-tree"
import { typedValue } from "../../../lang/css/declaration"
import { cssText, tokenizeCss, type CssToken, type FontFaceRule } from "../syntax"

export interface FontAdvances {
  readonly unitsPerEm: number
  readonly advances: ReadonlyMap<string, number>
  readonly family: string
}

type TableMap = ReadonlyMap<string, DataView>

const tag = (data: DataView, index: number): string => String.fromCharCode(data.getUint8(index), data.getUint8(index + 1), data.getUint8(index + 2), data.getUint8(index + 3))

const trueTypeTables = (binary: Uint8Array): TableMap | undefined => {
  const data = new DataView(binary.buffer, binary.byteOffset, binary.byteLength)
  if (data.byteLength < 12 || data.getUint32(0) !== 0x00010000) return undefined
  const length = data.getUint16(4)
  if (length === 0 || length > 64 || data.byteLength < 12 + length * 16) return undefined
  const tables = new Map<string, DataView>()
  for (let index = 0; index < length; index += 1) {
    const record = 12 + index * 16
    const name = tag(data, record)
    const offset = data.getUint32(record + 8)
    const length = data.getUint32(record + 12)
    if (length === 0 || offset + length > data.byteLength || tables.has(name)) return undefined
    tables.set(name, new DataView(data.buffer, data.byteOffset + offset, length))
  }
  return tables
}

type MapGlyph = (codePoint: number) => number | undefined

const format4 = (map: DataView): MapGlyph | undefined => {
  if (map.byteLength < 16 || map.getUint16(0) !== 4) return undefined
  const length = map.getUint16(2)
  const segments = map.getUint16(6) / 2
  if (!Number.isInteger(segments) || segments < 1 || length < 16 + segments * 8 || length > map.byteLength) return undefined
  const endStart = 14
  const beginStart = endStart + segments * 2 + 2
  const deltaStart = beginStart + segments * 2
  const offsetStart = deltaStart + segments * 2
  return (codepoint) => {
    for (let i = 0; i < segments; i += 1) {
      const end = map.getUint16(endStart + i * 2)
      if (end < codepoint) continue
      const begin = map.getUint16(beginStart + i * 2)
      if (begin > codepoint) return undefined
      const delta = map.getInt16(deltaStart + i * 2)
      const slot = offsetStart + i * 2
      const offset = map.getUint16(slot)
      if (offset === 0) return (codepoint + delta) & 0xffff
      const glyphAddress = slot + offset + (codepoint - begin) * 2
      if (glyphAddress + 2 > length) return undefined
      const glyph = map.getUint16(glyphAddress)
      return glyph === 0 ? undefined : (glyph + delta) & 0xffff
    }
    return undefined
  }
}

const format12 = (map: DataView): MapGlyph | undefined => {
  if (map.byteLength < 16 || map.getUint16(0) !== 12) return undefined
  const length = map.getUint32(4)
  const groups = map.getUint32(12)
  if (length > map.byteLength || groups > 16_384 || 16 + groups * 12 > length) return undefined
  return (codepoint) => {
    for (let i = 0; i < groups; i += 1) {
      const group = 16 + i * 12
      const start = map.getUint32(group)
      if (codepoint < start) return undefined
      if (codepoint <= map.getUint32(group + 4)) return map.getUint32(group + 8) + codepoint - start
    }
    return undefined
  }
}

const cmap = (data: DataView): readonly MapGlyph[] => {
  if (data.byteLength < 4 || data.getUint16(0) !== 0) return []
  const records = data.getUint16(2)
  if (records > 256 || data.byteLength < 4 + records * 8) return []
  const maps: MapGlyph[] = []
  for (let i = 0; i < records; i += 1) {
    const start = 4 + 8 * i
    const platform = data.getUint16(start)
    const encoding = data.getUint16(start + 2)
    if (platform !== 0 && !(platform === 3 && (encoding === 1 || encoding === 10))) continue
    const offset = data.getUint32(start + 4)
    if (offset + 2 > data.byteLength) return []
    const map = new DataView(data.buffer, data.byteOffset + offset, data.byteLength - offset)
    const decoded = format12(map) ?? format4(map)
    if (decoded === undefined) return []
    maps.push(decoded)
  }
  return maps
}

const readFont = (binary: Uint8Array, family: string): FontAdvances | undefined => {
  const tables = trueTypeTables(binary)
  if (tables === undefined) return undefined
  // These tables can select different glyphs or modify positions at shaping
  // time. This profile derives widths only when hmtx gives the final advances.
  if (["GSUB", "GPOS", "kern", "kerx", "morx", "mort", "fvar", "HVAR", "gvar", "trak", "AAT "].some((name) => tables.has(name))) return undefined
  const head = tables.get("head")
  const hhea = tables.get("hhea")
  const maxp = tables.get("maxp")
  const hmtx = tables.get("hmtx")
  const mapping = tables.get("cmap")
  if (head === undefined || hhea === undefined || maxp === undefined || hmtx === undefined || mapping === undefined) return undefined
  if (head.byteLength < 54 || hhea.byteLength < 36 || maxp.byteLength < 6 || head.getUint32(12) !== 0x5f0f3cf5) return undefined
  const em = head.getUint16(18)
  const count = maxp.getUint16(4)
  const metrics = hhea.getUint16(34)
  const mappings = cmap(mapping)
  if (em < 16 || em > 16_384 || metrics === 0 || metrics > count || hmtx.byteLength < metrics * 4 + (count - metrics) * 2 || mappings.length === 0) return undefined
  const advances = new Map<string, number>()
  for (let code = 32; code <= 126; code += 1) {
    const ids = mappings.map((map) => map(code))
    const first = ids[0]
    if (first === undefined || first === 0 || first >= count || ids.some((id) => id !== first)) continue
    advances.set(String.fromCharCode(code), hmtx.getUint16(Math.min(first, metrics - 1) * 4))
  }
  return advances.has("0") ? { unitsPerEm: em, advances, family } : undefined
}

/** The URL of a font source that has no format or the TrueType format. */
const embeddedUrl = (tokens: readonly CssToken[]): string | undefined => {
  const source = parse(cssText(tokens), { context: "value" })
  const [url, format, extra] = source.type === "Value" ? source.children.toArray() : []
  if (url?.type !== "Url" || extra !== undefined) return undefined
  if (format === undefined) return url.value
  const name = format.type === "Function" && format.name.toLowerCase() === "format" && format.children.size === 1 ? format.children.first : null
  return (name?.type === "String" && name.value === "truetype") || (name?.type === "Identifier" && name.name === "truetype") ? url.value : undefined
}

const dataSource = (tokens: readonly CssToken[]): Uint8Array | undefined => {
  const value = embeddedUrl(tokens)
  if (value === undefined) return undefined
  const comma = value.indexOf(",")
  if (comma < 0) return undefined
  const format = value.slice(0, comma).toLowerCase()
  if (!["data:font/ttf;base64", "data:application/x-font-ttf;base64", "data:application/font-sfnt;base64"].includes(format)) return undefined
  const payload = value.slice(comma + 1)
  if (payload.length > 350_000) return undefined
  try {
    return Uint8Array.from(globalThis.atob(payload), (char) => char.charCodeAt(0))
  } catch {
    return undefined
  }
}

export const firstFontFamily = (tokens: readonly CssToken[]): string | undefined => typedValue("font-family", cssText(tokens))?.[0]?.toLowerCase()

export const embeddedFonts = (rules: readonly FontFaceRule[]): ReadonlyMap<string, FontAdvances> => {
  const candidates = new Map<string, FontFaceRule[]>()
  for (const rule of rules) {
    const family = firstFontFamily(rule.declarations.findLast((declaration) => declaration.property === "font-family")?.value ?? [])
    if (family !== undefined) candidates.set(family, [...(candidates.get(family) ?? []), rule])
  }
  const result = new Map<string, FontAdvances>()
  for (const [family, matches] of candidates) {
    const face = matches[0]!
    if (matches.length > 1 || face.media.length > 0 || face.opaque.length > 0) continue
    const regular = face.declarations.every(({ property, value, important }) => {
      if (important) return false
      if (["font-family", "src"].includes(property)) return true
      if (property === "font-weight") return ["normal", "400"].includes(cssText(value))
      if (property === "font-style" || property === "font-stretch" || property === "font-width") return cssText(value) === "normal"
      return property === "font-display" && cssText(value) === "block"
    })
    if (!regular) continue
    const source = face.declarations.findLast((declaration) => declaration.property === "src")
    const binary = source === undefined ? undefined : dataSource(source.value)
    if (binary === undefined) continue
    const font = readFont(binary, family)
    if (font !== undefined) result.set(family, font)
  }
  return result
}

export const resolvedEmbeddedFont = (fonts: ReadonlyMap<string, FontAdvances>, familyCss: string): FontAdvances | undefined => {
  const family = firstFontFamily(tokenizeCss(familyCss))
  return family === undefined ? undefined : fonts.get(family)
}

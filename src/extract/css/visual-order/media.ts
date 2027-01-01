import { lConst } from "../../../check/layout/constraints"
import type { CssDocument, DocumentElement } from "../document"
import { resolveCssPath } from "../paths"
import type { NaturalMedia } from "../reflow/box-model"
import { type Geometry, zero } from "../reflow/geometry"
import { cssExactNumber } from "../scalar"
import { isIdent, tokenizeCss } from "../syntax"

export interface Pixels {
  readonly width: number
  readonly height: number
}

interface SvgRoot {
  readonly attributes: ReadonlyMap<string, string>
  readonly rest: string
}

const xmlSpace = (ch: string | undefined): boolean => ch === " " || ch === "\n" || ch === "\r" || ch === "\t"

/** Read only literal XML attributes from the root element. Unknown SVG/CSS
 * sizing remains opaque, even when a viewBox or another nested SVG has sizes. */
const svgRoot = (source: string): SvgRoot | undefined => {
  if (source.length > 2_000_000) return undefined
  let from = source.charCodeAt(0) === 0xfeff ? 1 : 0
  const whitespace = (): void => {
    while (xmlSpace(source[from])) from++
  }
  whitespace()
  if (source.startsWith("<?xml", from) && xmlSpace(source[from + 5])) {
    const finish = source.indexOf("?>", from + 5)
    if (finish < 0) return undefined
    from = finish + 2
    whitespace()
  }
  while (source.startsWith("<!--", from)) {
    const finish = source.indexOf("-->", from + 4)
    if (finish < 0) return undefined
    from = finish + 3
    whitespace()
  }
  if (!source.startsWith("<svg", from) || !xmlSpace(source[from + 4])) return undefined
  from += 4
  const attributes = new Map<string, string>()
  for (;;) {
    whitespace()
    if (source[from] === ">" || source.startsWith("/>", from)) return { attributes, rest: source.slice(from) }
    const start = from
    while (from < source.length && !xmlSpace(source[from]) && !["=", "<", ">", "/", "'", '"'].includes(source[from]!)) from++
    const name = source.slice(start, from)
    if (name === "" || attributes.has(name)) return undefined
    whitespace()
    if (source[from++] !== "=") return undefined
    whitespace()
    const quote = source[from++]
    if (quote !== "'" && quote !== '"') return undefined
    const finish = source.indexOf(quote, from)
    if (finish < 0) return undefined
    const value = source.slice(from, finish)
    if (value.includes("&") || value.includes("<")) return undefined
    attributes.set(name, value)
    from = finish + 1
  }
}

const svgLength = (raw: string | undefined): number | undefined => {
  if (raw === undefined) return undefined
  const tokens = tokenizeCss(raw.trim())
  if (tokens.length === 2 && (tokens[1]?.gap === true || !isIdent(tokens[1], "px"))) return undefined
  if (tokens.length < 1 || tokens.length > 2 || tokens[0]?.kind !== "number") return undefined
  const length = cssExactNumber(tokens[0].value, 0, 1_000_000)
  return length !== undefined && length >= 1 && Number.isSafeInteger(length) ? length : undefined
}

const intrinsicSvg = (source: string): Pixels | undefined => {
  const root = svgRoot(source)
  if (root === undefined) return undefined
  const { attributes, rest } = root
  if (
    attributes.get("xmlns") !== "http://www.w3.org/2000/svg" ||
    attributes.has("style") ||
    rest.includes("<?") ||
    rest.toLowerCase().includes(":style") ||
    rest.toLowerCase().includes("<style")
  )
    return undefined
  const width = svgLength(attributes.get("width"))
  const height = svgLength(attributes.get("height"))
  return width === undefined || height === undefined ? undefined : { width, height }
}

const startsWithBytes = (text: string, bytes: readonly number[]): boolean => bytes.every((byte, i) => text.charCodeAt(i) === byte)
const readUint = (raw: string, index: number, bytes: number, little: boolean): number => {
  let out = 0
  for (let i = 0; i < bytes; i++) out = out * 256 + raw.charCodeAt(index + (little ? bytes - 1 - i : i))
  return out
}

const rasterPixels = (mime: string, bytes: string): Pixels | undefined => {
  const png = mime === "image/png" && bytes.length >= 33 && startsWithBytes(bytes, [137, 80, 78, 71, 13, 10, 26, 10]) && bytes.slice(12, 16) === "IHDR"
  const gif = mime === "image/gif" && bytes.length >= 14 && (bytes.startsWith("GIF87a") || bytes.startsWith("GIF89a"))
  if (!png && !gif) return undefined
  const width = png ? readUint(bytes, 16, 4, false) : readUint(bytes, 6, 2, true)
  const height = png ? readUint(bytes, 20, 4, false) : readUint(bytes, 8, 2, true)
  return width > 0 && height > 0 && width <= 1_000_000 && height <= 1_000_000 ? { width, height } : undefined
}

const dataPixels = (url: string): Pixels | undefined => {
  const comma = url.indexOf(",", 5)
  if (comma < 0 || url.length > 2_000_000) return undefined
  const [mime, ...params] = url.slice(5, comma).toLowerCase().split(";")
  try {
    const data = decodeURIComponent(url.slice(comma + 1))
    if (!params.includes("base64")) return mime === "image/svg+xml" ? intrinsicSvg(data) : undefined
    const bytes = globalThis.atob(data)
    return mime === "image/svg+xml" ? intrinsicSvg(bytes) : rasterPixels(mime ?? "", bytes)
  } catch {
    return undefined
  }
}

export interface MediaInput {
  readonly node: DocumentElement
  readonly url: string
  readonly pixels?: Pixels
  readonly initial?: Pixels
}

const absoluteImageUrl = (node: DocumentElement, path: string): string => `${node.file}:${path}`
const pixelsFor = (node: DocumentElement, url: string, readFile: (path: string) => string | undefined): Pixels | undefined => {
  if (url.startsWith("data:")) return dataPixels(url)
  const path = resolveCssPath(node.file, url)
  if (path === undefined || !path.toLowerCase().endsWith(".svg")) return undefined
  const text = readFile(path)
  return text === undefined ? undefined : intrinsicSvg(text)
}

const inPicture = (node: DocumentElement): boolean => node.parent?.tag === "picture" && node.parent.children.some(({ tag }) => tag === "source")

export const mediaInputs = (document: CssDocument, readFile: (path: string) => string | undefined): readonly MediaInput[] =>
  document.elements.flatMap((node) => {
    if (node.tag === "img") {
      const src = node.attributes.get("src")?.trim() ?? ""
      const selectsSource = Boolean(node.attributes.get("srcset")?.trim()) || inPicture(node)
      if (src === "" && !selectsSource) return []
      const pixels = selectsSource ? undefined : pixelsFor(node, src, readFile)
      return [{ node, url: selectsSource ? absoluteImageUrl(node, "responsive image") : src, ...(pixels === undefined ? {} : { pixels }) }]
    }
    if (node.tag === "video") {
      const src = node.attributes.get("src") ?? node.children.find(({ tag }) => tag === "source")?.attributes.get("src")
      const poster = node.attributes.get("poster")
      if (!src && !poster) return []
      const initial = { width: 300, height: 150 }
      const pending: MediaInput[] = []
      if (poster) {
        const pixels = pixelsFor(node, poster, readFile)
        pending.push({ node, url: poster, initial, ...(pixels === undefined ? {} : { pixels }) })
      }
      if (src) pending.push({ node, url: src, initial })
      return pending
    }
    return []
  })

export const loadedMedia = (mask: bigint, index: number): boolean => (mask & (1n << BigInt(index))) !== 0n

/** A video can receive its poster before its own metadata. Once video metadata
 * is available its intrinsic size takes precedence over the poster. */
export const intrinsicFor = (geometry: Geometry, media: readonly MediaInput[], mask: bigint): ReadonlyMap<DocumentElement, NaturalMedia> => {
  const selected = new Map<DocumentElement, { readonly input: MediaInput; readonly index: number; readonly loaded: boolean }>()
  for (const [index, input] of media.entries()) {
    const loaded = loadedMedia(mask, index)
    if (loaded || !selected.has(input.node)) selected.set(input.node, { input, index, loaded })
  }
  return new Map(
    [...selected].map(([node, { input, index, loaded }]) => {
      const pixels = loaded ? input.pixels : input.initial
      if (pixels !== undefined) return [node, { width: lConst(pixels.width), height: lConst(pixels.height), ratio: pixels }]
      if (!loaded) return [node, { width: zero, height: zero }]
      return [
        node,
        {
          width: geometry.variable(`media_${node.order}_${index}_width`, "positive"),
          height: geometry.variable(`media_${node.order}_${index}_height`, "positive"),
          unknownRatio: true,
        },
      ]
    })
  )
}

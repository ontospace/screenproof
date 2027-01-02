import { parseXml, XmlDocumentType, XmlElement, XmlProcessingInstruction, type XmlDocument, type XmlNode } from "@rgrove/parse-xml"
import parseDataUrl from "data-urls"
import { imageSize } from "image-size"
import { lConst } from "../../../check/layout/constraints"
import { lightning } from "../../../lang/html/lightning"
import type { CssDocument, DocumentElement } from "../document"
import { resolveCssPath } from "../paths"
import type { NaturalMedia } from "../reflow/box-model"
import { type Geometry, zero } from "../reflow/geometry"

export interface Pixels {
  readonly width: number
  readonly height: number
}

/** Every element below the root, and true when the document has a processing instruction. */
const svgContents = (root: XmlElement): { readonly names: readonly string[]; readonly instructions: boolean } => {
  const names: string[] = []
  let instructions = false
  const pending: XmlNode[] = [...root.children]
  while (pending.length > 0) {
    const node = pending.pop()!
    if (node instanceof XmlProcessingInstruction) instructions = true
    if (!(node instanceof XmlElement)) continue
    names.push(node.name)
    pending.push(...node.children)
  }
  return { names, instructions }
}

/** One SVG length attribute as whole CSS pixels. lightningcss decides the syntax and the unit. Its numbers
 * have single precision, so the value itself comes from the source text. */
const svgLength = (raw: string | undefined): number | undefined => {
  const css = lightning()
  if (raw === undefined || css === undefined) return undefined
  const declarations: unknown[] = []
  let valid = false
  try {
    css.transformStyleAttribute({
      filename: "svg.css",
      code: new globalThis.TextEncoder().encode(`--length:${raw}`),
      visitor: {
        Declaration: (declaration) => {
          declarations.push(declaration)
          if (declaration.property !== "custom" || declaration.value.value.length !== 1) return
          const [part] = declaration.value.value
          valid = (part?.type === "length" && part.value.unit === "px") || (part?.type === "token" && part.value.type === "number")
        },
      },
    })
  } catch {
    return undefined
  }
  const length = Number.parseFloat(raw)
  return valid && declarations.length === 1 && Number.isSafeInteger(length) && length >= 1 && length <= 1_000_000 ? length : undefined
}

/** Read the literal size of an SVG document. Any sizing that a stylesheet, a document type or another
 * sheet can change remains opaque, even when a viewBox or a nested SVG has sizes. */
const intrinsicSvg = (source: string): Pixels | undefined => {
  if (source.length > 2_000_000) return undefined
  let document: XmlDocument
  try {
    document = parseXml(source, { preserveDocumentType: true })
  } catch {
    return undefined
  }
  const { root, children } = document
  if (root === null || children.some((node) => node instanceof XmlDocumentType || node instanceof XmlProcessingInstruction)) return undefined
  const { attributes } = root
  if (root.name !== "svg" || attributes["xmlns"] !== "http://www.w3.org/2000/svg" || attributes["style"] !== undefined) return undefined
  const { names, instructions } = svgContents(root)
  if (instructions || names.some((name) => ["style", "link"].includes(name.slice(name.indexOf(":") + 1).toLowerCase()))) return undefined
  const width = svgLength(attributes["width"])
  const height = svgLength(attributes["height"])
  return width === undefined || height === undefined ? undefined : { width, height }
}

const rasterTypes: Readonly<Record<string, string>> = { "image/png": "png", "image/gif": "gif" }

const rasterPixels = (mime: string, bytes: Uint8Array): Pixels | undefined => {
  const { width, height, type } = imageSize(bytes)
  return rasterTypes[mime] === type && width > 0 && height > 0 && width <= 1_000_000 && height <= 1_000_000 ? { width, height } : undefined
}

const dataPixels = (url: string): Pixels | undefined => {
  if (url.length > 2_000_000) return undefined
  try {
    const data = parseDataUrl(url)
    if (data === null) return undefined
    const mime = data.mimeType.essence
    if (mime !== "image/svg+xml") return Object.hasOwn(rasterTypes, mime) ? rasterPixels(mime, data.body) : undefined
    return intrinsicSvg(new globalThis.TextDecoder(data.mimeType.parameters.get("charset") ?? "utf-8", { fatal: true }).decode(data.body))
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

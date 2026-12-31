// lemmascript-exempt(build-script): Validate relative Markdown links, README HTML asset refs, and all 7 brand assets.
import { existsSync, readdirSync, readFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const PNG_MAGIC = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]
const REQUIRED_SVGS = ["assets/mark.svg", "assets/logo-light.svg", "assets/logo-dark.svg"] as const
const REQUIRED_PNGS: readonly (readonly [string, number?, number?])[] = [
  ["assets/logo-light.png"],
  ["assets/logo-dark.png"],
  ["assets/icon.png"],
  ["assets/social-card.png", 1280, 640],
]
const LINK_RE = /\[[^\]]*\]\(([^)]+)\)/g
const HTML_IMG_SRC_RE = /<img\b[^>]*\bsrc=["']([^"']+)["']/gi
const HTML_SOURCE_SRCSET_RE = /<source\b[^>]*\bsrcset=["']([^"']+)["']/gi

const isExternalOrAnchor = (href: string): boolean =>
  href.startsWith("#") || href.startsWith("http://") || href.startsWith("https://") || href.startsWith("mailto:") || href.startsWith("data:")

const stripFragmentAndQuery = (href: string): string => {
  const hashIdx = href.indexOf("#")
  const withoutHash = hashIdx >= 0 ? href.slice(0, hashIdx) : href
  const queryIdx = withoutHash.indexOf("?")
  return queryIdx >= 0 ? withoutHash.slice(0, queryIdx) : withoutHash
}

const collectMarkdownRecursive = (dir: string, out: string[]): void => {
  if (!existsSync(dir)) return
  const entries = readdirSync(dir, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))
  for (const entry of entries) {
    const full = join(dir, entry.name)
    if (entry.isDirectory()) collectMarkdownRecursive(full, out)
    else if (entry.isFile() && entry.name.endsWith(".md")) out.push(full)
  }
}

const collectMarkdownFiles = (): readonly string[] => {
  const files: string[] = [join(ROOT, "README.md"), join(ROOT, "AGENTS.md")]
  collectMarkdownRecursive(join(ROOT, "docs"), files)
  collectMarkdownRecursive(join(ROOT, "skill"), files)
  return files
}

const checkLocalRef = (filePath: string, rawHref: string, kind: string, errors: string[]): number => {
  const href = rawHref.trim().split(/\s+/)[0] ?? ""
  if (href.length === 0 || isExternalOrAnchor(href)) return 0
  const targetRel = stripFragmentAndQuery(href)
  if (targetRel.length === 0) return 0
  const resolved = resolve(dirname(filePath), targetRel)
  if (!existsSync(resolved)) errors.push(`Broken ${kind} in ${filePath}: "${rawHref}" -> ${resolved}`)
  return 1
}

const checkRegexRefs = (filePath: string, content: string, regex: RegExp, kind: string, errors: string[]): number => {
  let checked = 0
  regex.lastIndex = 0
  let match: RegExpExecArray | null = regex.exec(content)
  while (match !== null) {
    checked += checkLocalRef(filePath, match[1] ?? "", kind, errors)
    match = regex.exec(content)
  }
  regex.lastIndex = 0
  return checked
}

const checkMarkdownLinks = (filePath: string, errors: string[]): number => {
  if (!existsSync(filePath)) {
    errors.push(`Missing markdown file: ${filePath}`)
    return 0
  }
  const content = readFileSync(filePath, "utf8")
  return checkRegexRefs(filePath, content, LINK_RE, "link", errors)
}

const checkReadmeHtmlAssets = (errors: string[]): number => {
  const readmePath = join(ROOT, "README.md")
  if (!existsSync(readmePath)) return 0
  const content = readFileSync(readmePath, "utf8")
  return checkRegexRefs(readmePath, content, HTML_IMG_SRC_RE, "HTML img src", errors) + checkRegexRefs(readmePath, content, HTML_SOURCE_SRCSET_RE, "HTML source srcset", errors)
}

const checkSvgAsset = (relPath: string, errors: string[]): void => {
  const abs = join(ROOT, relPath)
  if (!existsSync(abs)) {
    errors.push(`Missing SVG asset: ${relPath}`)
    return
  }
  const raw = readFileSync(abs, "utf8").trim()
  if (raw.length === 0 || !raw.includes("<svg") || !raw.includes("</svg>")) errors.push(`Invalid SVG XML in ${relPath}`)
}

const checkPngAsset = (relPath: string, expectedWidth: number | undefined, expectedHeight: number | undefined, errors: string[]): void => {
  const abs = join(ROOT, relPath)
  if (!existsSync(abs)) {
    errors.push(`Missing PNG asset: ${relPath}`)
    return
  }
  const bytes = readFileSync(abs)
  if (bytes.length < 24 || !PNG_MAGIC.every((byte, idx) => bytes[idx] === byte)) {
    errors.push(`Invalid PNG header in ${relPath}`)
    return
  }
  const width = bytes.readUInt32BE(16)
  const height = bytes.readUInt32BE(20)
  if (width === 0 || height === 0) errors.push(`Zero PNG dimensions for ${relPath}`)
  if (expectedWidth !== undefined && expectedHeight !== undefined && (width !== expectedWidth || height !== expectedHeight)) {
    errors.push(`Unexpected PNG dimensions for ${relPath}: ${width}x${height} (expected ${expectedWidth}x${expectedHeight})`)
  }
}

const main = (): void => {
  const errors: string[] = []
  const mdFiles = collectMarkdownFiles()
  let refCount = checkReadmeHtmlAssets(errors)
  for (const md of mdFiles) refCount += checkMarkdownLinks(md, errors)
  for (const svg of REQUIRED_SVGS) checkSvgAsset(svg, errors)
  for (const [png, w, h] of REQUIRED_PNGS) checkPngAsset(png, w, h, errors)
  if (errors.length > 0) {
    for (const err of errors) console.error(`check:docs: ${err}`)
    process.exit(1)
  }
  const assetCount = REQUIRED_SVGS.length + REQUIRED_PNGS.length
  console.log(`check:docs: ${mdFiles.length} markdown file(s), ${refCount} relative link/asset ref(s), and ${assetCount} brand asset(s) verified`)
}

main()

// lemmascript-exempt(build-script): Validate relative Markdown links in README.md, AGENTS.md, and docs/*.md and verify brand asset integrity.
import { existsSync, readdirSync, readFileSync } from "node:fs"
import { dirname, join, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const PNG_MAGIC = [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a]
const REQUIRED_SVGS = ["assets/mark.svg", "assets/logo-light.svg", "assets/logo-dark.svg"] as const
const REQUIRED_PNG = "assets/social-card.png"
const LINK_RE = /\[[^\]]*\]\(([^)]+)\)/g

const isExternalOrAnchor = (href: string): boolean =>
  href.startsWith("#") || href.startsWith("http://") || href.startsWith("https://") || href.startsWith("mailto:") || href.startsWith("data:")

const stripFragmentAndQuery = (href: string): string => {
  const hashIdx = href.indexOf("#")
  const withoutHash = hashIdx >= 0 ? href.slice(0, hashIdx) : href
  const queryIdx = withoutHash.indexOf("?")
  return queryIdx >= 0 ? withoutHash.slice(0, queryIdx) : withoutHash
}

const collectMarkdownFiles = (): readonly string[] => {
  const files: string[] = [join(ROOT, "README.md"), join(ROOT, "AGENTS.md")]
  const docsDir = join(ROOT, "docs")
  if (!existsSync(docsDir)) return files
  const entries = readdirSync(docsDir)
    .filter((name) => name.endsWith(".md"))
    .sort((a, b) => a.localeCompare(b))
  for (const name of entries) files.push(join(docsDir, name))
  return files
}

const checkMarkdownLinks = (filePath: string, errors: string[]): number => {
  if (!existsSync(filePath)) {
    errors.push(`Missing markdown file: ${filePath}`)
    return 0
  }
  const content = readFileSync(filePath, "utf8")
  const baseDir = dirname(filePath)
  let checked = 0
  let match: RegExpExecArray | null = LINK_RE.exec(content)
  while (match !== null) {
    const rawHref = (match[1] ?? "").trim().split(/\s+/)[0] ?? ""
    if (rawHref.length > 0 && !isExternalOrAnchor(rawHref)) {
      const targetRel = stripFragmentAndQuery(rawHref)
      if (targetRel.length > 0) {
        checked += 1
        const resolved = resolve(baseDir, targetRel)
        if (!existsSync(resolved)) {
          errors.push(`Broken link in ${filePath}: "${rawHref}" -> ${resolved}`)
        }
      }
    }
    match = LINK_RE.exec(content)
  }
  LINK_RE.lastIndex = 0
  return checked
}

const checkSvgAsset = (relPath: string, errors: string[]): void => {
  const abs = join(ROOT, relPath)
  if (!existsSync(abs)) {
    errors.push(`Missing SVG asset: ${relPath}`)
    return
  }
  const raw = readFileSync(abs, "utf8").trim()
  if (raw.length === 0 || !raw.includes("<svg") || !raw.includes("</svg>")) {
    errors.push(`Invalid SVG XML in ${relPath}`)
  }
}

const checkPngAsset = (relPath: string, expectedWidth: number, expectedHeight: number, errors: string[]): void => {
  const abs = join(ROOT, relPath)
  if (!existsSync(abs)) {
    errors.push(`Missing PNG asset: ${relPath}`)
    return
  }
  const bytes = readFileSync(abs)
  if (bytes.length < 24) {
    errors.push(`PNG asset too small: ${relPath} (${bytes.length} bytes)`)
    return
  }
  for (let i = 0; i < PNG_MAGIC.length; i += 1) {
    if (bytes[i] !== PNG_MAGIC[i]) {
      errors.push(`Invalid PNG magic bytes in ${relPath}`)
      return
    }
  }
  const width = bytes.readUInt32BE(16)
  const height = bytes.readUInt32BE(20)
  if (width !== expectedWidth || height !== expectedHeight) {
    errors.push(`Unexpected PNG dimensions for ${relPath}: ${width}x${height} (expected ${expectedWidth}x${expectedHeight})`)
  }
}

const main = (): void => {
  const errors: string[] = []
  const mdFiles = collectMarkdownFiles()
  let linkCount = 0
  for (const md of mdFiles) linkCount += checkMarkdownLinks(md, errors)
  for (const svg of REQUIRED_SVGS) checkSvgAsset(svg, errors)
  checkPngAsset(REQUIRED_PNG, 1280, 640, errors)
  if (errors.length > 0) {
    for (const err of errors) console.error(`check:docs: ${err}`)
    process.exit(1)
  }
  console.log(`check:docs: ${mdFiles.length} markdown file(s), ${linkCount} relative link(s), and 4 asset(s) verified`)
}

main()

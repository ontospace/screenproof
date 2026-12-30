// lemmascript-exempt(build-script): Enforce the 500-line ceiling on source and script files while excluding isolated fixtures.
import { existsSync, readdirSync, readFileSync } from "node:fs"
import { join, relative, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const MAX_LINES = 500
const SKIP_DIRS = new Set(["node_modules", "dist", ".git", ".lemmascript", ".cache", ".claude", "fixtures"])

const walk = (dir: string, out: string[]): void => {
  if (!existsSync(dir)) return
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.isDirectory()) {
      if (!SKIP_DIRS.has(entry.name)) walk(join(dir, entry.name), out)
      continue
    }
    if (/\.(ts|tsx|mts|cts|css)$/.test(entry.name)) out.push(join(dir, entry.name))
  }
}

const files: string[] = []
walk(join(ROOT, "src"), files)
walk(join(ROOT, "scripts"), files)
const bad: string[] = []
for (const file of files) {
  const lines = readFileSync(file, "utf8").split(/\r?\n/).length
  if (lines > MAX_LINES) bad.push(`${relative(ROOT, file)}: ${lines} lines (max ${MAX_LINES})`)
}
if (bad.length > 0) {
  for (const line of bad) console.error(`loc:check: ${line}`)
  process.exit(1)
}
console.log(`loc:check: ${files.length} files <= ${MAX_LINES} lines`)

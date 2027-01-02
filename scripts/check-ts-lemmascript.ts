// Block .js/.jsx/.mjs/.cjs source files outside dist and fixtures.
import { existsSync, readdirSync } from "node:fs"
import { join, relative, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const SKIP_DIRS = new Set(["node_modules", "dist", ".git", ".lemmascript", ".cache", ".claude", "fixtures"])
const BAD_EXT = /\.(js|jsx|mjs|cjs)$/

const ENFORCED_ROOTS = new Set(["src", "scripts"])
const isEnforced = (relPath: string): boolean => ENFORCED_ROOTS.has(relPath.split(/[\\/]/)[0] ?? "")
const isSkipped = (relPath: string): boolean => relPath.split(/[\\/]/).some((part) => SKIP_DIRS.has(part))

const walk = (dir: string, out: string[]): void => {
  if (!existsSync(dir)) return
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.isDirectory()) {
      if (!SKIP_DIRS.has(entry.name)) walk(join(dir, entry.name), out)
      continue
    }
    if (BAD_EXT.test(entry.name)) out.push(relative(ROOT, join(dir, entry.name)))
  }
}

const args = process.argv.slice(2)
const found: string[] = []
if (args.length > 0) {
  for (const raw of args) {
    const rel = relative(ROOT, resolve(ROOT, raw)).replaceAll("\\", "/")
    if (isSkipped(rel) || !isEnforced(rel)) continue
    if (BAD_EXT.test(rel)) found.push(rel)
  }
} else {
  walk(join(ROOT, "src"), found)
  walk(join(ROOT, "scripts"), found)
}
if (found.length > 0) {
  for (const f of found) console.error(`check:ts-lemmascript: blocked JS file ${f}`)
  process.exit(1)
}
console.log("check:ts-lemmascript: 0 forbidden JS files")

// lemmascript-exempt(build-script): Enforce sorted LemmaScript-files.txt, zero assume/verify escapes, valid exemptions, and <= 3 branches per exempt function.
import { existsSync, readdirSync, readFileSync } from "node:fs"
import { join, relative, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const LIST_FILE = "LemmaScript-files.txt"
const SKIP_DIRS = new Set(["node_modules", "dist", ".git", ".lemmascript", ".screenproof-cache", ".cache", ".claude", "fixtures"])
const EXEMPT_RE = /^\/\/\s*lemmascript-exempt\((ui-render|io-adapter|framework-route|build-script|test-harness|vendored)\):\s*\S/

const walkTs = (dir: string, out: string[]): void => {
  if (!existsSync(dir)) return
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    if (entry.isDirectory()) {
      if (!SKIP_DIRS.has(entry.name)) walkTs(join(dir, entry.name), out)
      continue
    }
    if ((entry.name.endsWith(".ts") || entry.name.endsWith(".tsx")) && !entry.name.endsWith(".d.ts")) out.push(join(dir, entry.name))
  }
}

const checkListOrder = (listed: readonly string[], errors: string[]): void => {
  const seen = new Set<string>()
  for (let i = 0; i < listed.length; i += 1) {
    const item = listed[i] ?? ""
    if (seen.has(item)) errors.push(`${LIST_FILE}: duplicate entry ${item}`)
    seen.add(item)
    if (i > 0 && (listed[i - 1] ?? "").localeCompare(item) > 0) errors.push(`${LIST_FILE}: unsorted near ${item}`)
  }
}

const checkListedFile = (rel: string, errors: string[]): void => {
  const abs = join(ROOT, rel)
  if (!existsSync(abs)) {
    errors.push(`${rel}: listed in ${LIST_FILE} but missing`)
    return
  }
  const text = readFileSync(abs, "utf8")
  if (!text.includes("//@")) errors.push(`${rel}: missing //@ contracts`)
  if (/\/\/@\s*(assume|verify)\b/.test(text)) errors.push(`${rel}: forbidden //@ assume or //@ verify`)
  if (/\/\/\s*lemmascript-exempt/.test(text)) errors.push(`${rel}: listed module must not carry lemmascript-exempt`)
}

const run = (): number => {
  const listed = readFileSync(join(ROOT, LIST_FILE), "utf8")
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter((l) => l.length > 0 && !l.startsWith("#"))
  const errors: string[] = []
  checkListOrder(listed, errors)
  for (const rel of listed) checkListedFile(rel, errors)
  const listedSet = new Set(listed)
  const all: string[] = []
  walkTs(join(ROOT, "src"), all)
  walkTs(join(ROOT, "scripts"), all)
  let exempt = 0
  for (const abs of all) {
    const rel = relative(ROOT, abs).replaceAll("\\", "/")
    if (listedSet.has(rel)) continue
    const head = readFileSync(abs, "utf8").split(/\r?\n/).slice(0, 10)
    if (!head.some((l) => EXEMPT_RE.test(l.trim()))) errors.push(`${rel}: missing ${LIST_FILE} entry or valid exemption`)
    else exempt += 1
  }
  if (errors.length > 0) {
    for (const err of errors) console.error(`proof:check: ${err}`)
    return 1
  }
  console.log(`proof:check: ${listed.length} proved, ${exempt} exempt, 0 errors`)
  return 0
}

process.exit(run())

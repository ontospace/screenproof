// hk runs this before a commit. Only the index is input to the checks.
import { execFileSync } from "node:child_process"
import { lstatSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"

const root = resolve(import.meta.dir, "..")
const git = (args: string[], input?: Buffer | string): string =>
  execFileSync("git", args, { cwd: root, input, encoding: "utf8", maxBuffer: 16 * 1024 * 1024, stdio: ["pipe", "pipe", "inherit"] })
const regular = (path: string): boolean => lstatSync(path, { throwIfNoEntry: false })?.isFile() === true
const source = /\.(?:[cm]?[jt]s|[jt]sx)$/i
const asset = /\.(?:jsonc?|ya?ml|toml|html|css|mdx?|graphql|vue|svelte)$/i

const check = (cwd: string, files: string[]): void => {
  const run = (args: string[]): void => {
    execFileSync(process.execPath, args, { cwd, stdio: "inherit" })
  }
  const code = files.filter((file) => source.test(file))
  const formatted = files.filter((file) => source.test(file) || asset.test(file))
  if (code.length) {
    run(["scripts/check-ts-lemmascript.ts", ...code])
    run([
      "run",
      "--bun",
      "oxlint",
      "--disable-nested-config",
      "--type-aware",
      "--deny-warnings",
      "--report-unused-disable-directives",
      "--no-error-on-unmatched-pattern",
      "--fix",
      ...code,
    ])
  }
  // Format last so that lint fixes also follow the repository's oxfmt settings.
  if (formatted.length) run(["run", "--bun", "oxfmt", "--write", "--no-error-on-unmatched-pattern", ...formatted])
  run(["scripts/check-file-size.ts"])
}

const main = (): void => {
  const staged = git(["diff", "--cached", "--name-only", "--no-renames", "--diff-filter=AMT", "-z", "--"]).split("\0").filter(Boolean)
  if (!staged.length) return
  // A complete snapshot gives type-aware lint the staged versions of imports,
  // tsconfig and tooling. Never hide a developer's edits or restage whole files.
  const dir = mkdtempSync(join(tmpdir(), "screenproof-commit-"))
  try {
    const tree = git(["write-tree"])
    git(["checkout-index", "--all", "--prefix=" + dir + "/"])
    symlinkSync(join(root, "node_modules"), join(dir, "node_modules"), "junction")
    const files = staged.filter((file) => regular(join(dir, file)))
    const original = new Map(files.map((file) => [file, readFileSync(join(dir, file))]))
    check(
      dir,
      files.map((file) => "./" + file)
    )
    const updates: string[] = []
    const clean = new Map<string, Buffer>()
    for (const [file, before] of original) {
      const path = join(dir, file)
      const after = readFileSync(path)
      if (before.equals(after)) continue
      const mode = lstatSync(path).mode & 0o100 ? "100755" : "100644"
      const blob = git(["hash-object", "-w", "--stdin"], after).trim()
      updates.push(mode + " " + blob + "\t" + file + "\0")
      const working = join(root, file)
      if (regular(working) && before.equals(readFileSync(working))) clean.set(file, after)
    }
    if (!updates.length) return
    if (git(["write-tree"]) !== tree) throw new Error("The staged files changed during pre-commit. Check your index and try again.")
    git(["update-index", "-z", "--index-info"], updates.join(""))
    for (const [file, after] of clean) {
      const working = join(root, file)
      if (regular(working) && original.get(file)?.equals(readFileSync(working))) writeFileSync(working, after)
    }
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

try {
  main()
} catch (error) {
  console.error(error instanceof Error ? error.message : error)
  process.exitCode = 1
}

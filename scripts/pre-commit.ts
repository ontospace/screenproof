// lemmascript-exempt(build-script): Pre-commit gate runner invoked by hk (hk.pkl).
import { spawnSync } from "node:child_process"
import { existsSync } from "node:fs"
import { resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")

const run = (cmd: string[]): void => {
  const proc = spawnSync(cmd[0]!, cmd.slice(1), { cwd: ROOT, stdio: "inherit" })
  if (proc.status !== 0) process.exit(proc.status ?? 1)
}

const staged = spawnSync("git", ["diff", "--cached", "--name-only", "--no-renames", "-z", "--"], { cwd: ROOT, encoding: "utf8" })
if (staged.status !== 0) process.exit(staged.status ?? 1)
const files = staged.stdout.split("\0").filter(Boolean)
if (files.length === 0) process.exit(0)

const existing = files.filter((file) => existsSync(resolve(ROOT, file)))
const codeFiles = existing.filter((file) => /\.(?:[cm]?ts|tsx|[cm]?js|jsx)$/i.test(file))

run(["bunx", "--bun", "lint-staged"])
if (codeFiles.length > 0) {
  run(["bun", "scripts/check-ts-lemmascript.ts", ...codeFiles])
}
run(["bun", "scripts/check-file-size.ts"])

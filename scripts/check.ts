// Full verification pipeline runner for @ontoapp/screenproof.
import { spawnSync } from "node:child_process"
import { resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const STEPS: readonly (readonly [string, string])[] = [
  ["format:check", "bun run format:check"],
  ["lint", "bun run lint"],
  ["typecheck", "bun run typecheck"],
  ["typecheck:examples", "bun run --bun tsrs --noEmit -p tsconfig.examples.json"],
  ["check:solver", "bun run check:solver"],
  ["loc:check", "bun run loc:check"],
  ["check:ts-lemmascript", "bun run check:ts-lemmascript"],
  ["check:parsers", "bun run check:parsers"],
  ["verify", "bun run verify"],
  ["check:docs", "bun run check:docs"],
  ["build", "bun run build"],
  ["test", "bun test test"],
  ["pack:check", "bun run pack:check"],
]

for (const [name, cmd] of STEPS) {
  console.log(`==> ${name}`)
  const res = spawnSync("sh", ["-c", cmd], { cwd: ROOT, stdio: "inherit" })
  if (res.status !== 0) {
    console.error(`check:full failed at ${name} (exit ${res.status ?? 1})`)
    process.exit(res.status ?? 1)
  }
}
console.log("check:full: all checks passed")

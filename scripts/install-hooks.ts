// lemmascript-exempt(build-script): Install hk Git hooks from package.json prepare when mise and hk are available.
import { spawnSync } from "node:child_process"

const skip = (): boolean => Boolean(process.env.CI || process.env.HK === "0")

const missingTools = (): string[] => ["mise", "hk"].filter((tool) => spawnSync(tool, ["--version"], { stdio: "ignore" }).status !== 0)

const run = (): void => {
  if (skip()) return
  const missing = missingTools()
  if (missing.length > 0) {
    console.warn(`Git hooks skipped: ${missing.join(" and ")} not found. Run \`mise install && bun install\` to enable hk hooks.`)
    return
  }
  const hk = spawnSync("hk", ["install", "--mise"], { stdio: "inherit" })
  if (hk.status !== 0) process.exit(hk.status ?? 1)
}

run()

// lemmascript-exempt(build-script): Verify proof-gate sensitivity by mutating one contract in a temp copy and asserting Bayleaf rejects it.
import { spawnSync } from "node:child_process"
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const TARGET = join(ROOT, "src/machine-rules.ts")

const run = (): number => {
  const dir = mkdtempSync(join(tmpdir(), "screenproof-mut-"))
  try {
    const mutated = join(dir, "machine-rules.ts")
    const src = readFileSync(TARGET, "utf8").replace("return min <= max", "return min < max")
    const flipped = src.includes("return errorCount <= 0 && failedCheckCount <= 0")
      ? src.replace("return errorCount <= 0 && failedCheckCount <= 0", "return errorCount <= 1 && failedCheckCount <= 0")
      : src
    if (flipped === readFileSync(TARGET, "utf8")) {
      console.error("proof:mutation: mutation pattern did not match target file")
      return 1
    }
    writeFileSync(mutated, flipped, "utf8")
    const lsc = join(ROOT, "node_modules/.bin/lsc")
    if (!existsSync(lsc)) {
      console.error("proof:mutation: missing node_modules/.bin/lsc")
      return 2
    }
    const res = spawnSync(lsc, ["check", "--backend=dafny", mutated], { cwd: ROOT, encoding: "utf8" })
    if (res.status === 0) {
      console.error("proof:mutation: FAIL - mutated proof unexpectedly passed!")
      return 1
    }
    console.log("proof:mutation: PASS - mutated contract rejected by verifier")
    return 0
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

process.exit(run())

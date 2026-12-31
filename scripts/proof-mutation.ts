// lemmascript-exempt(build-script): Verify proof-gate sensitivity by mutating a live LemmaScript-files.txt contract in a temp copy and asserting Bayleaf rejects it.
import { spawnSync } from "node:child_process"
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readlinkSync, rmSync, symlinkSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { basename, join, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const LIST_FILE = join(ROOT, "LemmaScript-files.txt")
const SHIM_DIR = join(ROOT, ".cache/bayleaf-bin")
const BIN_DIR = join(ROOT, "node_modules/.bin")
const REJECTION_RE = /(Error:|postcondition|could not be proved|assertion|verified\b.*\b[1-9]\d*\s+errors?(?:\(s\))?\b)/i

const findExe = (name: string): string | undefined => {
  const res = spawnSync("which", [name], { encoding: "utf8" })
  if (res.status !== 0) return undefined
  const hit = res.stdout.trim().split(/\r?\n/)[0]
  return hit && hit.length > 0 ? hit : undefined
}

const ensureBayleafShim = (): boolean => {
  const shim = join(SHIM_DIR, "dafny")
  if (existsSync(shim)) return true
  const bayleaf = process.env.BAYLEAF_PATH || findExe("bayleaf")
  if (!bayleaf) return false
  mkdirSync(SHIM_DIR, { recursive: true })
  let current: string | undefined
  try {
    current = readlinkSync(shim)
  } catch {
    current = undefined
  }
  if (current !== bayleaf) {
    rmSync(shim, { force: true })
    symlinkSync(bayleaf, shim)
  }
  return true
}

const selectTarget = (): { readonly rel: string; readonly abs: string; readonly original: string; readonly mutated: string } | undefined => {
  const listed = readFileSync(LIST_FILE, "utf8")
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter((l) => l.length > 0 && !l.startsWith("#"))
  const rel = listed.includes("src/machine-rules.ts") ? "src/machine-rules.ts" : listed.find((item) => readFileSync(join(ROOT, item), "utf8").includes("//@ ensures"))
  if (!rel) return undefined
  const abs = join(ROOT, rel)
  const original = readFileSync(abs, "utf8")
  const mutated = original.replace("return errorCount <= 0 && failedCheckCount <= 0", "return errorCount <= 1 && failedCheckCount <= 0")
  if (mutated === original) return undefined
  return { rel, abs, original, mutated }
}

const run = (): number => {
  const target = selectTarget()
  if (!target) {
    console.error("proof:mutation: could not locate live //@ ensures mutation target in LemmaScript-files.txt")
    return 1
  }
  const lsc = existsSync(join(BIN_DIR, "lsc")) ? join(BIN_DIR, "lsc") : findExe("lsc")
  if (!lsc) {
    console.error("proof:mutation: missing lsc binary (checked node_modules/.bin/lsc and PATH)")
    return 2
  }
  const hasVerifier = ensureBayleafShim() || Boolean(findExe("dafny")) || Boolean(findExe("bayleaf"))
  if (!hasVerifier) {
    console.error("proof:mutation: missing bayleaf/dafny verifier binary (checked .cache/bayleaf-bin, BAYLEAF_PATH, and PATH)")
    return 2
  }

  // Run in an isolated temp dir so lsc generates a fresh .dfy and Bayleaf proves the mutated contract instead of stopping on stale .lemmascript/*.dfy warnings.
  const dir = mkdtempSync(join(tmpdir(), "screenproof-mut-"))
  const env: NodeJS.ProcessEnv = {
    ...process.env,
    PATH: `${SHIM_DIR}:${BIN_DIR}:${process.env.PATH ?? ""}`,
  }

  try {
    const mutatedFile = join(dir, basename(target.rel))
    writeFileSync(mutatedFile, target.mutated, "utf8")
    const res = spawnSync(lsc, ["check", "--backend=dafny", mutatedFile], { cwd: dir, env, encoding: "utf8" })
    if (res.error) {
      console.error(`proof:mutation: verifier failed to execute (${res.error.message})`)
      return 2
    }
    if (res.status === 127) {
      console.error(`proof:mutation: verifier command not found (exit 127)\n${res.stderr ?? ""}`)
      return 2
    }
    const output = `${res.stdout ?? ""}\n${res.stderr ?? ""}`.trim()
    if (res.status === 0) {
      console.error(`proof:mutation: FAIL - mutated ${target.rel} unexpectedly passed!`)
      return 1
    }
    if (!REJECTION_RE.test(output)) {
      console.error(`proof:mutation: FAIL - verifier exited ${res.status} without a contract rejection diagnostic:\n${output}`)
      return 2
    }
    console.log(`proof:mutation: PASS - mutated contract in ${target.rel} rejected by verifier`)
    return 0
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

process.exit(run())

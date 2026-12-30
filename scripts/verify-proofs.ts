// lemmascript-exempt(build-script): Verify every LemmaScript-files.txt module with native Bayleaf or @ontoapp/bayleaf WASM + z3.
import { spawnSync } from "node:child_process"
import { existsSync, mkdirSync, readFileSync, readlinkSync, realpathSync, rmSync, symlinkSync } from "node:fs"
import { basename, join, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "..")
const SHIM_DIR = join(ROOT, ".cache/bayleaf-bin")

const findExe = (name: string): string | undefined => {
  const res = spawnSync("which", [name], { encoding: "utf8" })
  if (res.status !== 0) return undefined
  const hit = res.stdout.trim().split(/\r?\n/)[0]
  return hit && hit.length > 0 ? hit : undefined
}

const isBayleaf = (path: string): boolean => {
  try {
    if (basename(realpathSync(path)).includes("bayleaf")) return true
  } catch {
    return false
  }
  return spawnSync(path, ["--help"], { encoding: "utf8" }).stdout.includes("bayleaf")
}

const ensureShim = (bayleaf: string): string => {
  mkdirSync(SHIM_DIR, { recursive: true })
  const shim = join(SHIM_DIR, "dafny")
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
  return SHIM_DIR
}

const runOne = async (lsc: string, env: NodeJS.ProcessEnv, file: string): Promise<{ file: string; ok: boolean; output: string }> => {
  const proc = Bun.spawn([lsc, "check", "--backend=dafny", join(ROOT, file)], { cwd: ROOT, env, stdout: "pipe", stderr: "pipe" })
  const [out, err, code] = await Promise.all([new Response(proc.stdout).text(), new Response(proc.stderr).text(), proc.exited])
  return { file, ok: code === 0, output: (err || out).trim() }
}

const run = async (): Promise<number> => {
  const args = process.argv.slice(2)
  const listed = readFileSync(join(ROOT, "LemmaScript-files.txt"), "utf8")
    .split(/\r?\n/)
    .map((l) => l.trim())
    .filter((l) => l.length > 0 && !l.startsWith("#"))
  const targets = args.length > 0 ? args : listed
  const lsc = existsSync(join(ROOT, "node_modules/.bin/lsc")) ? join(ROOT, "node_modules/.bin/lsc") : findExe("lsc")
  const bayleaf = process.env.BAYLEAF_PATH || findExe("bayleaf")
  if (!lsc || !bayleaf || !isBayleaf(bayleaf)) {
    console.error(`verify: requires lsc and native bayleaf (BAYLEAF_PATH). lsc=${lsc ?? "missing"}, bayleaf=${bayleaf ?? "missing"}`)
    return 2
  }
  const env: NodeJS.ProcessEnv = { ...process.env, PATH: `${ensureShim(bayleaf)}:${process.env.PATH ?? ""}` }
  const jobs = Math.max(1, Number(process.env.SCREENPROOF_JOBS ?? process.env.ONTO_JOBS ?? "4") || 4)
  let passed = 0
  let failed = 0
  for (let i = 0; i < targets.length; i += jobs) {
    const results = await Promise.all(targets.slice(i, i + jobs).map((f) => runOne(lsc, env, f)))
    for (const res of results) {
      if (res.ok) {
        passed += 1
        console.log(`  PASS ${res.file}`)
      } else {
        failed += 1
        console.error(`  FAIL ${res.file}\n${res.output}\n`)
      }
    }
  }
  console.log(`verify: ${passed} proved, ${failed} failed (Bayleaf)`)
  return failed > 0 ? 1 : 0
}

run().then(
  (code) => process.exit(code),
  (err: unknown) => {
    console.error(err instanceof Error ? err.message : String(err))
    process.exit(2)
  }
)

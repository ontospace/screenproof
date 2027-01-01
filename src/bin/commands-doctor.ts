// `screenproof doctor` diagnostics plus git-changed/staged, rule-glob, and baseline fingerprint helpers.
import { spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, readFileSync, writeFileSync } from "node:fs"
import { createRequire } from "node:module"
import { relative, resolve } from "node:path"
import { findBloodBrowserBinary, findChromiumBinary } from "../browser/index"
import { loadScreenproofConfig } from "../config/load"
import type { ReceiptFinding } from "../receipt"
import { findBayleafBinary, getBayleafVersion, loadBayleafWasm } from "../verify/bayleaf"
import { probeBayleafNodeStatus } from "../verify/bayleaf-node"
import { findZ3Binary, getZ3Version } from "../verify/smt"
import { EXIT_FAIL, EXIT_OK, type ParsedCli } from "./cli-args"
import { isValidHttpUrl } from "../standard/crawl-probe"
import { parseFindingLocation } from "./format"

export interface DoctorCheck {
  readonly name: string
  readonly status: "pass" | "warn" | "fail"
  readonly detail: string
  readonly hint?: string
}

const parseNonEmptyLines = (stdout: string): Set<string> =>
  new Set(
    stdout
      .split(/\r?\n/)
      .map((s) => s.trim().replaceAll("\\", "/"))
      .filter(Boolean)
  )

/** Query git for changed, staged, or `--since <ref>` file paths relative to `rootDir`. */
export const getGitChangedFiles = (rootDir: string, mode: "changed" | "staged" | { readonly since: string }): ReadonlySet<string> | undefined => {
  const args =
    mode === "staged"
      ? ["diff", "--cached", "--name-only", "--relative"]
      : mode === "changed"
        ? ["diff", "--name-only", "--relative", "HEAD"]
        : ["diff", "--name-only", "--relative", mode.since]
  const res = spawnSync("git", args, { cwd: rootDir, encoding: "utf8" })
  if (res.status !== 0) {
    if (mode !== "changed") return undefined
    const fallback = spawnSync("git", ["diff", "--name-only", "--relative"], { cwd: rootDir, encoding: "utf8" })
    return fallback.status === 0 ? parseNonEmptyLines(fallback.stdout) : undefined
  }
  return parseNonEmptyLines(res.stdout)
}

const globToRegExp = (pattern: string): RegExp => {
  const escaped = pattern
    .replace(/[.+^${}()|[\]\\]/g, "\\$&")
    .replace(/\*/g, ".*")
    .replace(/\?/g, ".")
  return new RegExp(`^${escaped}$`, "i")
}

/** Match a rule ID against one or more `--rule` patterns (exact, glob `*`/`?`, or substring). */
export const matchesRulePatterns = (ruleId: string, patterns: readonly string[]): boolean => {
  if (patterns.length === 0) return true
  const expanded = patterns.flatMap((p) =>
    p
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean)
  )
  if (expanded.length === 0) return true
  return expanded.some((pat) => {
    if (pat.includes("*") || pat.includes("?")) return globToRegExp(pat).test(ruleId)
    return ruleId === pat || ruleId.includes(pat)
  })
}

const relativeFindingLocation = (finding: ReceiptFinding, baseDir: string): { readonly rel: string; readonly line?: number } => {
  const loc = parseFindingLocation(finding.location)
  const rel = isValidHttpUrl(loc.file) ? loc.file : relative(baseDir, resolve(baseDir, loc.file)).replaceAll("\\", "/")
  return { rel, ...(loc.line !== undefined ? { line: loc.line } : {}) }
}

/** Compute a stable fingerprint `(code, file, message-hash)` for baseline suppression. */
export const computeFindingFingerprint = (finding: ReceiptFinding, baseDir: string): string => {
  const { rel } = relativeFindingLocation(finding, baseDir)
  const msgHash = createHash("sha256").update(finding.message.trim()).digest("hex").slice(0, 12)
  return `${finding.code}|${rel}|${msgHash}`
}

/** Compute legacy line-based fingerprint `(code, file, line)` for baseline matching. */
const computeLineFingerprint = (finding: ReceiptFinding, baseDir: string): string | undefined => {
  const { rel, line } = relativeFindingLocation(finding, baseDir)
  return line !== undefined ? `${finding.code}|${rel}:${line}` : undefined
}

interface BaselineFile {
  readonly schemaVersion: 1
  readonly fingerprints: readonly string[]
}

/** Load baseline fingerprint set from disk. */
export const loadBaselineFingerprints = (filePath: string): ReadonlySet<string> => {
  const abs = resolve(filePath)
  if (!existsSync(abs)) throw new Error(`Baseline file not found: ${filePath}`)
  const parsed = JSON.parse(readFileSync(abs, "utf8")) as Partial<BaselineFile>
  if (!Array.isArray(parsed.fingerprints)) throw new Error(`Invalid baseline JSON in ${filePath}: expected { fingerprints: string[] }.`)
  return new Set(parsed.fingerprints.filter((x): x is string => typeof x === "string"))
}

/** Filter out findings whose fingerprint exists in the loaded baseline set. */
export const applyBaseline = (
  findings: readonly ReceiptFinding[],
  baseline: ReadonlySet<string>,
  baseDir: string
): { readonly kept: ReceiptFinding[]; readonly suppressed: number } => {
  const kept: ReceiptFinding[] = []
  let suppressed = 0
  for (const f of findings) {
    const hashFp = computeFindingFingerprint(f, baseDir)
    const lineFp = computeLineFingerprint(f, baseDir)
    if (baseline.has(hashFp) || (lineFp !== undefined && baseline.has(lineFp))) {
      suppressed += 1
      continue
    }
    kept.push(f)
  }
  return { kept, suppressed }
}

/** Write current findings as a baseline JSON file. */
export const writeBaselineFile = (filePath: string, findings: readonly ReceiptFinding[], baseDir: string): number => {
  const unique = new Set<string>()
  for (const f of findings) unique.add(computeFindingFingerprint(f, baseDir))
  const sorted = [...unique].sort((a, b) => a.localeCompare(b))
  const payload: BaselineFile = { schemaVersion: 1, fingerprints: sorted }
  writeFileSync(resolve(filePath), `${JSON.stringify(payload, null, 2)}\n`, "utf8")
  return sorted.length
}

const parseMinor = (raw: string): readonly [number, number] => {
  const parts = raw.split(".")
  return [Number(parts[0] ?? "0"), Number(parts[1] ?? "0")]
}

const meetsMinVersion = (raw: string, minMajor: number, minMinor: number): boolean => {
  const [major, minor] = parseMinor(raw)
  return major > minMajor || (major === minMajor && minor >= minMinor)
}

const checkRuntime = (): DoctorCheck => {
  const bunVer = (process.versions as Record<string, string | undefined>).bun
  if (typeof bunVer === "string") {
    return meetsMinVersion(bunVer, 1, 4)
      ? { name: "Runtime", status: "pass", detail: `Bun ${bunVer} (Node compat ${process.versions.node})` }
      : { name: "Runtime", status: "warn", detail: `Bun ${bunVer} (< 1.4 required)`, hint: "Upgrade to Bun >= 1.4 or Node >= 22.5." }
  }
  return meetsMinVersion(process.versions.node, 22, 5)
    ? { name: "Runtime", status: "pass", detail: `Node ${process.versions.node}` }
    : { name: "Runtime", status: "warn", detail: `Node ${process.versions.node} (< 22.5 required)`, hint: "Upgrade to Node >= 22.5 or Bun >= 1.4." }
}

const checkZ3 = async (): Promise<DoctorCheck> => {
  const envZ3 = process.env.Z3_PATH?.trim()
  if (!envZ3) {
    const node = await probeBayleafNodeStatus()
    if (node.available) {
      return { name: "Z3 SMT solver", status: "pass", detail: `${node.z3Version ?? "bundled"} (in-process @ontoapp/bayleaf/node — zero install)` }
    }
  }
  const bin = findZ3Binary()
  if (bin === undefined) {
    return {
      name: "Z3 SMT solver",
      status: "warn",
      detail: "Not found on PATH or cached @ontoapp/bayleaf/node",
      hint: "Run `screenproof check` once online to auto-download @ontoapp/bayleaf/node (bundles Z3 in-process), or set Z3_PATH.",
    }
  }
  const ver = getZ3Version(bin)
  return { name: "Z3 SMT solver", status: "pass", detail: `${ver} (${bin})` }
}

const checkBayleaf = async (): Promise<DoctorCheck> => {
  const envBayleaf = process.env.BAYLEAF_PATH?.trim()
  if (!envBayleaf) {
    const node = await probeBayleafNodeStatus()
    if (node.available) {
      return { name: "Bayleaf verifier", status: "pass", detail: `v${node.bayleafVersion ?? "bundled"} (in-process @ontoapp/bayleaf/node — statically bundles Z3)` }
    }
  }
  const bin = findBayleafBinary()
  if (bin !== undefined) {
    const note = bin.endsWith(".mjs") ? "bundled @ontoapp/bayleaf CLI (statically bundles Z3)" : "statically bundles Z3"
    return { name: "Bayleaf verifier", status: "pass", detail: `${getBayleafVersion(bin)} (${bin}; ${note})` }
  }
  const wasm = await loadBayleafWasm()
  if (wasm !== undefined) {
    const ver = wasm.version()
    const hasZ3 = findZ3Binary() !== undefined
    return {
      name: "Bayleaf verifier",
      status: hasZ3 ? "pass" : "warn",
      detail: `@ontoapp/bayleaf WASM (v${ver}) — fast-path prover built in${hasZ3 ? " + z3" : "; native addon not cached yet"}`,
      ...(hasZ3
        ? {}
        : { hint: "Unset BAYLEAF_MODE=wasm to use the in-process @ontoapp/bayleaf/node addon (auto-downloads SHA-256-verified binary with bundled Z3), or set Z3_PATH." }),
    }
  }
  return { name: "Bayleaf verifier", status: "warn", detail: "Not installed", hint: "Install @ontoapp/bayleaf or set BAYLEAF_PATH for `screenproof prove`." }
}

const checkTypeScript = async (): Promise<DoctorCheck> => {
  const name = "TypeScript and JavaScript compiler"
  try {
    const { compilerVersion } = await import("../lang/ts")
    return { name, status: "pass", detail: await compilerVersion() }
  } catch (error: unknown) {
    const reason = error instanceof Error ? error.message : String(error)
    return {
      name,
      status: "fail",
      detail: `The native compiler did not start: ${reason}`,
      hint: "Reinstall @ontoapp/screenproof without omitting optional dependencies. They contain the compiler binary for this platform.",
    }
  }
}

const checkBrowsers = (): DoctorCheck => {
  const blood = findBloodBrowserBinary()
  const chromium = findChromiumBinary()
  const found = [...(blood !== undefined ? [`blood-browser (${blood})`] : []), ...(chromium !== undefined ? [`Chromium (${chromium})`] : [])]
  if (found.length > 0) return { name: "Browser oracle", status: "pass", detail: found.join(", ") }
  return {
    name: "Browser oracle",
    status: "warn",
    detail: "Neither Chromium nor blood-browser found",
    hint: "Set CHROME_PATH or install Chromium / blood-browser for `screenproof crawl`.",
  }
}

const checkConfig = async (cli: ParsedCli): Promise<DoctorCheck> => {
  const cwd = resolve(cli.positionals[0] ?? process.cwd())
  try {
    const loaded = await loadScreenproofConfig(cwd, {
      ...(cli.config !== undefined ? { configPath: resolve(cli.config) } : {}),
      noConfig: cli.noConfig,
    })
    if (loaded.path === undefined) {
      return { name: "Configuration", status: "pass", detail: "No local config (using recommended defaults)" }
    }
    const rel = relative(cwd, loaded.path) || loaded.path
    if (loaded.warnings.length > 0) {
      return {
        name: "Configuration",
        status: "warn",
        detail: `${rel}: ${loaded.warnings.join("; ")}`,
        hint: "Review unknown keys or deprecated options in screenproof.config.*.",
      }
    }
    return { name: "Configuration", status: "pass", detail: `Valid (${rel})` }
  } catch (err: unknown) {
    return {
      name: "Configuration",
      status: "fail",
      detail: err instanceof Error ? err.message : String(err),
      hint: "Fix screenproof.config.* or run `screenproof init`.",
    }
  }
}

/** Run `screenproof doctor` and print a pass/warn/fail table (or JSON). */
export const runDoctorCommand = async (cli: ParsedCli): Promise<number> => {
  const checks: DoctorCheck[] = [checkRuntime(), await checkZ3(), await checkBayleaf(), await checkTypeScript(), checkBrowsers(), await checkConfig(cli)]
  const hasFail = checks.some((c) => c.status === "fail")
  if (cli.json || cli.agent) {
    process.stdout.write(`${JSON.stringify({ ok: !hasFail, checks }, null, cli.json ? 2 : 0)}\n`)
    return hasFail ? EXIT_FAIL : EXIT_OK
  }
  process.stdout.write("Screenproof doctor:\n")
  for (const c of checks) {
    const badge = c.status === "pass" ? "PASS" : c.status === "warn" ? "WARN" : "FAIL"
    process.stdout.write(`  [${badge}] ${c.name.padEnd(18)} ${c.detail}\n`)
    if (c.hint !== undefined) process.stdout.write(`         ${" ".repeat(18)} hint: ${c.hint}\n`)
  }
  return hasFail ? EXIT_FAIL : EXIT_OK
}

/** Return a cache-key tag for the installed `@ontoapp/bayleaf` WASM package version. */
export const getBayleafWasmTag = (): string => {
  try {
    const pkg = JSON.parse(readFileSync(createRequire(import.meta.url).resolve("@ontoapp/bayleaf/package.json"), "utf8")) as { version?: string }
    return pkg.version ? `bayleaf-wasm-${pkg.version}` : "no-bayleaf"
  } catch {
    return "no-bayleaf"
  }
}

const isRuleOff = (entry: unknown): boolean => entry === "off" || (Array.isArray(entry) && entry[0] === "off")

/** Return true when at least one rule under `prefix` is enabled in `sevMap` and not disabled in `cfgRules`. */
export const hasEnabledDeepPrefix = (prefix: string, cfgRules: Readonly<Record<string, unknown>>, sevMap: ReadonlyMap<string, "off" | "warn" | "error">): boolean => {
  if (isRuleOff(cfgRules["deep/*"]) || isRuleOff(cfgRules["deep"]) || isRuleOff(cfgRules[prefix]) || isRuleOff(cfgRules[`${prefix}/*`])) return false
  for (const [id, sev] of sevMap) if ((id === prefix || id.startsWith(`${prefix}/`)) && sev !== "off") return true
  return false
}

/** Create an `AbortSignal` linked to `caller` with an optional unref'd wall-clock deadline timer. */
export const createDeadlineSignal = (caller: AbortSignal, maxDurationMs: number | undefined) => {
  const controller = new AbortController()
  let timedOut = false
  const onCallerAbort = (): void => controller.abort()
  if (caller.aborted) controller.abort()
  else caller.addEventListener("abort", onCallerAbort, { once: true })
  let timer: ReturnType<typeof setTimeout> | undefined
  if (maxDurationMs !== undefined) {
    timer = setTimeout(() => {
      timedOut = true
      controller.abort()
    }, maxDurationMs)
    if (typeof timer.unref === "function") timer.unref()
  }
  const cleanup = (): void => {
    caller.removeEventListener("abort", onCallerAbort)
    if (timer !== undefined) clearTimeout(timer)
  }
  return { signal: controller.signal, didTimeout: () => timedOut, cleanup }
}

// Strict CLI argument parser, version resolver, help text, flag hints, and exit codes.
import { readFileSync } from "node:fs"
import { fileURLToPath } from "node:url"
import { parseArgs } from "node:util"
import type { PresetName } from "../kernel/types"
import { parseTimeoutFlag } from "../verify/timeouts"
import { VALID_PRESETS } from "./presets-map"
import { SKILL_TOPICS } from "./skill-loader"

declare const __SCREENPROOF_VERSION__: string

export const EXIT_OK = 0
export const EXIT_FAIL = 1
export const EXIT_USAGE = 2
export const EXIT_INCONCLUSIVE = 3
export const EXIT_CANCELLED = 130

type CliProfile = "fast" | "standard" | "strict" | "all"
export type CliEngine = import("../standard/crawl-probe").CrawlEngine
type CliFormat = "pretty" | "compact" | "json" | "sarif" | "github"
type CheckStep = "static" | "formal" | "extract" | "deep" | "smt" | "prove" | "fuzz" | "plugins" | "crawl"

export const KNOWN_COMMANDS = ["check", "prove", "contracts", "guard", "fuzz", "diff", "statechart", "crawl", "doctor", "replay", "rules", "explain", "init", "skill"] as const
const VALID_PROFILES = ["fast", "standard", "strict", "all"] as const
const VALID_ENGINES = ["auto", "blood", "chromium"] as const
const VALID_FORMATS = ["pretty", "compact", "json", "sarif", "github"] as const
const VALID_CHECK_STEPS = ["static", "formal", "extract", "deep", "smt", "prove", "fuzz", "plugins", "crawl"] as const

const FALLBACK_CLI_VERSION = "3.0.0"
const VALID_GUARD_MODES = ["throw", "log"] as const

const NO_STEP_FLAGS: ReadonlyArray<readonly ["no-deep" | "no-smt" | "no-prove" | "no-fuzz" | "no-extract" | "no-plugins", CheckStep]> = [
  ["no-deep", "deep"],
  ["no-smt", "smt"],
  ["no-prove", "prove"],
  ["no-fuzz", "fuzz"],
  ["no-extract", "extract"],
  ["no-plugins", "plugins"],
]

export interface ParsedCli {
  readonly command: string | undefined
  readonly positionals: readonly string[]
  readonly help: boolean
  readonly version: boolean
  readonly config?: string
  readonly noConfig: boolean
  readonly profile: CliProfile
  readonly preset?: PresetName
  readonly format?: CliFormat
  readonly json: boolean
  readonly agent: boolean
  readonly quiet: boolean
  readonly verbose: boolean
  readonly receipt?: string
  readonly html?: string
  readonly strict: boolean
  readonly fix: boolean
  readonly diff: boolean
  readonly dryRun: boolean
  readonly library: boolean
  readonly watch: boolean
  readonly agents: boolean
  readonly ci: boolean
  readonly engine: CliEngine
  readonly strictLayout: boolean
  readonly allowRemoteBlood: boolean
  readonly changed: boolean
  readonly staged: boolean
  readonly rules: readonly string[]
  readonly baseline?: string
  readonly updateBaseline?: string
  readonly maxWarnings?: number
  readonly noCache: boolean
  readonly cacheDir?: string
  readonly maxFiles?: number
  readonly maxDuration?: number
  readonly timeout?: number
  readonly manifest?: string
  readonly jobs?: number
  readonly shard?: string
  readonly coverage?: readonly string[]
  readonly isolateAssertions?: boolean
  readonly runs?: number
  readonly seed?: number
  readonly seeds?: number
  readonly checkMutations: boolean
  readonly outDir?: string
  readonly guardMode?: "throw" | "log"
  readonly twice: boolean
  readonly mermaid: boolean
  readonly since?: string
  readonly statechart?: string
  readonly entry?: string
  readonly machines: readonly string[]
  readonly skip: ReadonlySet<CheckStep>
  readonly crawl?: string
}

let cachedVersion: string | undefined

/** Return the build-injected or `package.json` version, falling back to `FALLBACK_CLI_VERSION` if unreadable. */
export const getCliVersion = (): string => {
  if (typeof __SCREENPROOF_VERSION__ === "string") return __SCREENPROOF_VERSION__
  if (cachedVersion !== undefined) return cachedVersion
  try {
    const pkgUrl = new URL("../../package.json", import.meta.url)
    const parsed = JSON.parse(readFileSync(fileURLToPath(pkgUrl), "utf8")) as { readonly version?: unknown }
    if (typeof parsed.version === "string" && parsed.version.length > 0) {
      cachedVersion = parsed.version
      return cachedVersion
    }
  } catch {
    // Fallback below when running outside the package layout.
  }
  cachedVersion = FALLBACK_CLI_VERSION
  return cachedVersion
}

/** Build the top-level CLI help text with current version. */
export const formatHelp = (): string => `screenproof v${getCliVersion()} — Formal verification for TypeScript, JavaScript, CSS, SCSS/Sass, and Tailwind

Usage:
  screenproof check [PATH] [--crawl <url>] [--skip <step>] [options]
  screenproof [PATH] [options]
  screenproof --crawl <url> [options]

Utilities:
  screenproof doctor [--json] | replay <token> | rules [--profile P] [--preset NAME] | explain <rule-id>
  screenproof init [PATH] [--agents] [--ci] [--library] [--dry-run]
  screenproof skill [${SKILL_TOPICS.join("|")}] [--json]
  screenproof --help | --version

Standalone step aliases:
  screenproof prove [PATH] | guard [PATH] [--out DIR] [--mode throw|log] [--dry-run]
  screenproof contracts <FILE...> | contracts --manifest FILE
  screenproof fuzz <file> [--runs N] [--seed N] [--twice]
  screenproof crawl <url> [--engine auto|blood|chromium] [--strict-layout] [--html FILE]
  screenproof diff <git-ref> [PATH] [--statechart FILE] [--since REF] | statechart [PATH] [--mermaid]

Options:
  --crawl <url>                Also run live browser checks against http(s)://url
  --skip <step>                Skip: ${VALID_CHECK_STEPS.join(" | ")}
  --no-deep / --no-smt / --no-prove / --no-fuzz / --no-extract / --no-plugins
  --config <file>              Path to screenproof.config.{json,jsonc,mjs,ts,mts,cts}
  --no-config                  Ignore local config and use recommended defaults
  --profile <name>             fast | standard | strict | all (default: standard)
  --preset <name>              Filter \`rules\` by preset (${VALID_PRESETS.join("|")})
  --format <name>              pretty | compact | json | sarif | github (default: pretty)
  --json / --agent / -q, --quiet / --verbose
  --changed / --staged / --since <ref>   Scope findings via git diff
  --rule <pattern>             Filter findings by rule ID glob/substring (repeatable)
  --baseline <file> / --update-baseline <file> / --max-warnings <n>
  --no-cache / --cache-dir <dir> / --receipt <file> / --html <file>
  --strict                     Fail on warnings; exit 2 if Chromium missing; exit 3 on inconclusive
  --diff / --dry-run           Preview edits. --diff prints a unified diff
  --fix                        Apply edits and recheck. --dry-run prevents writes
  --library / --watch          Library mode (suppress app-entry rules) / warm watch loop
  --agents / --ci              Emit AGENTS.md snippet / GitHub Actions workflow in init
  --engine <mode>              auto | blood | chromium (default: auto)
  --strict-layout / --allow-remote-blood
  --max-files <n> / --max-duration <ms> / --runs <n> / --seed <n> / --seeds <n> / --twice
  --timeout <ms|Ns>            Per-query solver timeout (default: 40s)
  --check-mutations / --out <dir> / --mode throw|log
  --mermaid / --statechart <file> / --entry <file> / --machine <file>
  -h, --help                   Show this help (or command help)
  -v, --version                Print version

Exit codes:
  0    Pass / verified
  1    Verification or check failure
  2    Usage error, invalid flag/config, or missing Chromium under --strict
  3    Inconclusive solver, timeout, or cap reached under --strict
  130  Cancelled (SIGINT / SIGTERM)
`

const COMMAND_HELP: Readonly<Record<string, string>> = {
  check:
    "Usage: screenproof check [PATH] [--crawl URL] [--skip STEP] [--no-deep|--no-smt|--no-prove|--no-fuzz|--no-extract|--no-plugins]\n  [--profile fast|standard|strict|all] [--format pretty|compact|json|sarif|github] [--changed|--staged|--since REF]\n  [--rule PATTERN] [--baseline FILE] [--update-baseline FILE] [--fix] [--diff] [--dry-run] [--strict] [--max-warnings N]\n  [--quiet] [--verbose] [--no-cache|--cache-dir DIR] [--max-files N] [--max-duration MS] [--timeout MS|Ns] [--runs N] [--seed N] [--twice]\n  [--engine auto|blood|chromium] [--strict-layout] [--allow-remote-blood] [--config FILE|--no-config]\n  [--statechart FILE] [--entry FILE] [--machine FILE] [--receipt FILE] [--html FILE] [--json|--agent]",
  prove:
    "Usage: screenproof prove [PATH] [--max-files N] [--max-duration MS] [--timeout MS|Ns] [--seed N] [--no-cache|--cache-dir DIR]\n  [--format pretty|compact|json|sarif|github] [--strict] [--receipt FILE] [--json|--agent]",
  contracts:
    "Usage: screenproof contracts <FILE...> | screenproof contracts --manifest FILE [FILE...] [--seed N]\n  [--coverage PATH ...] [--jobs N] [--shard INDEX/TOTAL] [--isolate-assertions]\n  [--timeout MS|Ns] [--max-duration MS] [--no-cache|--cache-dir DIR] [--json|--format pretty|json]\n  Every selected file must contain a complete native TypeScript/JavaScript contract proof.",
  guard: "Usage: screenproof guard [PATH] [--out DIR] [--mode throw|log] [--dry-run] [--json]",
  fuzz: "Usage: screenproof fuzz <file> [--runs N] [--seed N] [--twice] [--format ...] [--receipt FILE] [--json|--agent]",
  diff: "Usage: screenproof diff <git-ref> [statechart.json] [--since REF] [--statechart FILE] [--json|--agent]",
  statechart: "Usage: screenproof statechart <file> [--mermaid] [--json|--agent]",
  crawl:
    "Usage: screenproof crawl <http(s)://url> [--engine auto|blood|chromium] [--strict-layout] [--allow-remote-blood]\n  [--statechart FILE] [--html FILE] [--format ...] [--strict] [--receipt FILE] [--json|--agent]",
  doctor: "Usage: screenproof doctor [--config FILE|--no-config] [--json|--agent]",
  replay: "Usage: screenproof replay <token> [--json|--agent]",
  rules: `Usage: screenproof rules [--profile fast|standard|strict|all] [--preset ${VALID_PRESETS.join("|")}] [--json|--agent]`,
  explain: "Usage: screenproof explain <rule-id> [--json|--agent]",
  init: "Usage: screenproof init [PATH] [--agents] [--ci] [--library] [--dry-run] [--json|--agent]",
  skill: `Usage: screenproof skill [${SKILL_TOPICS.join("|")}] [--json|--agent]`,
}

/** Format help text for a specific subcommand, falling back to full CLI help. */
export const formatCommandHelp = (command: string | undefined): string =>
  command !== undefined && Object.hasOwn(COMMAND_HELP, command) ? `screenproof v${getCliVersion()} — ${command}\n\n${COMMAND_HELP[command]}\n` : formatHelp()

const OPTIONS_SPEC = {
  help: { type: "boolean", short: "h" },
  version: { type: "boolean", short: "v" },
  config: { type: "string" },
  "no-config": { type: "boolean" },
  profile: { type: "string" },
  preset: { type: "string" },
  format: { type: "string" },
  json: { type: "boolean" },
  agent: { type: "boolean" },
  quiet: { type: "boolean", short: "q" },
  verbose: { type: "boolean" },
  receipt: { type: "string" },
  html: { type: "string" },
  strict: { type: "boolean" },
  fix: { type: "boolean" },
  diff: { type: "boolean" },
  "dry-run": { type: "boolean" },
  library: { type: "boolean" },
  watch: { type: "boolean" },
  agents: { type: "boolean" },
  ci: { type: "boolean" },
  engine: { type: "string" },
  "strict-layout": { type: "boolean" },
  "allow-remote-blood": { type: "boolean" },
  changed: { type: "boolean" },
  staged: { type: "boolean" },
  rule: { type: "string", multiple: true },
  baseline: { type: "string" },
  "update-baseline": { type: "string" },
  "max-warnings": { type: "string" },
  "no-cache": { type: "boolean" },
  "cache-dir": { type: "string" },
  "max-files": { type: "string" },
  "max-duration": { type: "string" },
  timeout: { type: "string" },
  manifest: { type: "string" },
  jobs: { type: "string" },
  shard: { type: "string" },
  coverage: { type: "string", multiple: true },
  "isolate-assertions": { type: "boolean" },
  runs: { type: "string" },
  seed: { type: "string" },
  seeds: { type: "string" },
  "check-mutations": { type: "boolean" },
  out: { type: "string" },
  mode: { type: "string" },
  twice: { type: "boolean" },
  mermaid: { type: "boolean" },
  since: { type: "string" },
  statechart: { type: "string" },
  entry: { type: "string" },
  machine: { type: "string", multiple: true },
  skip: { type: "string", multiple: true },
  crawl: { type: "string" },
  "no-deep": { type: "boolean" },
  "no-smt": { type: "boolean" },
  "no-prove": { type: "boolean" },
  "no-fuzz": { type: "boolean" },
  "no-extract": { type: "boolean" },
  "no-plugins": { type: "boolean" },
} as const

const ALL_LONG_FLAGS = Object.keys(OPTIONS_SPEC).map((k) => `--${k}`)
const VALID_STEP_SET: ReadonlySet<string> = new Set(VALID_CHECK_STEPS)
const CONTRACTS_FLAGS = ["manifest", "jobs", "shard", "coverage", "isolate-assertions"] as const
const CONTRACTS_ALLOWED_FLAGS = new Set<string>([...CONTRACTS_FLAGS, "seed", "help", "version", "format", "json", "timeout", "max-duration", "cache-dir", "no-cache"])

const levenshtein = (a: string, b: string): number => {
  const prev = Array.from({ length: b.length + 1 }, (_, j) => j)
  const curr = new Array<number>(b.length + 1)
  for (let i = 1; i <= a.length; i += 1) {
    curr[0] = i
    for (let j = 1; j <= b.length; j += 1) {
      curr[j] = Math.min((prev[j] ?? 0) + 1, (curr[j - 1] ?? 0) + 1, (prev[j - 1] ?? 0) + (a[i - 1] === b[j - 1] ? 0 : 1))
    }
    for (let j = 0; j <= b.length; j += 1) prev[j] = curr[j] ?? 0
  }
  return prev[b.length] ?? a.length
}

const suggestFlag = (bad: string): string | undefined => {
  let best: string | undefined
  let bestDist = 4
  for (const candidate of ALL_LONG_FLAGS) {
    const d = levenshtein(bad, candidate)
    if (d < bestDist) {
      bestDist = d
      best = candidate
    }
  }
  return best
}

const assertOneOf = <T extends string>(raw: string, allowed: readonly T[], flag: string): T => {
  const match = allowed.find((item) => item === raw)
  if (match === undefined) throw new Error(`Invalid ${flag} "${raw}". Expected one of: ${allowed.join(", ")}.`)
  return match
}

const isValidCrawlUrl = (raw: string): boolean => {
  try {
    const u = new URL(raw)
    return (u.protocol === "http:" || u.protocol === "https:") && u.hostname.length > 0
  } catch {
    return false
  }
}

const parseIntMin = (raw: string | undefined, flag: string, min: number): number | undefined => {
  if (raw === undefined) return undefined
  if (!/^\d+$/.test(raw)) throw new Error(`Invalid value "${raw}" for ${flag}: expected an integer >= ${min}.`)
  const n = Number(raw)
  if (!Number.isSafeInteger(n) || n < min) throw new Error(`Invalid value "${raw}" for ${flag}: must be >= ${min}.`)
  return n
}

const parseSkipSteps = (values: ReturnType<typeof parseArgs<{ options: typeof OPTIONS_SPEC; allowPositionals: true; strict: true }>>["values"]): ReadonlySet<CheckStep> => {
  const skip = new Set<CheckStep>()
  for (const rawEntry of values.skip ?? []) {
    for (const part of rawEntry.split(",")) {
      const step = part.trim()
      if (!VALID_STEP_SET.has(step)) {
        throw new Error(`Invalid --skip step "${step}". Expected one of: ${VALID_CHECK_STEPS.join(", ")}.`)
      }
      skip.add(step as CheckStep)
    }
  }
  for (const [flag, step] of NO_STEP_FLAGS) {
    if (values[flag] === true) skip.add(step)
  }
  return skip
}

/** Parse and strictly validate CLI arguments. Throws friendly errors with closest-flag hints. */
export const parseCliArgs = (argv: readonly string[]): ParsedCli => {
  let parsed: ReturnType<typeof parseArgs<{ options: typeof OPTIONS_SPEC; allowPositionals: true; strict: true }>>
  try {
    parsed = parseArgs({ args: [...argv], allowPositionals: true, strict: true, options: OPTIONS_SPEC })
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err)
    const unknownMatch = /Unknown option '(--?[A-Za-z0-9-]+)'/.exec(msg)
    const bad = unknownMatch?.[1]
    if (bad !== undefined) {
      const hint = suggestFlag(bad)
      throw new Error(hint !== undefined ? `Unknown flag "${bad}". Did you mean "${hint}"?` : `Unknown flag "${bad}". Run \`screenproof --help\` for valid options.`)
    }
    throw new Error(msg)
  }

  const v = parsed.values
  const [command, ...rest] = parsed.positionals
  if (command === "contracts") {
    const invalid = Object.keys(v).find((flag) => !CONTRACTS_ALLOWED_FLAGS.has(flag))
    if (invalid !== undefined) throw new Error(`The contracts command does not accept --${invalid}. See screenproof contracts --help.`)
  } else {
    const invalid = CONTRACTS_FLAGS.find((flag) => v[flag] !== undefined)
    if (invalid !== undefined) throw new Error(`--${invalid} requires the contracts command.`)
  }
  const profile = assertOneOf(v.profile ?? "standard", VALID_PROFILES, "--profile")
  const preset = v.preset !== undefined ? assertOneOf(v.preset, VALID_PRESETS, "--preset") : undefined
  const engine = assertOneOf(v.engine ?? "auto", VALID_ENGINES, "--engine")
  const format = v.format !== undefined ? assertOneOf(v.format, VALID_FORMATS, "--format") : undefined
  if (v.crawl !== undefined && !isValidCrawlUrl(v.crawl)) {
    throw new Error(`Invalid --crawl URL "${v.crawl}". Expected an http:// or https:// URL with a hostname.`)
  }

  const skip = parseSkipSteps(v)
  const maxFiles = parseIntMin(v["max-files"], "--max-files", 1)
  const maxDuration = parseIntMin(v["max-duration"], "--max-duration", 1)
  const timeout = v.timeout !== undefined ? parseTimeoutFlag(v.timeout) : undefined
  if (v.timeout !== undefined && timeout === undefined) {
    throw new Error(`Invalid value "${v.timeout}" for --timeout: expected positive integer ms (e.g. 45000, 30000ms) or seconds (e.g. 45s).`)
  }
  const maxWarnings = parseIntMin(v["max-warnings"], "--max-warnings", 0)
  const runs = parseIntMin(v.runs, "--runs", 1)
  const seed = parseIntMin(v.seed, "--seed", 0)
  if (command === "contracts" && seed !== undefined && seed > 0xffffffff) throw new Error("--seed must be an unsigned 32-bit integer.")
  const seeds = parseIntMin(v.seeds, "--seeds", 1)
  const jobs = parseIntMin(v.jobs, "--jobs", 1)
  const guardMode = v.mode !== undefined ? assertOneOf(v.mode, VALID_GUARD_MODES, "--mode") : undefined

  return {
    command,
    positionals: rest,
    help: v.help === true,
    version: v.version === true,
    ...(v.config !== undefined ? { config: v.config } : {}),
    noConfig: v["no-config"] === true,
    profile,
    ...(preset !== undefined ? { preset } : {}),
    ...(format !== undefined ? { format } : {}),
    json: v.json === true,
    agent: v.agent === true,
    quiet: v.quiet === true,
    verbose: v.verbose === true,
    ...(v.receipt !== undefined ? { receipt: v.receipt } : {}),
    ...(v.html !== undefined ? { html: v.html } : {}),
    strict: v.strict === true,
    fix: v.fix === true || (command === "check" && (v.diff === true || v["dry-run"] === true)),
    diff: v.diff === true,
    dryRun: v["dry-run"] === true || (command === "check" && v.diff === true && !v.fix),
    library: v.library === true,
    watch: v.watch === true,
    agents: v.agents === true,
    ci: v.ci === true,
    engine,
    strictLayout: v["strict-layout"] === true,
    allowRemoteBlood: v["allow-remote-blood"] === true,
    changed: v.changed === true,
    staged: v.staged === true,
    rules: v.rule ?? [],
    ...(v.baseline !== undefined ? { baseline: v.baseline } : {}),
    ...(v["update-baseline"] !== undefined ? { updateBaseline: v["update-baseline"] } : {}),
    ...(maxWarnings !== undefined ? { maxWarnings } : {}),
    noCache: v["no-cache"] === true,
    ...(v["cache-dir"] !== undefined ? { cacheDir: v["cache-dir"] } : {}),
    ...(maxFiles !== undefined ? { maxFiles } : {}),
    ...(maxDuration !== undefined ? { maxDuration } : {}),
    ...(timeout !== undefined ? { timeout } : {}),
    ...(v.manifest !== undefined ? { manifest: v.manifest } : {}),
    ...(jobs !== undefined ? { jobs } : {}),
    ...(v.shard !== undefined ? { shard: v.shard } : {}),
    ...(v.coverage !== undefined ? { coverage: v.coverage } : {}),
    ...(v["isolate-assertions"] !== undefined ? { isolateAssertions: v["isolate-assertions"] } : {}),
    ...(runs !== undefined ? { runs } : {}),
    ...(seed !== undefined ? { seed } : {}),
    ...(seeds !== undefined ? { seeds } : {}),
    checkMutations: v["check-mutations"] === true,
    ...(v.out !== undefined ? { outDir: v.out } : {}),
    ...(guardMode !== undefined ? { guardMode } : {}),
    twice: v.twice === true,
    mermaid: v.mermaid === true,
    ...(v.since !== undefined ? { since: v.since } : {}),
    ...(v.statechart !== undefined ? { statechart: v.statechart } : {}),
    ...(v.entry !== undefined ? { entry: v.entry } : {}),
    machines: v.machine ?? [],
    skip,
    ...(v.crawl !== undefined ? { crawl: v.crawl } : {}),
  }
}

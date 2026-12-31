// lemmascript-exempt(io-adapter): Strict CLI argument parser, version resolver, help text, flag hints, and exit codes.
import { readFileSync } from "node:fs"
import { fileURLToPath } from "node:url"
import { parseArgs } from "node:util"

declare const __SCREENPROOF_VERSION__: string

export const EXIT_OK = 0
export const EXIT_FAIL = 1
export const EXIT_USAGE = 2
export const EXIT_INCONCLUSIVE = 3
export const EXIT_CANCELLED = 130

type CliProfile = "fast" | "standard" | "strict" | "all"
export type CliEngine = "auto" | "blood" | "chromium"
type CliFormat = "pretty" | "compact" | "json" | "sarif" | "github"
type CheckStep = "static" | "formal" | "extract" | "deep" | "smt" | "prove" | "fuzz" | "plugins" | "crawl"

export const KNOWN_COMMANDS = ["check", "prove", "fuzz", "diff", "statechart", "crawl", "doctor", "replay", "rules", "explain", "init", "skill"] as const
const VALID_PROFILES = ["fast", "standard", "strict", "all"] as const
const VALID_ENGINES = ["auto", "blood", "chromium"] as const
const VALID_FORMATS = ["pretty", "compact", "json", "sarif", "github"] as const
const VALID_CHECK_STEPS = ["static", "formal", "extract", "deep", "smt", "prove", "fuzz", "plugins", "crawl"] as const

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
  readonly format?: CliFormat
  readonly json: boolean
  readonly agent: boolean
  readonly quiet: boolean
  readonly verbose: boolean
  readonly receipt?: string
  readonly html?: string
  readonly strict: boolean
  readonly fix: boolean
  readonly dryRun: boolean
  readonly unsafeFixes: boolean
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
  readonly runs?: number
  readonly seed?: number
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

/** Return the build-injected or `package.json` version, falling back to `"1.2.0"` if unreadable. */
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
  cachedVersion = "1.2.0"
  return cachedVersion
}

/** Build the top-level CLI help text with current version. */
export const formatHelp = (): string => `screenproof v${getCliVersion()} — Formal verification for TypeScript UIs

Usage:
  screenproof check [PATH] [--crawl <url>] [--skip <step>] [options]
  screenproof [PATH] [options]
  screenproof --crawl <url> [options]

Utilities:
  screenproof doctor [--json]
  screenproof replay <token> [--json | --agent]
  screenproof rules [--profile fast|standard|strict|all] [--json | --agent]
  screenproof explain <rule-id> [--json | --agent]
  screenproof init [PATH] [--dry-run]
  screenproof skill [react|expo|effect|exact|pillars|browser|prove|ci] [--json]
  screenproof --help | --version

Standalone step aliases:
  screenproof prove [PATH] [options]
  screenproof fuzz <file> [--runs N] [--seed N] [--twice] [options]
  screenproof crawl <url> [--engine auto|blood|chromium] [--strict-layout] [--html FILE] [options]
  screenproof diff <git-ref> [PATH] [--statechart FILE] [--since REF] [options]
  screenproof statechart [PATH] [--mermaid] [options]

Options:
  --crawl <url>                Also run live browser verification against http(s)://url
  --skip <step>                Skip step(s), comma-separated or repeatable:
                               ${VALID_CHECK_STEPS.join(" | ")}
  --no-deep                    Shorthand for --skip deep
  --no-smt                     Shorthand for --skip smt (disables deep and prove)
  --no-prove                   Shorthand for --skip prove
  --no-fuzz                    Shorthand for --skip fuzz
  --no-extract                 Shorthand for --skip extract
  --no-plugins                 Shorthand for --skip plugins
  --config <file>              Path to screenproof.config.{json,mjs,ts}
  --no-config                  Ignore local config and use recommended defaults
  --profile <name>             fast | standard | strict | all (default: standard)
  --format <name>              pretty | compact | json | sarif | github (default: pretty)
  --json                       Emit machine-readable JSON output (alias for --format json)
  --agent                      Emit compact structured agent output
  -q, --quiet                  Show errors only
  --verbose                    List all proved claims in pretty output
  --changed                    Check only files modified relative to HEAD
  --staged                     Check only staged files in git index
  --rule <pattern>             Filter findings by rule ID glob/substring (repeatable)
  --baseline <file>            Suppress findings matching fingerprints in baseline JSON
  --update-baseline <file>     Write current findings to baseline JSON
  --max-warnings <n>           Exit 1 if warning count exceeds <n>
  --no-cache                   Disable persistent VC disk cache
  --cache-dir <dir>            Override VC cache directory
  --receipt <file>             Write VerificationReceipt (.md or .json)
  --html <file>                Write self-contained HTML replay report
  --strict                     Fail on warnings; exit 2 if Chromium missing; exit 3 on inconclusive/caps
  --fix                        Apply safe auto-fixes when available
  --dry-run                    Preview changes without modifying files
  --unsafe-fixes               Allow unsafe auto-fixes with --fix
  --engine <mode>              auto | blood | chromium (default: auto)
  --strict-layout              Require Chromium Blink layout parity
  --allow-remote-blood         Allow non-loopback blood-browser CDP endpoint
  --max-files <n>              Cap scanned source files
  --max-duration <ms>          Cap wall-clock run duration in milliseconds
  --runs <n>                   Number of fuzz runs (default: 200 in check, 1000 in fuzz)
  --seed <n>                   Deterministic PRNG seed (default: 1337)
  --twice                      Execute twice and verify deterministic reproducibility
  --mermaid                    Export statechart as Mermaid diagram
  --since <ref>                Baseline git ref for diff scoping
  --statechart <file>          Statechart JSON file for check/diff/crawl
  --entry <file>               Entry HTML/JSX file for JSX audit
  --machine <file>             Explicit UI machine file (repeatable)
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
    "Usage: screenproof check [PATH] [--crawl URL] [--skip STEP] [--no-deep|--no-smt|--no-prove|--no-fuzz|--no-extract|--no-plugins]\n  [--profile fast|standard|strict|all] [--format pretty|compact|json|sarif|github] [--changed|--staged|--since REF]\n  [--rule PATTERN] [--baseline FILE] [--update-baseline FILE] [--fix [--dry-run]] [--strict] [--max-warnings N]\n  [--quiet] [--verbose] [--no-cache|--cache-dir DIR] [--max-files N] [--max-duration MS] [--runs N] [--seed N] [--twice]\n  [--engine auto|blood|chromium] [--strict-layout] [--allow-remote-blood] [--config FILE|--no-config]\n  [--statechart FILE] [--entry FILE] [--machine FILE] [--receipt FILE] [--html FILE] [--json|--agent]",
  prove:
    "Usage: screenproof prove [PATH] [--max-files N] [--max-duration MS] [--seed N] [--no-cache|--cache-dir DIR]\n  [--format pretty|compact|json|sarif|github] [--strict] [--receipt FILE] [--json|--agent]",
  fuzz: "Usage: screenproof fuzz <file> [--runs N] [--seed N] [--twice] [--format ...] [--receipt FILE] [--json|--agent]",
  diff: "Usage: screenproof diff <git-ref> [statechart.json] [--since REF] [--statechart FILE] [--json|--agent]",
  statechart: "Usage: screenproof statechart <file> [--mermaid] [--json|--agent]",
  crawl:
    "Usage: screenproof crawl <http(s)://url> [--engine auto|blood|chromium] [--strict-layout] [--allow-remote-blood]\n  [--statechart FILE] [--html FILE] [--format ...] [--strict] [--receipt FILE] [--json|--agent]",
  doctor: "Usage: screenproof doctor [--config FILE|--no-config] [--json|--agent]",
  replay: "Usage: screenproof replay <token> [--json|--agent]",
  rules: "Usage: screenproof rules [--profile fast|standard|strict|all] [--json|--agent]",
  explain: "Usage: screenproof explain <rule-id> [--json|--agent]",
  init: "Usage: screenproof init [PATH] [--dry-run] [--json|--agent]",
  skill: "Usage: screenproof skill [react|expo|effect|exact|pillars|browser|prove|ci] [--json|--agent]",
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
  format: { type: "string" },
  json: { type: "boolean" },
  agent: { type: "boolean" },
  quiet: { type: "boolean", short: "q" },
  verbose: { type: "boolean" },
  receipt: { type: "string" },
  html: { type: "string" },
  strict: { type: "boolean" },
  fix: { type: "boolean" },
  "dry-run": { type: "boolean" },
  "unsafe-fixes": { type: "boolean" },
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
  runs: { type: "string" },
  seed: { type: "string" },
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

const parseIntMin = (raw: string | undefined, flag: string, min: number): number | undefined => {
  if (raw === undefined) return undefined
  if (!/^\d+$/.test(raw)) throw new Error(`Invalid value "${raw}" for ${flag}: expected an integer >= ${min}.`)
  const n = Number(raw)
  if (!Number.isSafeInteger(n) || n < min) throw new Error(`Invalid value "${raw}" for ${flag}: must be >= ${min}.`)
  return n
}

const parseSignedInt = (raw: string | undefined, flag: string): number | undefined => {
  if (raw === undefined) return undefined
  if (!/^-?\d+$/.test(raw)) throw new Error(`Invalid value "${raw}" for ${flag}: expected an integer.`)
  const n = Number(raw)
  if (!Number.isSafeInteger(n)) throw new Error(`Invalid value "${raw}" for ${flag}: out of safe integer range.`)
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
    if (unknownMatch !== null) {
      const bad = unknownMatch[1]!
      const hint = suggestFlag(bad)
      throw new Error(hint !== undefined ? `Unknown flag "${bad}". Did you mean "${hint}"?` : `Unknown flag "${bad}". Run \`screenproof --help\` for valid options.`)
    }
    throw new Error(msg)
  }

  const v = parsed.values
  const profileRaw = v.profile ?? "standard"
  if (!(VALID_PROFILES as readonly string[]).includes(profileRaw)) throw new Error(`Invalid --profile "${profileRaw}". Expected one of: ${VALID_PROFILES.join(", ")}.`)
  const engineRaw = v.engine ?? "auto"
  if (!(VALID_ENGINES as readonly string[]).includes(engineRaw)) throw new Error(`Invalid --engine "${engineRaw}". Expected one of: ${VALID_ENGINES.join(", ")}.`)
  if (v.format !== undefined && !(VALID_FORMATS as readonly string[]).includes(v.format))
    throw new Error(`Invalid --format "${v.format}". Expected one of: ${VALID_FORMATS.join(", ")}.`)
  if (v.crawl !== undefined) {
    let okUrl = false
    try {
      const u = new URL(v.crawl)
      okUrl = (u.protocol === "http:" || u.protocol === "https:") && u.hostname.length > 0
    } catch {
      okUrl = false
    }
    if (!okUrl) throw new Error(`Invalid --crawl URL "${v.crawl}". Expected an http:// or https:// URL with a hostname.`)
  }

  const skip = parseSkipSteps(v)
  const maxFiles = parseIntMin(v["max-files"], "--max-files", 1)
  const maxDuration = parseIntMin(v["max-duration"], "--max-duration", 1)
  const maxWarnings = parseIntMin(v["max-warnings"], "--max-warnings", 0)
  const runs = parseIntMin(v.runs, "--runs", 1)
  const seed = parseSignedInt(v.seed, "--seed")
  const [command, ...rest] = parsed.positionals

  return {
    command,
    positionals: rest,
    help: v.help === true,
    version: v.version === true,
    ...(v.config !== undefined ? { config: v.config } : {}),
    noConfig: v["no-config"] === true,
    profile: profileRaw as CliProfile,
    ...(v.format !== undefined ? { format: v.format as CliFormat } : {}),
    json: v.json === true,
    agent: v.agent === true,
    quiet: v.quiet === true,
    verbose: v.verbose === true,
    ...(v.receipt !== undefined ? { receipt: v.receipt } : {}),
    ...(v.html !== undefined ? { html: v.html } : {}),
    strict: v.strict === true,
    fix: v.fix === true,
    dryRun: v["dry-run"] === true,
    unsafeFixes: v["unsafe-fixes"] === true,
    engine: engineRaw as CliEngine,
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
    ...(runs !== undefined ? { runs } : {}),
    ...(seed !== undefined ? { seed } : {}),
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

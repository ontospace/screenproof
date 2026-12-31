// lemmascript-exempt(io-adapter): Strict CLI argument parser, dynamic version resolver, per-command help, Levenshtein flag hints, and exit codes.
import { readFileSync } from "node:fs"
import { fileURLToPath } from "node:url"
import { parseArgs } from "node:util"

declare const __SCREENPROOF_VERSION__: string

export const EXIT_OK = 0
export const EXIT_FAIL = 1
export const EXIT_USAGE = 2
export const EXIT_INCONCLUSIVE = 3
export const EXIT_CANCELLED = 130

export type CliProfile = "fast" | "standard" | "strict" | "all"
export type CliEngine = "auto" | "blood" | "chromium"
export type CliFormat = "pretty" | "compact" | "json" | "sarif" | "github"

export const VALID_PROFILES = ["fast", "standard", "strict", "all"] as const
export const VALID_ENGINES = ["auto", "blood", "chromium"] as const
export const VALID_FORMATS = ["pretty", "compact", "json", "sarif", "github"] as const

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
  screenproof check [PATH] [options]
  screenproof prove [PATH] [options]
  screenproof fuzz [PATH] [--runs N] [--seed N] [--twice] [options]
  screenproof diff <git-ref> [PATH] [--statechart FILE] [--since REF] [options]
  screenproof statechart [PATH] [--mermaid] [options]
  screenproof crawl <url> [--engine auto|blood|chromium] [--strict-layout] [--html FILE] [options]
  screenproof doctor [--json]
  screenproof replay <token> [--json | --agent]
  screenproof rules [--profile fast|standard|strict|all] [--json | --agent]
  screenproof explain <rule-id> [--json | --agent]
  screenproof init [PATH] [--dry-run]
  screenproof skill [react|expo|effect|exact|pillars|browser|prove|ci] [--json]
  screenproof --help | --version

Options:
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
  --runs <n>                   Number of fuzz runs (default: 1000)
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
    "Usage: screenproof check [PATH] [--profile fast|standard|strict|all] [--format pretty|compact|json|sarif|github]\n  [--changed | --staged | --since REF] [--rule PATTERN] [--baseline FILE] [--update-baseline FILE]\n  [--fix [--dry-run]] [--strict] [--max-warnings N] [--quiet] [--verbose] [--no-cache | --cache-dir DIR]\n  [--max-files N] [--max-duration MS] [--config FILE | --no-config] [--statechart FILE] [--entry FILE]\n  [--machine FILE] [--receipt FILE] [--html FILE] [--json | --agent]",
  prove:
    "Usage: screenproof prove [PATH] [--max-files N] [--max-duration MS] [--seed N] [--no-cache | --cache-dir DIR]\n  [--format pretty|compact|json|sarif|github] [--strict] [--receipt FILE] [--json | --agent]",
  fuzz: "Usage: screenproof fuzz <file> [--runs N] [--seed N] [--twice] [--format ...] [--receipt FILE] [--json | --agent]",
  diff: "Usage: screenproof diff <git-ref> [statechart.json] [--since REF] [--statechart FILE] [--json | --agent]",
  statechart: "Usage: screenproof statechart <file> [--mermaid] [--json | --agent]",
  crawl:
    "Usage: screenproof crawl <http(s)://url> [--engine auto|blood|chromium] [--strict-layout] [--allow-remote-blood]\n  [--statechart FILE] [--html FILE] [--format ...] [--strict] [--receipt FILE] [--json | --agent]",
  doctor: "Usage: screenproof doctor [--config FILE | --no-config] [--json | --agent]",
  replay: "Usage: screenproof replay <token> [--json | --agent]",
  rules: "Usage: screenproof rules [--profile fast|standard|strict|all] [--json | --agent]",
  explain: "Usage: screenproof explain <rule-id> [--json | --agent]",
  init: "Usage: screenproof init [PATH] [--dry-run] [--json | --agent]",
  skill: "Usage: screenproof skill [react|expo|effect|exact|pillars|browser|prove|ci] [--json | --agent]",
}

/** Format help text for a specific subcommand, falling back to full CLI help. */
export const formatCommandHelp = (command: string | undefined): string => {
  if (command !== undefined && Object.hasOwn(COMMAND_HELP, command)) {
    return `screenproof v${getCliVersion()} — ${command}\n\n${COMMAND_HELP[command]}\n`
  }
  return formatHelp()
}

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
} as const

const ALL_LONG_FLAGS = Object.keys(OPTIONS_SPEC).map((k) => `--${k}`)

const levenshtein = (a: string, b: string): number => {
  const m = a.length
  const n = b.length
  const prev = new Array<number>(n + 1)
  const curr = new Array<number>(n + 1)
  for (let j = 0; j <= n; j += 1) prev[j] = j
  for (let i = 1; i <= m; i += 1) {
    curr[0] = i
    for (let j = 1; j <= n; j += 1) {
      const cost = a[i - 1] === b[j - 1] ? 0 : 1
      curr[j] = Math.min((prev[j] ?? 0) + 1, (curr[j - 1] ?? 0) + 1, (prev[j - 1] ?? 0) + cost)
    }
    for (let j = 0; j <= n; j += 1) prev[j] = curr[j] ?? 0
  }
  return prev[n] ?? m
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

  const profileRaw = parsed.values.profile ?? "standard"
  if (!(VALID_PROFILES as readonly string[]).includes(profileRaw)) {
    throw new Error(`Invalid --profile "${profileRaw}". Expected one of: ${VALID_PROFILES.join(", ")}.`)
  }
  const engineRaw = parsed.values.engine ?? "auto"
  if (!(VALID_ENGINES as readonly string[]).includes(engineRaw)) {
    throw new Error(`Invalid --engine "${engineRaw}". Expected one of: ${VALID_ENGINES.join(", ")}.`)
  }
  const formatRaw = parsed.values.format
  if (formatRaw !== undefined && !(VALID_FORMATS as readonly string[]).includes(formatRaw)) {
    throw new Error(`Invalid --format "${formatRaw}". Expected one of: ${VALID_FORMATS.join(", ")}.`)
  }

  const maxFiles = parseIntMin(parsed.values["max-files"], "--max-files", 1)
  const maxDuration = parseIntMin(parsed.values["max-duration"], "--max-duration", 1)
  const maxWarnings = parseIntMin(parsed.values["max-warnings"], "--max-warnings", 0)
  const runs = parseIntMin(parsed.values.runs, "--runs", 1)
  const seed = parseSignedInt(parsed.values.seed, "--seed")
  const [command, ...rest] = parsed.positionals

  return {
    command,
    positionals: rest,
    help: parsed.values.help === true,
    version: parsed.values.version === true,
    ...(parsed.values.config !== undefined ? { config: parsed.values.config } : {}),
    noConfig: parsed.values["no-config"] === true,
    profile: profileRaw as CliProfile,
    ...(formatRaw !== undefined ? { format: formatRaw as CliFormat } : {}),
    json: parsed.values.json === true,
    agent: parsed.values.agent === true,
    quiet: parsed.values.quiet === true,
    verbose: parsed.values.verbose === true,
    ...(parsed.values.receipt !== undefined ? { receipt: parsed.values.receipt } : {}),
    ...(parsed.values.html !== undefined ? { html: parsed.values.html } : {}),
    strict: parsed.values.strict === true,
    fix: parsed.values.fix === true,
    dryRun: parsed.values["dry-run"] === true,
    unsafeFixes: parsed.values["unsafe-fixes"] === true,
    engine: engineRaw as CliEngine,
    strictLayout: parsed.values["strict-layout"] === true,
    allowRemoteBlood: parsed.values["allow-remote-blood"] === true,
    changed: parsed.values.changed === true,
    staged: parsed.values.staged === true,
    rules: parsed.values.rule ?? [],
    ...(parsed.values.baseline !== undefined ? { baseline: parsed.values.baseline } : {}),
    ...(parsed.values["update-baseline"] !== undefined ? { updateBaseline: parsed.values["update-baseline"] } : {}),
    ...(maxWarnings !== undefined ? { maxWarnings } : {}),
    noCache: parsed.values["no-cache"] === true,
    ...(parsed.values["cache-dir"] !== undefined ? { cacheDir: parsed.values["cache-dir"] } : {}),
    ...(maxFiles !== undefined ? { maxFiles } : {}),
    ...(maxDuration !== undefined ? { maxDuration } : {}),
    ...(runs !== undefined ? { runs } : {}),
    ...(seed !== undefined ? { seed } : {}),
    twice: parsed.values.twice === true,
    mermaid: parsed.values.mermaid === true,
    ...(parsed.values.since !== undefined ? { since: parsed.values.since } : {}),
    ...(parsed.values.statechart !== undefined ? { statechart: parsed.values.statechart } : {}),
    ...(parsed.values.entry !== undefined ? { entry: parsed.values.entry } : {}),
    machines: parsed.values.machine ?? [],
  }
}

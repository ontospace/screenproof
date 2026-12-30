// lemmascript-exempt(io-adapter): Strict CLI argument parser, version resolver, help output, and exit code constants.
import { parseArgs } from "node:util"

declare const __SCREENPROOF_VERSION__: string

export const EXIT_OK = 0
export const EXIT_FAIL = 1
export const EXIT_USAGE = 2
export const EXIT_INCONCLUSIVE = 3
export const EXIT_CANCELLED = 130

export type CliProfile = "fast" | "standard" | "strict" | "all"
export type CliEngine = "auto" | "blood" | "chromium"

export const VALID_PROFILES = ["fast", "standard", "strict", "all"] as const
export const VALID_ENGINES = ["auto", "blood", "chromium"] as const

export interface ParsedCli {
  readonly command: string | undefined
  readonly positionals: readonly string[]
  readonly help: boolean
  readonly version: boolean
  readonly config?: string
  readonly noConfig: boolean
  readonly profile: CliProfile
  readonly json: boolean
  readonly agent: boolean
  readonly receipt?: string
  readonly html?: string
  readonly strict: boolean
  readonly fix: boolean
  readonly dryRun: boolean
  readonly unsafeFixes: boolean
  readonly engine: CliEngine
  readonly strictLayout: boolean
  readonly allowRemoteBlood: boolean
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

/** Return the build-injected package version, falling back to `"1.0.0"` in unbundled source runs. */
export const getCliVersion = (): string => (typeof __SCREENPROOF_VERSION__ === "string" ? __SCREENPROOF_VERSION__ : "1.0.0")

/** Build the CLI help text with current version. */
export const formatHelp = (): string => `screenproof v${getCliVersion()} — Formal verification for TypeScript UIs

Usage:
  screenproof check [PATH] [options]
  screenproof prove [PATH] [options]
  screenproof fuzz [PATH] [--runs N] [--seed N] [--twice] [options]
  screenproof diff <git-ref> [PATH] [--statechart FILE] [--since REF] [options]
  screenproof statechart [PATH] [--mermaid] [options]
  screenproof crawl <url> [--engine auto|blood|chromium] [--strict-layout] [--html FILE] [options]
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
  --json                       Emit machine-readable JSON output
  --agent                      Emit compact structured agent output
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
  -h, --help                   Show this help
  -v, --version                Print version

Exit codes:
  0    Pass / verified
  1    Verification or check failure
  2    Usage error, invalid flag/config, or missing Chromium under --strict
  3    Inconclusive solver, timeout, or cap reached under --strict
  130  Cancelled (SIGINT / SIGTERM)
`

const parsePositiveInt = (raw: string | undefined, flag: string): number | undefined => {
  if (raw === undefined) return undefined
  if (!/^\d+$/.test(raw)) throw new Error(`Invalid value "${raw}" for ${flag}: expected a positive integer.`)
  const n = Number(raw)
  if (!Number.isSafeInteger(n) || n < 1) throw new Error(`Invalid value "${raw}" for ${flag}: must be >= 1.`)
  return n
}

const parseSignedInt = (raw: string | undefined, flag: string): number | undefined => {
  if (raw === undefined) return undefined
  if (!/^-?\d+$/.test(raw)) throw new Error(`Invalid value "${raw}" for ${flag}: expected an integer.`)
  const n = Number(raw)
  if (!Number.isSafeInteger(n)) throw new Error(`Invalid value "${raw}" for ${flag}: out of safe integer range.`)
  return n
}

/** Parse and strictly validate CLI arguments. Throws on unknown flags or invalid values. */
export const parseCliArgs = (argv: readonly string[]): ParsedCli => {
  const parsed = parseArgs({
    args: [...argv],
    allowPositionals: true,
    strict: true,
    options: {
      help: { type: "boolean", short: "h" },
      version: { type: "boolean", short: "v" },
      config: { type: "string" },
      "no-config": { type: "boolean" },
      profile: { type: "string" },
      json: { type: "boolean" },
      agent: { type: "boolean" },
      receipt: { type: "string" },
      html: { type: "string" },
      strict: { type: "boolean" },
      fix: { type: "boolean" },
      "dry-run": { type: "boolean" },
      "unsafe-fixes": { type: "boolean" },
      engine: { type: "string" },
      "strict-layout": { type: "boolean" },
      "allow-remote-blood": { type: "boolean" },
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
    },
  })

  const profileRaw = parsed.values.profile ?? "standard"
  if (!(VALID_PROFILES as readonly string[]).includes(profileRaw)) {
    throw new Error(`Invalid --profile "${profileRaw}". Expected one of: ${VALID_PROFILES.join(", ")}.`)
  }
  const engineRaw = parsed.values.engine ?? "auto"
  if (!(VALID_ENGINES as readonly string[]).includes(engineRaw)) {
    throw new Error(`Invalid --engine "${engineRaw}". Expected one of: ${VALID_ENGINES.join(", ")}.`)
  }

  const maxFiles = parsePositiveInt(parsed.values["max-files"], "--max-files")
  const maxDuration = parsePositiveInt(parsed.values["max-duration"], "--max-duration")
  const runs = parsePositiveInt(parsed.values.runs, "--runs")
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
    json: parsed.values.json === true,
    agent: parsed.values.agent === true,
    ...(parsed.values.receipt !== undefined ? { receipt: parsed.values.receipt } : {}),
    ...(parsed.values.html !== undefined ? { html: parsed.values.html } : {}),
    strict: parsed.values.strict === true,
    fix: parsed.values.fix === true,
    dryRun: parsed.values["dry-run"] === true,
    unsafeFixes: parsed.values["unsafe-fixes"] === true,
    engine: engineRaw as CliEngine,
    strictLayout: parsed.values["strict-layout"] === true,
    allowRemoteBlood: parsed.values["allow-remote-blood"] === true,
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

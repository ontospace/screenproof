// lemmascript-exempt(io-adapter): Shared CLI output helpers and lightweight metadata commands (rules, explain, skill, init, replay, statechart).
import { existsSync, readFileSync, writeFileSync } from "node:fs"
import { join, resolve } from "node:path"
import { formatReceiptMarkdown, type VerificationReceipt } from "../receipt"
import type { Statechart } from "../statechart/types"
import { exportStatechartMermaid, verifyStatechart } from "../statechart/verify"
import { decodeReplayToken } from "../testing/index"
import { filterRulesByProfile, findRuleById } from "./catalog"
import { EXIT_FAIL, EXIT_OK, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { formatReceiptOutput, type OutputFormat } from "./format"
import { loadSkillDoc } from "./skill-loader"

/** Parse a JSON file from disk with clear path context on error. */
export const readJsonFile = <T>(filePath: string): T => {
  const abs = resolve(filePath)
  if (!existsSync(abs)) throw new Error(`File not found: ${filePath}`)
  try {
    return JSON.parse(readFileSync(abs, "utf8")) as T
  } catch (err: unknown) {
    throw new Error(`Invalid JSON in ${filePath}: ${err instanceof Error ? err.message : String(err)}`)
  }
}

/** Write a `VerificationReceipt` to disk when `--receipt` is provided. */
export const writeReceiptFile = (receiptPath: string | undefined, receipt: VerificationReceipt): void => {
  if (receiptPath === undefined) return
  const content = receiptPath.endsWith(".md") ? formatReceiptMarkdown(receipt) : `${JSON.stringify(receipt, null, 2)}\n`
  writeFileSync(resolve(receiptPath), content, "utf8")
}

/** Format compact structured JSON output designed for coding agents (`--agent`). */
export const formatAgentReceipt = (receipt: VerificationReceipt, exitCode: number): string =>
  `${JSON.stringify({
    version: receipt.version,
    status: exitCode === EXIT_OK ? (receipt.inconclusive ? "inconclusive-warn" : "pass") : exitCode === 3 ? "inconclusive" : "fail",
    exitCode,
    target: receipt.target,
    digest: receipt.digest,
    ...(receipt.engine !== undefined ? { engine: receipt.engine } : {}),
    provedCount: receipt.proved.length,
    findingCount: receipt.findings.length,
    trustBoundaryCount: receipt.trustBoundary.length,
    findings: receipt.findings.slice(0, 20),
    replayTokens: receipt.findings.flatMap((f) => (f.replayToken !== undefined ? [f.replayToken] : [])),
  })}\n`

export interface EmitReceiptMeta {
  readonly durationMs?: number
  readonly baseDir?: string
}

/** Emit receipt to stdout honoring `--format`, `--json`, `--agent`, `--quiet`, and `--verbose`. */
export const emitReceipt = (cli: ParsedCli, receipt: VerificationReceipt, exitCode: number, meta: EmitReceiptMeta = {}): void => {
  writeReceiptFile(cli.receipt, receipt)
  if (cli.agent) {
    process.stdout.write(formatAgentReceipt(receipt, exitCode))
    return
  }
  const format: OutputFormat = cli.json ? "json" : (cli.format ?? "pretty")
  process.stdout.write(
    formatReceiptOutput(receipt, {
      format,
      quiet: cli.quiet,
      verbose: cli.verbose,
      ...(meta.durationMs !== undefined ? { durationMs: meta.durationMs } : {}),
      ...(meta.baseDir !== undefined ? { baseDir: meta.baseDir } : {}),
    })
  )
}

/** Run `screenproof rules`. */
export const runRulesCommand = (cli: ParsedCli): number => {
  const entries = filterRulesByProfile(cli.profile)
  if (cli.json || cli.agent) {
    process.stdout.write(`${JSON.stringify({ profile: cli.profile, count: entries.length, rules: entries }, null, cli.json ? 2 : 0)}\n`)
    return EXIT_OK
  }
  process.stdout.write(`Screenproof rules (profile=${cli.profile}, ${entries.length} rule(s)):\n`)
  for (const r of entries) {
    process.stdout.write(`  ${r.id.padEnd(46)} [${r.preset}] ${r.category.padEnd(11)} ${r.proofLevel.padEnd(21)} ${r.defaultSeverity}\n`)
  }
  return EXIT_OK
}

/** Run `screenproof explain <rule-id>`. */
export const runExplainCommand = (cli: ParsedCli): number => {
  const ruleId = cli.positionals[0]
  if (ruleId === undefined) {
    process.stderr.write("Missing <rule-id>. Run `screenproof rules` to list valid IDs.\n")
    return EXIT_USAGE
  }
  const entry = findRuleById(ruleId)
  if (entry === undefined) {
    process.stderr.write(`Unknown rule "${ruleId}". Run \`screenproof rules\` to list valid IDs.\n`)
    return EXIT_USAGE
  }
  if (cli.json || cli.agent) {
    process.stdout.write(`${JSON.stringify(entry, null, cli.json ? 2 : 0)}\n`)
    return EXIT_OK
  }
  const lines = [
    `${entry.id} — ${entry.title}`,
    `  Pack:            ${entry.pack}`,
    `  Category:        ${entry.category}`,
    `  Preset:          ${entry.preset}`,
    `  Default:         ${entry.defaultSeverity}`,
    `  Proof level:     ${entry.proofLevel}`,
    `  Engines:         ${entry.needs.join(", ")}`,
    `  Trust boundary:  ${entry.trustBoundary}`,
    `  Summary:         ${entry.summary}`,
    `  Remediation:     ${entry.remediation}`,
  ]
  process.stdout.write(`${lines.join("\n")}\n`)
  return EXIT_OK
}

/** Run `screenproof skill [topic]`. */
export const runSkillCommand = (cli: ParsedCli): number => {
  try {
    const doc = loadSkillDoc(cli.positionals[0])
    if (cli.json || cli.agent) {
      process.stdout.write(`${JSON.stringify({ topic: doc.topic, content: doc.content }, null, cli.json ? 2 : 0)}\n`)
    } else {
      process.stdout.write(doc.content.endsWith("\n") ? doc.content : `${doc.content}\n`)
    }
    return EXIT_OK
  } catch (err: unknown) {
    process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
    return EXIT_USAGE
  }
}

const STARTER_CONFIG = {
  $schema: "https://unpkg.com/@ontoapp/screenproof@latest/screenproof.config.schema.json",
  extends: ["recommended"],
  engines: {
    z3TimeoutMs: 5000,
    maxStates: 50000,
    maxZones: 10000,
    browserEngine: "auto",
  },
}

/** Run `screenproof init [PATH]`. */
export const runInitCommand = (cli: ParsedCli): number => {
  const dir = resolve(cli.positionals[0] ?? ".")
  const configPath = join(dir, "screenproof.config.json")
  const content = `${JSON.stringify(STARTER_CONFIG, null, 2)}\n`
  if (existsSync(configPath)) {
    process.stderr.write(`Config already exists at ${configPath}. Remove it first or edit it directly.\n`)
    return EXIT_USAGE
  }
  if (cli.dryRun) {
    process.stdout.write(`Would create ${configPath}:\n${content}`)
    return EXIT_OK
  }
  writeFileSync(configPath, content, "utf8")
  if (cli.json || cli.agent) {
    process.stdout.write(`${JSON.stringify({ created: configPath, config: STARTER_CONFIG }, null, cli.json ? 2 : 0)}\n`)
  } else {
    process.stdout.write(`Created ${configPath}\n` + `Next: run \`screenproof check\` or add @ontoapp/screenproof/eslint (withScreenproof) to your ESLint/Oxlint config.\n`)
  }
  return EXIT_OK
}

/** Run `screenproof replay <token>`. */
export const runReplayCommand = (cli: ParsedCli): number => {
  const token = cli.positionals[0]
  if (token === undefined) {
    process.stderr.write("Missing replay token. Usage: screenproof replay <token>\n")
    return EXIT_USAGE
  }
  try {
    const payload = decodeReplayToken(token)
    if (cli.json || cli.agent) {
      process.stdout.write(`${JSON.stringify({ ok: true, payload }, null, cli.json ? 2 : 0)}\n`)
    } else {
      const msgCount = payload.messages?.length ?? payload.trace?.length ?? 0
      process.stdout.write(`Replay token valid: kind=${payload.kind} seed=${payload.seed} steps=${msgCount}\n`)
    }
    return EXIT_OK
  } catch (err: unknown) {
    process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
    return EXIT_USAGE
  }
}

/** Run `screenproof statechart [PATH]`. */
export const runStatechartCommand = (cli: ParsedCli): number => {
  const file = cli.positionals[0] ?? cli.statechart
  if (file === undefined) {
    process.stderr.write("Missing statechart JSON file. Usage: screenproof statechart <file> [--mermaid]\n")
    return EXIT_USAGE
  }
  let chart: Statechart
  try {
    chart = readJsonFile<Statechart>(file)
  } catch (err: unknown) {
    process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
    return EXIT_USAGE
  }
  if (cli.mermaid) {
    process.stdout.write(exportStatechartMermaid(chart))
    return EXIT_OK
  }
  const report = verifyStatechart(chart)
  if (cli.json || cli.agent) {
    process.stdout.write(`${JSON.stringify(report, null, cli.json ? 2 : 0)}\n`)
  } else {
    process.stdout.write(`Statechart ${report.ok ? "PASS" : "FAIL"}: ${chart.id} (${report.reachableNodes.length} reachable, ${report.findings.length} finding(s))\n`)
    for (const f of report.findings) {
      process.stdout.write(`  ${f.severity.toUpperCase()} ${f.code} (${f.nodeId}): ${f.message}\n`)
    }
  }
  return report.ok ? EXIT_OK : EXIT_FAIL
}

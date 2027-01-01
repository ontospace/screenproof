// Shared CLI output helpers and lightweight metadata commands (rules, explain, skill, init, replay, statechart).
import { existsSync, readFileSync, writeFileSync } from "node:fs"
import { resolve } from "node:path"
import { formatReceiptMarkdown, type VerificationReceipt } from "../receipt"
import { checkDeclaredChart, type DeclaredChart } from "../check/statechart/report"
import { chartSchema } from "../plugins/model-core"
import { exportStatechartMermaid } from "../statechart/verify"
import { decodeReplayToken } from "../testing/index"
import { formatAgentReceiptOutput as formatAgentReceipt, type AgentFormatMeta } from "./agent-output"
import { filterRulesByPreset, filterRulesByProfile, findRuleById } from "./catalog"
import { EXIT_FAIL, EXIT_INCONCLUSIVE, EXIT_OK, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { formatReceiptOutput, type OutputFormat } from "./format"
import { runSmartInitCommand as runInitCommand } from "./init-cmd"
import { loadSkillDoc } from "./skill-loader"

export { formatAgentReceipt, runInitCommand }

const writeCliJson = (cli: ParsedCli, payload: unknown): void => {
  process.stdout.write(`${JSON.stringify(payload, null, cli.json ? 2 : 0)}\n`)
}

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

export const decodeChart = (data: unknown, file: string): DeclaredChart => {
  const error = chartSchema.validate(data, file)
  if (error) throw new Error("Invalid statechart. " + error)
  return data as DeclaredChart
}

export const readChart = (file: string): DeclaredChart => decodeChart(readJsonFile<unknown>(file), file)

/** Write a `VerificationReceipt` to disk when `--receipt` is provided. */
export const writeReceiptFile = (receiptPath: string | undefined, receipt: VerificationReceipt): void => {
  if (receiptPath === undefined) return
  const content = receiptPath.endsWith(".md") ? formatReceiptMarkdown(receipt) : `${JSON.stringify(receipt, null, 2)}\n`
  writeFileSync(resolve(receiptPath), content, "utf8")
}

export interface EmitReceiptMeta extends AgentFormatMeta {
  readonly durationMs?: number
  readonly scannedFiles?: number
}

/** Emit receipt to stdout honoring `--format`, `--json`, `--agent`, `--quiet`, and `--verbose`. */
export const emitReceipt = async (cli: ParsedCli, receipt: VerificationReceipt, exitCode: number, meta: EmitReceiptMeta = {}): Promise<void> => {
  writeReceiptFile(cli.receipt, receipt)
  if (cli.agent) {
    process.stdout.write(await formatAgentReceipt(receipt, exitCode, meta))
    return
  }
  const format: OutputFormat = cli.json ? "json" : (cli.format ?? "pretty")
  process.stdout.write(
    await formatReceiptOutput(receipt, {
      format,
      quiet: cli.quiet,
      verbose: cli.verbose,
      ...(meta.durationMs !== undefined ? { durationMs: meta.durationMs } : {}),
      ...(meta.scannedFiles !== undefined ? { scannedFiles: meta.scannedFiles } : {}),
      ...(meta.baseDir !== undefined ? { baseDir: meta.baseDir } : {}),
      ...(meta.mode !== undefined ? { mode: meta.mode } : {}),
      ...(meta.detectedFrameworks !== undefined ? { detectedFrameworks: meta.detectedFrameworks } : {}),
    })
  )
}

/** Run `screenproof rules`. */
export const runRulesCommand = (cli: ParsedCli): number => {
  const entries = cli.preset !== undefined ? filterRulesByPreset(cli.preset) : filterRulesByProfile(cli.profile)
  const label = cli.preset !== undefined ? `preset=${cli.preset}` : `profile=${cli.profile}`
  if (cli.json || cli.agent) {
    const payload = cli.preset !== undefined ? { preset: cli.preset, count: entries.length, rules: entries } : { profile: cli.profile, count: entries.length, rules: entries }
    writeCliJson(cli, payload)
    return EXIT_OK
  }
  process.stdout.write(`Screenproof rules (${label}, ${entries.length} rule(s)):\n`)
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
    writeCliJson(cli, entry)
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
    ...(entry.summary !== entry.title ? [`  Summary:         ${entry.summary}`] : []),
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
      writeCliJson(cli, { topic: doc.topic, content: doc.content })
    } else {
      process.stdout.write(doc.content.endsWith("\n") ? doc.content : `${doc.content}\n`)
    }
    return EXIT_OK
  } catch (err: unknown) {
    process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
    return EXIT_USAGE
  }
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
      writeCliJson(cli, { ok: true, payload })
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
  let chart: DeclaredChart
  try {
    chart = readChart(file)
  } catch (err: unknown) {
    process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
    return EXIT_USAGE
  }
  if (cli.mermaid) {
    process.stdout.write(exportStatechartMermaid(chart))
    return EXIT_OK
  }
  const report = checkDeclaredChart(chart)
  const failed = report.findings.some((f) => f.severity === "error")
  const status = failed ? "FAIL" : report.inconclusive ? "INCONCLUSIVE" : "PASS"
  if (cli.json || cli.agent) {
    writeCliJson(cli, report)
  } else {
    process.stdout.write(`Statechart ${status}: ${chart.id} (${report.reachableNodes.length} reachable, ${report.findings.length} finding(s))\n`)
    for (const f of report.findings) {
      process.stdout.write(`  ${f.severity.toUpperCase()} ${f.code} (${f.nodeId}): ${f.message}\n`)
    }
  }
  return failed ? EXIT_FAIL : report.inconclusive ? EXIT_INCONCLUSIVE : EXIT_OK
}

// lemmascript-exempt(io-adapter): Prototype module kept or replaced in Waves 2-5.
import { readFileSync, writeFileSync } from "node:fs"
import { resolve } from "node:path"
import { parseArgs } from "node:util"
import { formatReceiptMarkdown, formatReceiptText } from "../receipt"
import { exportStatechartMermaid, verifyStatechart } from "../statechart/verify"
import type { Statechart } from "../statechart/types"
import { verifyProject } from "../verify/runner"

const VERSION = "0.1.0"

const HELP = `screenproof v${VERSION} — Formal verification & zero-cliff testing oracles for TypeScript UIs

Usage:
  screenproof check [DIR] [--statechart FILE] [--entry FILE] [--machine FILE]... [--receipt PATH] [--strict] [--json]
  screenproof statechart FILE [--mermaid] [--json]
  screenproof --help | --version

Exit codes:
  0  Verified / clean
  1  Verification or audit failure
  2  Usage or input error
  3  Solver inconclusive / timeout
`

const readJson = <T>(filePath: string): T => JSON.parse(readFileSync(resolve(filePath), "utf8")) as T

const runStatechartCmd = (file: string | undefined, mermaid: boolean, json: boolean): number => {
  if (!file) {
    process.stderr.write("Missing statechart JSON file.\n")
    return 2
  }
  const chart = readJson<Statechart>(file)
  if (mermaid) {
    process.stdout.write(exportStatechartMermaid(chart))
    return 0
  }
  const report = verifyStatechart(chart)
  if (json) {
    process.stdout.write(JSON.stringify(report, null, 2) + "\n")
  } else {
    const status = report.ok ? "PASS" : "FAIL"
    process.stdout.write(`Statechart ${status}: ${chart.id} (${report.reachableNodes.length} reachable, ${report.findings.length} finding(s))\n`)
    for (const f of report.findings) {
      process.stdout.write(`  ${f.severity.toUpperCase()} ${f.code} (${f.nodeId}): ${f.message}\n`)
    }
  }
  return report.ok ? 0 : 1
}

const runCheckCmd = async (
  dir: string,
  opts: {
    statechart?: string | undefined
    entry?: string | undefined
    machines: string[]
    receiptPath?: string | undefined
    strict: boolean
    json: boolean
  }
): Promise<number> => {
  const chart = opts.statechart ? readJson<Statechart>(opts.statechart) : undefined
  const { receipt, inconclusive } = await verifyProject({
    dir,
    ...(chart !== undefined ? { statechart: chart } : {}),
    ...(opts.entry !== undefined ? { jsx: { entry: opts.entry } } : {}),
    ...(opts.machines.length > 0 ? { machines: opts.machines } : {}),
    strict: opts.strict,
  })
  if (opts.receiptPath) {
    const content = opts.receiptPath.endsWith(".md") ? formatReceiptMarkdown(receipt) : JSON.stringify(receipt, null, 2) + "\n"
    writeFileSync(resolve(opts.receiptPath), content, "utf8")
  }
  process.stdout.write(opts.json ? JSON.stringify(receipt, null, 2) + "\n" : formatReceiptText(receipt))
  if (inconclusive) return 3
  return receipt.passed ? 0 : 1
}

const main = async (): Promise<number> => {
  const parsed = parseArgs({
    args: process.argv.slice(2),
    allowPositionals: true,
    strict: true,
    options: {
      help: { type: "boolean", short: "h" },
      version: { type: "boolean", short: "v" },
      statechart: { type: "string" },
      entry: { type: "string" },
      machine: { type: "string", multiple: true },
      receipt: { type: "string" },
      strict: { type: "boolean" },
      mermaid: { type: "boolean" },
      json: { type: "boolean" },
    },
  })
  if (parsed.values.help) {
    process.stdout.write(HELP)
    return 0
  }
  if (parsed.values.version) {
    process.stdout.write(VERSION + "\n")
    return 0
  }
  const [cmd, target] = parsed.positionals
  if (cmd === "statechart") {
    return runStatechartCmd(target, parsed.values.mermaid === true, parsed.values.json === true)
  }
  if (cmd === "check") {
    return runCheckCmd(target ?? ".", {
      statechart: parsed.values.statechart,
      entry: parsed.values.entry,
      machines: parsed.values.machine ?? [],
      receiptPath: parsed.values.receipt,
      strict: parsed.values.strict === true,
      json: parsed.values.json === true,
    })
  }
  process.stderr.write(HELP)
  return cmd === undefined ? 0 : 2
}

main().then(
  (code) => {
    process.exitCode = code
  },
  (error: unknown) => {
    process.stderr.write(`${error instanceof Error ? error.message : String(error)}\n`)
    process.exitCode = 2
  }
)

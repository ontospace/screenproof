// Extra CLI verification commands (fuzz, crawl, diff) wired to shared probe helpers and strict exit policy.
import { spawnSync } from "node:child_process"
import { existsSync } from "node:fs"
import { relative, resolve } from "node:path"
import { writeHtmlReport } from "../browser/index"
import { createReceipt } from "../receipt"
import { diffStatecharts } from "../statechart/diff"
import type { Statechart } from "../statechart/types"
import { EXIT_CANCELLED, EXIT_FAIL, EXIT_INCONCLUSIVE, EXIT_OK, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { decodeChart, emitReceipt, readChart } from "./commands"
import { isValidHttpUrl, runCrawlProbe } from "../standard/crawl-probe"
import { fuzzMachineFile } from "../standard/fuzz-probe"

const DEFAULT_FUZZ_RUNS = 1000
const DEFAULT_FUZZ_SEED = 1337

export const isStrict = (cli: ParsedCli): boolean => cli.strict || cli.profile === "strict"

export const exitCodeForReceipt = (
  passed: boolean,
  inconclusive: boolean,
  strict: boolean,
  aborted: boolean,
  warningCount = 0,
  maxWarnings?: number,
  inconclusiveFailure = false
): number => {
  if (aborted) return EXIT_CANCELLED
  if (!passed && !inconclusiveFailure) return EXIT_FAIL
  if (strict && warningCount > 0) return EXIT_FAIL
  if (maxWarnings !== undefined && warningCount > maxWarnings) return EXIT_FAIL
  if (inconclusiveFailure || (inconclusive && strict)) return EXIT_INCONCLUSIVE
  return EXIT_OK
}

/** Run `screenproof fuzz <file>` against an explicit UI machine module. */
export const runFuzzCommand = async (cli: ParsedCli): Promise<number> => {
  const startMs = performance.now()
  const file = cli.positionals[0]
  if (file === undefined) {
    process.stderr.write("Missing UI machine module path. Usage: screenproof fuzz <file> [--runs N] [--seed N] [--twice]\n")
    return EXIT_USAGE
  }
  const abs = resolve(file)
  if (!existsSync(abs)) {
    process.stderr.write(`File not found: ${file}\n`)
    return EXIT_USAGE
  }
  const res = await fuzzMachineFile(abs, file, {
    runs: cli.runs ?? DEFAULT_FUZZ_RUNS,
    seed: cli.seed ?? DEFAULT_FUZZ_SEED,
    twice: cli.twice,
  })
  if (!res.ok) {
    process.stderr.write(`${res.error}\n`)
    return res.kind === "runtime" ? EXIT_FAIL : EXIT_USAGE
  }
  const receipt = createReceipt({ target: file, proved: res.proved, findings: res.findings, engine: "native" })
  const exitCode = res.findings.length === 0 ? EXIT_OK : EXIT_FAIL
  await emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs })
  return exitCode
}

/** Run `screenproof crawl <url>` across geometry, focus, reflow, CLS, headers, jank, and optional statechart probes. */
export const runCrawlCommand = async (cli: ParsedCli, signal: AbortSignal): Promise<number> => {
  const startMs = performance.now()
  const url = cli.positionals[0]
  if (url === undefined || !isValidHttpUrl(url)) {
    process.stderr.write("Missing or invalid URL. Usage: screenproof crawl <http(s)://url> [--engine auto|blood|chromium]\n")
    return EXIT_USAGE
  }
  let chart: Statechart | undefined
  if (cli.statechart !== undefined) {
    try {
      chart = readChart(cli.statechart)
    } catch (err: unknown) {
      process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
      return EXIT_USAGE
    }
  }
  const probe = await runCrawlProbe({
    url,
    engine: cli.engine,
    strictLayout: cli.strictLayout,
    allowRemoteBlood: cli.allowRemoteBlood,
    ...(chart !== undefined ? { statechart: chart } : {}),
    signal,
  })
  if (probe.status === "cancelled") return EXIT_CANCELLED
  if (probe.status === "skipped-needs-chromium") {
    const strict = isStrict(cli) || cli.strictLayout || cli.engine === "chromium"
    const receipt = createReceipt({ target: url, proved: [], findings: probe.findings })
    await emitReceipt(cli, receipt, strict ? EXIT_USAGE : EXIT_OK, { durationMs: performance.now() - startMs })
    return strict ? EXIT_USAGE : EXIT_OK
  }
  if (cli.html !== undefined) {
    writeHtmlReport(cli.html, {
      title: `Crawl: ${url}`,
      targetUrl: url,
      engine: probe.engine,
      geometry: probe.geometry,
      ...(probe.crawl !== undefined ? { crawl: probe.crawl } : {}),
    })
  }
  const receipt = createReceipt({ target: url, proved: probe.proved, trustBoundary: probe.trustBoundary, findings: probe.findings, engine: probe.engine })
  const warningCount = probe.findings.filter((f) => f.severity === "warning").length
  const exitCode = exitCodeForReceipt(receipt.passed, receipt.inconclusive, isStrict(cli), signal.aborted, warningCount, cli.maxWarnings)
  await emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs })
  return exitCode
}

const diffStatechartAtRef = (cli: ParsedCli, ref: string, chartPath: string): number => {
  const rel = relative(process.cwd(), resolve(chartPath)).replaceAll("\\", "/")
  const shown = spawnSync("git", ["show", `${ref}:./${rel}`], { encoding: "utf8" })
  if (shown.status !== 0) {
    process.stderr.write(`git show ${ref}:./${rel} failed: ${(shown.stderr || "unknown ref or file").trim()}\n`)
    return EXIT_USAGE
  }
  let before: Statechart
  let after: Statechart
  try {
    before = decodeChart(JSON.parse(shown.stdout), rel)
    after = readChart(chartPath)
  } catch (err: unknown) {
    process.stderr.write(`Invalid JSON in ${ref}:${rel}: ${err instanceof Error ? err.message : String(err)}\n`)
    return EXIT_USAGE
  }
  const diff = diffStatecharts(before, after)
  if (cli.json || cli.agent) {
    process.stdout.write(`${JSON.stringify({ ref, file: rel, diff }, null, cli.json ? 2 : 0)}\n`)
  } else {
    process.stdout.write(
      `Diff ${ref}..HEAD (${rel}): ${diff.inconclusive ? "INCONCLUSIVE" : diff.equivalent ? "EQUIVALENT" : "CHANGED"} ` +
        `(+${diff.addedStates.length}/-${diff.removedStates.length} states, +${diff.addedDeadEnds.length} dead-end(s))\n`
    )
  }
  return diff.addedDeadEnds.length > 0 ? EXIT_FAIL : diff.inconclusive ? EXIT_INCONCLUSIVE : EXIT_OK
}

const listChangedFilesSince = (cli: ParsedCli, ref: string): number => {
  const listed = spawnSync("git", ["diff", "--name-only", ref], { encoding: "utf8" })
  if (listed.status !== 0) {
    process.stderr.write(`git diff ${ref} failed: ${(listed.stderr || "invalid ref").trim()}\n`)
    return EXIT_USAGE
  }
  const changed = listed.stdout
    .split(/\r?\n/)
    .map((s) => s.trim())
    .filter(Boolean)
  if (cli.json || cli.agent) {
    process.stdout.write(`${JSON.stringify({ ref, changedFiles: changed }, null, cli.json ? 2 : 0)}\n`)
  } else {
    process.stdout.write(`Changed files since ${ref}: ${changed.length}\n`)
    for (const f of changed) process.stdout.write(`  ${f}\n`)
  }
  return EXIT_OK
}

/** Run `screenproof diff <git-ref> [PATH]`. */
export const runDiffCommand = (cli: ParsedCli): number => {
  const ref = cli.positionals[0] ?? cli.since
  if (ref === undefined) {
    process.stderr.write("Missing git ref. Usage: screenproof diff <git-ref> [statechart.json]\n")
    return EXIT_USAGE
  }
  const chartPath = cli.positionals[1] ?? cli.statechart
  return chartPath !== undefined ? diffStatechartAtRef(cli, ref, chartPath) : listChangedFilesSince(cli, ref)
}

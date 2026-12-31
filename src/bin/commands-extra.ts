// lemmascript-exempt(io-adapter): Extra CLI verification commands (fuzz, crawl, diff) wired to all live browser oracles and strict exit policy.
import { spawnSync } from "node:child_process"
import { existsSync } from "node:fs"
import { relative, resolve } from "node:path"
import { pathToFileURL } from "node:url"
import {
  auditClsPairedState,
  auditFocusCliff,
  auditFocusNotObscured,
  auditLiveRouteHeaders,
  auditPageGeometry,
  auditPageJank,
  auditReflow,
  crawlStatechart,
  launchBrowser,
  writeHtmlReport,
} from "../browser/index"
import type { UiMachineModule } from "../machine"
import { createReceipt, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../receipt"
import { diffStatecharts } from "../statechart/diff"
import type { Statechart } from "../statechart/types"
import { fuzzUiMachine, type MessageGenerator } from "../testing/index"
import { EXIT_CANCELLED, EXIT_FAIL, EXIT_INCONCLUSIVE, EXIT_OK, EXIT_USAGE, type ParsedCli } from "./cli-args"
import { emitReceipt, readJsonFile } from "./commands"

export const isStrict = (cli: ParsedCli): boolean => cli.strict || cli.profile === "strict"

export const exitCodeForReceipt = (passed: boolean, inconclusive: boolean, strict: boolean, aborted: boolean, warningCount = 0, maxWarnings?: number): number => {
  if (aborted) return EXIT_CANCELLED
  if (!passed) return EXIT_FAIL
  if (strict && warningCount > 0) return EXIT_FAIL
  if (maxWarnings !== undefined && warningCount > maxWarnings) return EXIT_FAIL
  if (inconclusive && strict) return EXIT_INCONCLUSIVE
  return EXIT_OK
}

interface FuzzableModule extends UiMachineModule<unknown, unknown, unknown> {
  readonly generateMessage?: MessageGenerator<unknown>
  readonly messageGenerators?: readonly MessageGenerator<unknown>[]
  readonly sampleMessages?: readonly unknown[]
}

/** Run `screenproof fuzz [PATH]` against an explicit UI machine module. */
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
  const mod = (await import(pathToFileURL(abs).href)) as Partial<FuzzableModule>
  if (typeof mod.init !== "function" || typeof mod.update !== "function") {
    process.stderr.write(`Module ${file} must export init() and update(state, msg).\n`)
    return EXIT_USAGE
  }
  const samples = mod.sampleMessages
  const generators: readonly MessageGenerator<unknown>[] | undefined =
    Array.isArray(mod.messageGenerators) && mod.messageGenerators.length > 0
      ? mod.messageGenerators
      : typeof mod.generateMessage === "function"
        ? [mod.generateMessage]
        : Array.isArray(samples) && samples.length > 0
          ? [(nextInt) => samples[nextInt(samples.length)]]
          : undefined
  if (generators === undefined) {
    process.stderr.write(`Module ${file} must export messageGenerators[], generateMessage(nextInt), or non-empty sampleMessages[].\n`)
    return EXIT_USAGE
  }

  const report = fuzzUiMachine(mod as UiMachineModule<unknown, unknown, unknown>, generators, {
    runs: cli.runs ?? 1000,
    seed: cli.seed ?? 1337,
    twice: cli.twice,
  })
  const findings: ReceiptFinding[] = report.ok
    ? []
    : [
        {
          severity: "error",
          code: "fuzz/invariant-violation",
          location: file,
          message: report.failure?.reason ?? "Invariant violated during fuzzing.",
          level: "property-checked",
          ...(report.failure?.state !== undefined ? { counterexample: JSON.stringify(report.failure.state) } : {}),
          ...(report.replayToken !== undefined ? { replayToken: report.replayToken } : {}),
        },
      ]
  const proved: ReceiptClaim[] = report.ok
    ? [{ subject: file, property: "Seeded invariant fuzzing", level: "property-checked", detail: `${report.runs} runs, seed=${report.seed}, steps=${report.steps}.` }]
    : []
  const receipt = createReceipt({ target: file, proved, findings, engine: "native" })
  const exitCode = report.ok ? EXIT_OK : EXIT_FAIL
  emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs })
  return exitCode
}

const runBrowserProbe = async (label: string, fn: () => Promise<void>, trustBoundary: TrustBoundaryItem[]): Promise<void> => {
  try {
    await fn()
  } catch (err: unknown) {
    trustBoundary.push({
      surface: `browser/${label}`,
      reason: err instanceof Error ? err.message : String(err),
      mitigation: "Run with --engine chromium for full Blink capability coverage.",
    })
  }
}

/** Run `screenproof crawl <url>` across geometry, focus, reflow, CLS, headers, jank, and optional statechart probes. */
export const runCrawlCommand = async (cli: ParsedCli, signal: AbortSignal): Promise<number> => {
  const startMs = performance.now()
  const url = cli.positionals[0]
  if (url === undefined || !/^https?:\/\//.test(url)) {
    process.stderr.write("Missing or invalid URL. Usage: screenproof crawl <http(s)://url> [--engine auto|blood|chromium]\n")
    return EXIT_USAGE
  }
  let chart: Statechart | undefined
  if (cli.statechart !== undefined) {
    try {
      chart = readJsonFile<Statechart>(cli.statechart)
    } catch (err: unknown) {
      process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
      return EXIT_USAGE
    }
  }
  const launched = await launchBrowser({
    engine: cli.engine,
    strictLayout: cli.strictLayout,
    allowRemoteBlood: cli.allowRemoteBlood,
  })
  if (launched.status === "skipped-needs-chromium") {
    const strict = isStrict(cli) || cli.strictLayout || cli.engine === "chromium"
    const receipt = createReceipt({
      target: url,
      proved: [],
      findings: [{ severity: "inconclusive", code: "browser/skipped-needs-chromium", location: url, message: `${launched.reason} ${launched.hint}.` }],
    })
    emitReceipt(cli, receipt, strict ? EXIT_USAGE : EXIT_OK, { durationMs: performance.now() - startMs })
    return strict ? EXIT_USAGE : EXIT_OK
  }

  try {
    if (signal.aborted) return EXIT_CANCELLED
    await launched.page.navigate(url)
    const findings: ReceiptFinding[] = []
    const proved: ReceiptClaim[] = []
    const trustBoundary: TrustBoundaryItem[] = []

    const geometry = await auditPageGeometry(launched.page)
    for (const issue of geometry.issues) {
      findings.push({ severity: "error", code: `browser/${issue.code}`, location: issue.selector, message: issue.message })
    }
    if (geometry.ok) {
      proved.push({ subject: url, property: "Live DOM geometry oracle", level: "oracle-checked", detail: `${geometry.controlCount} control(s) via ${launched.engine}.` })
    }

    await runBrowserProbe(
      "focus-not-obscured",
      async () => {
        const focus = await auditFocusNotObscured(launched.page)
        for (const sel of focus.obscuredSelectors) {
          findings.push({ severity: "error", code: "browser/focus-obscured", location: sel, message: `Focused element "${sel}" is obscured by sticky/fixed chrome.` })
        }
        if (focus.ok) proved.push({ subject: url, property: "Focus not obscured", level: "oracle-checked", detail: `${focus.checkedCount} focusable element(s) checked.` })
      },
      trustBoundary
    )

    await runBrowserProbe(
      "focus-cliff",
      async () => {
        const hasDialogPair = await launched.page.evaluate<{ open?: string; close?: string }>(
          `(() => { const o = document.querySelector("[aria-haspopup=dialog], [data-dialog-open]"); const c = document.querySelector("[data-dialog-close], [aria-label=Close]"); return { open: o ? (o.id ? "#" + o.id : o.tagName.toLowerCase()) : undefined, close: c ? (c.id ? "#" + c.id : c.tagName.toLowerCase()) : undefined }; })()`
        )
        if (hasDialogPair.open !== undefined && hasDialogPair.close !== undefined) {
          const cliff = await auditFocusCliff(launched.page, { openSelector: hasDialogPair.open, closeSelector: hasDialogPair.close })
          if (!cliff.ok) {
            findings.push({ severity: "error", code: "browser/focus-cliff", location: hasDialogPair.open, message: "Closing dialog did not restore focus to the opener control." })
          }
        }
      },
      trustBoundary
    )

    await runBrowserProbe(
      "reflow",
      async () => {
        const reflow = await auditReflow(launched.page)
        for (const row of reflow.results) {
          if (!row.ok) {
            findings.push({
              severity: "error",
              code: "browser/reflow-overflow",
              location: url,
              message: `Horizontal overflow at ${row.width}px (scrollWidth=${row.scrollWidth} > clientWidth=${row.clientWidth}).`,
            })
          }
        }
        if (reflow.ok) proved.push({ subject: url, property: "320px/390px/1280px reflow", level: "oracle-checked", detail: `${reflow.results.length} viewport(s) clean.` })
      },
      trustBoundary
    )

    await runBrowserProbe(
      "cls-paired-state",
      async () => {
        const cls = await auditClsPairedState(
          launched.page,
          async () => {
            await launched.page.evaluate<void>(`window.scrollBy(0, 120); window.scrollBy(0, -120);`)
          },
          ["main", "header", "nav"]
        )
        if (!cls.ok) {
          findings.push({
            severity: "error",
            code: "browser/cls-shift",
            location: url,
            message: `Paired state transition shifted layout (cls=${cls.cumulativeLayoutShift.toFixed(3)}).`,
          })
        }
      },
      trustBoundary
    )

    await runBrowserProbe(
      "route-headers",
      async () => {
        const parsed = new URL(url)
        const { report } = await auditLiveRouteHeaders(parsed.origin, [{ route: parsed.pathname || "/", sensitive: false }])
        for (const issue of report.findings) {
          findings.push({ severity: "warning", code: "browser/missing-security-header", location: url, message: issue.message })
        }
      },
      trustBoundary
    )

    await runBrowserProbe(
      "jank",
      async () => {
        const jank = await auditPageJank(launched.page, { sampleMs: 400 })
        for (const f of jank.findings) {
          findings.push({ severity: f.severity, code: `browser/jank-${f.code}`, location: url, message: f.message, level: f.level })
        }
        trustBoundary.push(...jank.trustBoundary)
        if (jank.ok) proved.push({ subject: url, property: "Live jank oracle", level: "oracle-checked", detail: `${jank.frames} frame(s), p95=${jank.p95Ms.toFixed(1)}ms.` })
      },
      trustBoundary
    )

    const crawl = chart !== undefined ? await crawlStatechart(launched.page, chart) : undefined
    for (const f of crawl?.failures ?? []) {
      findings.push({ severity: "error", code: `crawl/${f.reason}`, location: f.actionKey, message: f.message })
    }
    if (cli.html !== undefined) {
      writeHtmlReport(cli.html, { title: `Crawl: ${url}`, targetUrl: url, engine: launched.engine, geometry, ...(crawl !== undefined ? { crawl } : {}) })
    }

    const receipt = createReceipt({ target: url, proved, trustBoundary, findings, engine: launched.engine })
    const warningCount = findings.filter((f) => f.severity === "warning").length
    const exitCode = exitCodeForReceipt(receipt.passed, receipt.inconclusive, isStrict(cli), signal.aborted, warningCount, cli.maxWarnings)
    emitReceipt(cli, receipt, exitCode, { durationMs: performance.now() - startMs })
    return exitCode
  } finally {
    await launched.close()
  }
}

/** Run `screenproof diff <git-ref> [PATH]`. */
export const runDiffCommand = (cli: ParsedCli): number => {
  const ref = cli.positionals[0] ?? cli.since
  if (ref === undefined) {
    process.stderr.write("Missing git ref. Usage: screenproof diff <git-ref> [statechart.json]\n")
    return EXIT_USAGE
  }
  const chartPath = cli.positionals[1] ?? cli.statechart
  if (chartPath !== undefined) {
    const abs = resolve(chartPath)
    const rel = relative(process.cwd(), abs).replaceAll("\\", "/")
    const shown = spawnSync("git", ["show", `${ref}:${rel}`], { encoding: "utf8" })
    if (shown.status !== 0) {
      process.stderr.write(`git show ${ref}:${rel} failed: ${(shown.stderr || "unknown ref or file").trim()}\n`)
      return EXIT_USAGE
    }
    const before = JSON.parse(shown.stdout) as Statechart
    const after = readJsonFile<Statechart>(chartPath)
    const diff = diffStatecharts(before, after)
    if (cli.json || cli.agent) {
      process.stdout.write(`${JSON.stringify({ ref, file: rel, diff }, null, cli.json ? 2 : 0)}\n`)
    } else {
      process.stdout.write(
        `Diff ${ref}..HEAD (${rel}): ${diff.equivalent ? "EQUIVALENT" : "CHANGED"} ` +
          `(+${diff.addedStates.length}/-${diff.removedStates.length} states, +${diff.addedDeadEnds.length} dead-end(s))\n`
      )
    }
    return diff.addedDeadEnds.length > 0 ? EXIT_FAIL : EXIT_OK
  }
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

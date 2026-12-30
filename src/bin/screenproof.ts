// lemmascript-exempt(io-adapter): Production Node 22 / Bun 1.4 CLI entrypoint with zero Bun globals and clean signal cancellation.
import { EXIT_CANCELLED, EXIT_OK, EXIT_USAGE, formatHelp, getCliVersion, parseCliArgs, type ParsedCli } from "./cli-args"
import { runExplainCommand, runInitCommand, runReplayCommand, runRulesCommand, runSkillCommand, runStatechartCommand } from "./commands"
import { runCheckCommand, runCrawlCommand, runDiffCommand, runFuzzCommand, runProveCommand } from "./commands-verify"

const dispatch = async (cli: ParsedCli, signal: AbortSignal): Promise<number> => {
  if (cli.help) {
    process.stdout.write(formatHelp())
    return EXIT_OK
  }
  if (cli.version) {
    process.stdout.write(`${getCliVersion()}\n`)
    return EXIT_OK
  }
  switch (cli.command) {
    case undefined:
      process.stdout.write(formatHelp())
      return EXIT_OK
    case "check":
      return runCheckCommand(cli, signal)
    case "prove":
      return runProveCommand(cli, signal)
    case "fuzz":
      return runFuzzCommand(cli)
    case "diff":
      return runDiffCommand(cli)
    case "statechart":
      return runStatechartCommand(cli)
    case "crawl":
      return runCrawlCommand(cli, signal)
    case "replay":
      return runReplayCommand(cli)
    case "rules":
      return runRulesCommand(cli)
    case "explain":
      return runExplainCommand(cli)
    case "init":
      return runInitCommand(cli)
    case "skill":
      return runSkillCommand(cli)
    default:
      process.stderr.write(`Unknown command "${cli.command}".\n\n${formatHelp()}`)
      return EXIT_USAGE
  }
}

const main = async (): Promise<number> => {
  const controller = new AbortController()
  let cancelled = false
  const onCancel = (): void => {
    cancelled = true
    controller.abort()
  }
  process.once("SIGINT", onCancel)
  process.once("SIGTERM", onCancel)
  try {
    const cli = parseCliArgs(process.argv.slice(2))
    const code = await dispatch(cli, controller.signal)
    return cancelled ? EXIT_CANCELLED : code
  } catch (err: unknown) {
    if (cancelled) return EXIT_CANCELLED
    process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
    return EXIT_USAGE
  } finally {
    process.off("SIGINT", onCancel)
    process.off("SIGTERM", onCancel)
  }
}

main().then(
  (code) => {
    process.exitCode = code
  },
  (err: unknown) => {
    process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
    process.exitCode = EXIT_USAGE
  }
)

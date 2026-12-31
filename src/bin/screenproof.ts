// lemmascript-exempt(io-adapter): Production Node 22 / Bun 1.4 CLI entrypoint with lazy command imports and clean signal cancellation.
import { EXIT_CANCELLED, EXIT_OK, EXIT_USAGE, formatCommandHelp, formatHelp, getCliVersion, parseCliArgs, type ParsedCli } from "./cli-args"

const dispatch = async (cli: ParsedCli, signal: AbortSignal): Promise<number> => {
  if (cli.help) {
    process.stdout.write(formatCommandHelp(cli.command))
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
      return (await import("./commands-verify")).runCheckCommand(cli, signal)
    case "prove":
      return (await import("./commands-verify")).runProveCommand(cli, signal)
    case "fuzz":
      return (await import("./commands-extra")).runFuzzCommand(cli)
    case "diff":
      return (await import("./commands-extra")).runDiffCommand(cli)
    case "crawl":
      return (await import("./commands-extra")).runCrawlCommand(cli, signal)
    case "doctor":
      return (await import("./commands-doctor")).runDoctorCommand(cli)
    case "statechart":
      return (await import("./commands")).runStatechartCommand(cli)
    case "replay":
      return (await import("./commands")).runReplayCommand(cli)
    case "rules":
      return (await import("./commands")).runRulesCommand(cli)
    case "explain":
      return (await import("./commands")).runExplainCommand(cli)
    case "init":
      return (await import("./commands")).runInitCommand(cli)
    case "skill":
      return (await import("./commands")).runSkillCommand(cli)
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

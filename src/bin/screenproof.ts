// Production Node 22 / Bun 1.4 CLI entrypoint with single-command shorthand dispatch and signal cancellation.
import { finishCommand } from "./solver-shutdown"
import { existsSync } from "node:fs"
import { EXIT_CANCELLED, EXIT_OK, EXIT_USAGE, formatCommandHelp, formatHelp, getCliVersion, KNOWN_COMMANDS, parseCliArgs, type ParsedCli } from "./cli-args"

const KNOWN_COMMAND_SET: ReadonlySet<string> = new Set(KNOWN_COMMANDS)

const looksLikePath = (arg: string): boolean => arg === "." || arg === ".." || arg.includes("/") || arg.includes("\\") || /\.[A-Za-z0-9]+$/.test(arg) || existsSync(arg)

const dispatch = async (cli: ParsedCli, signal: AbortSignal): Promise<number> => {
  if (cli.help) {
    process.stdout.write(formatCommandHelp(cli.command))
    return EXIT_OK
  }
  if (cli.version) {
    process.stdout.write(`${getCliVersion()}\n`)
    return EXIT_OK
  }
  if (cli.command === undefined) {
    if (cli.crawl !== undefined) {
      return (await import("./commands-verify")).runCheckCommand({ ...cli, command: "check", positionals: [] }, signal)
    }
    process.stdout.write(formatHelp())
    return EXIT_OK
  }
  if (!KNOWN_COMMAND_SET.has(cli.command)) {
    if (looksLikePath(cli.command)) {
      return (await import("./commands-verify")).runCheckCommand({ ...cli, command: "check", positionals: [cli.command, ...cli.positionals] }, signal)
    }
    process.stderr.write(`Unknown command "${cli.command}".\n\n${formatHelp()}`)
    return EXIT_USAGE
  }
  switch (cli.command) {
    case "check":
      return (await import("./commands-verify")).runCheckCommand(cli, signal)
    case "prove":
      return (await import("./commands-verify")).runProveCommand(cli, signal)
    case "contracts":
      return (await import("./contracts-cmd")).runContractsCommand(cli, signal)
    case "guard":
      return (await import("./guard-cmd")).runGuardCommand(cli)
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

main().then(finishCommand, (err: unknown) => {
  process.stderr.write(`${err instanceof Error ? err.message : String(err)}\n`)
  return finishCommand(EXIT_USAGE)
})

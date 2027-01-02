import type { ReceiptFinding } from "../receipt"
import { applyAutofixes } from "../verify/autofix"
import type { ParsedCli } from "./cli-args"

/** Resolve the whole file plan, even when a formatter only displays its first few findings. */
export const plannedKeys = async (findings: readonly ReceiptFinding[], baseDir: string | undefined): Promise<ReadonlySet<string>> =>
  baseDir === undefined
    ? new Set()
    : (
        await applyAutofixes(
          findings.filter((f) => f.severity !== "inconclusive"),
          { baseDir, dryRun: true }
        )
      ).fixableKeys

// Output is a POSIX shell command. Repository paths and glob patterns may
// contain whitespace, apostrophes, dollar signs and shell metacharacters.
const quote = (word: string) => (/^[A-Za-z0-9_.,+=@%:/-]+$/.test(word) ? word : "'" + word.replaceAll("'", "'\\''") + "'")
export const pathArgument = (path: string) => quote(path.startsWith("-") ? "./" + path : path)

/** Retain the caller's selection and limit --fix to actual, validated rule IDs. */
export const fixCommand = (target: string, rules: readonly string[], cli?: ParsedCli): string => {
  const args: string[] = []
  if (cli) {
    if (cli.noConfig) args.push("--no-config")
    else if (cli.config !== undefined) args.push("--config", cli.config)
    if (cli.profile !== "standard") args.push("--profile", cli.profile)
    if (cli.changed) args.push("--changed")
    if (cli.staged) args.push("--staged")
    if (cli.since !== undefined) args.push("--since", cli.since)
    if (cli.library) args.push("--library")
    if (cli.baseline !== undefined) args.push("--baseline", cli.baseline)
    for (const step of cli.skip) args.push("--skip", step)
  }
  for (const id of new Set(rules)) args.push("--rule", id)
  return ["screenproof", "check", pathArgument(target), ...args.map(quote), "--fix"].join(" ")
}

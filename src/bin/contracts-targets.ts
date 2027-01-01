import { createHash } from "node:crypto"
import { readFile, realpath, stat } from "node:fs/promises"
import { dirname, isAbsolute, relative, resolve, sep } from "node:path"
import { languageOf } from "../lang/registry"
import { isScriptFile } from "../verify/script-files"
import { parseTimeoutFlag } from "../verify/timeouts"
import type { ParsedCli } from "./cli-args"

export const MAX_TIMER_MS = 2_147_483_647

export interface ContractTarget {
  readonly filePath: string
  readonly absolutePath: string
  readonly manifestLine?: number
  readonly timeoutMs?: number
  readonly isolateAssertions: boolean
  readonly error?: string
}

interface TargetInput {
  readonly path: string
  readonly manifestLine?: number
  readonly timeoutMs?: number
  readonly isolateAssertions?: boolean
}

export interface ContractShard {
  readonly index: number
  readonly total: number
}

export const contractDisplayPath = (root: string, path: string): string => relative(root, path).split(sep).join("/") || "."
export const isWithinContractRoot = (root: string, path: string): boolean => {
  const name = relative(root, path)
  return name !== ".." && !name.startsWith(`..${sep}`) && !isAbsolute(name)
}

export const parseContractShard = (raw: string | undefined): ContractShard => {
  if (raw === undefined) return { index: 1, total: 1 }
  const match = /^([1-9]\d*)\/([1-9]\d*)$/.exec(raw)
  const index = Number(match?.[1])
  const total = Number(match?.[2])
  if (!Number.isSafeInteger(index) || !Number.isSafeInteger(total) || index > total) {
    throw new Error(`Invalid --shard ${JSON.stringify(raw)}. Use INDEX/TOTAL with 1 <= INDEX <= TOTAL.`)
  }
  return { index, total }
}

export const includesContractShard = (shard: ContractShard, filePath: string): boolean => {
  if (shard.total === 1) return true
  const hash = createHash("sha256").update(filePath).digest().readBigUInt64BE()
  return hash % BigInt(shard.total) === BigInt(shard.index - 1)
}

const describeTarget = (manifest: string | undefined, line: number | undefined, path: string): string =>
  manifest === undefined ? JSON.stringify(path) : `${manifest}:${line ?? 1} (${JSON.stringify(path)})`

const parseManifest = (manifest: string, content: string): readonly TargetInput[] => {
  const inputs: TargetInput[] = []
  for (const [index, raw] of content.split(/\r?\n/).entries()) {
    const text = raw.trim()
    if (text === "" || text.startsWith("#")) continue
    const line = index + 1
    const parts = /^("(?:[^"\\]|\\.)*"|[^"\s]+)(?:\s+(.*))?$/.exec(text)
    if (parts === null) throw new Error(`${manifest}:${line} Invalid entry. Use FILE [SECONDS] [--isolate-assertions].`)
    const token = parts[1]!
    let path = token
    if (token.startsWith('"')) {
      try {
        path = JSON.parse(token) as string
      } catch {
        throw new Error(`${manifest}:${line} Invalid double-quoted path. Use JSON string escapes.`)
      }
    }
    const flags = parts[2]?.split(/\s+/) ?? []
    const seconds = flags[0] !== undefined && /^[1-9]\d*$/.test(flags[0]) ? flags.shift() : undefined
    const timeoutMs = seconds === undefined ? undefined : parseTimeoutFlag(`${seconds}s`)
    if (seconds !== undefined && (timeoutMs === undefined || timeoutMs > MAX_TIMER_MS)) throw new Error(`${manifest}:${line} Timeout is out of range.`)
    if (flags.length > 1 || (flags.length === 1 && flags[0] !== "--isolate-assertions")) {
      throw new Error(`${manifest}:${line} Invalid entry. After FILE, use optional positive SECONDS and --isolate-assertions.`)
    }
    inputs.push({ path, manifestLine: line, isolateAssertions: flags.length === 1, ...(timeoutMs !== undefined ? { timeoutMs } : {}) })
  }
  if (inputs.length === 0) throw new Error(`${manifest} has no TypeScript files or JavaScript files.`)
  return inputs
}

const validateTarget = async (target: ContractTarget, root: string, isManifest: boolean): Promise<ContractTarget> => {
  try {
    const absolutePath = await realpath(target.absolutePath)
    if (isManifest && !isWithinContractRoot(root, absolutePath)) return { ...target, error: "The symlink resolves outside the manifest directory." }
    if (!(await stat(absolutePath)).isFile()) return { ...target, error: "Expected a regular source file." }
    if (!isScriptFile(absolutePath)) return { ...target, error: "The resolved file must be a TypeScript or JavaScript implementation." }
    return { ...target, absolutePath }
  } catch (error: unknown) {
    const code = (error as NodeJS.ErrnoException).code
    return {
      ...target,
      error:
        code === "ENOENT" || code === "ENOTDIR"
          ? `${languageOf(target.filePath)?.displayName ?? "Source"} file does not exist.`
          : `Cannot access source file${code ? ` (${code})` : ""}.`,
    }
  }
}

const rejectDuplicateTargets = (targets: readonly ContractTarget[], manifest: string | undefined): void => {
  const seen = new Map<string, ContractTarget>()
  for (const target of targets) {
    const first = seen.get(target.absolutePath)
    if (first !== undefined) {
      const current = describeTarget(manifest, target.manifestLine, target.filePath)
      const previous = describeTarget(manifest, first.manifestLine, first.filePath)
      throw new Error(`Duplicate contract target ${current}. First listed at ${previous}.`)
    }
    seen.set(target.absolutePath, target)
  }
}

export const resolveContractTargets = async (
  cli: ParsedCli,
  signal: AbortSignal
): Promise<{
  readonly rootDir: string
  readonly targets: readonly ContractTarget[]
}> => {
  const manifest = cli.manifest
  if (manifest === undefined && cli.positionals.length === 0) throw new Error("Supply TypeScript or JavaScript files, or use --manifest FILE.")
  if (manifest === undefined && cli.coverage?.length) throw new Error("--coverage requires --manifest.")
  if (manifest === "") throw new Error("--manifest requires a file path.")

  const rootDir = await realpath(manifest === undefined ? process.cwd() : dirname(resolve(manifest)))
  let inputs: readonly TargetInput[]
  if (manifest === undefined) inputs = cli.positionals.map((path) => ({ path }))
  else {
    if (!(await stat(manifest)).isFile()) throw new Error(`${manifest} must be a manifest file.`)
    inputs = parseManifest(manifest, await readFile(manifest, { encoding: "utf8", signal }))
  }

  const targets = inputs.map((input): ContractTarget => {
    const label = describeTarget(manifest, input.manifestLine, input.path)
    const path = manifest === undefined ? input.path : input.path.replaceAll("\\", "/")
    const absolutePath = resolve(rootDir, path)
    if ([...path].some((char) => char.charCodeAt(0) < 32 || char.charCodeAt(0) === 127) || !isScriptFile(path)) {
      throw new Error(`${label} must name a TypeScript or JavaScript implementation (.ts, .tsx, .mts, .cts, .js, .jsx, .mjs or .cjs).`)
    }
    if (manifest !== undefined && (isAbsolute(path) || /^[A-Za-z]:/.test(path) || !isWithinContractRoot(rootDir, absolutePath))) {
      throw new Error(`${label} must be a path inside the manifest directory.`)
    }
    return {
      filePath: contractDisplayPath(rootDir, absolutePath),
      absolutePath,
      isolateAssertions: cli.isolateAssertions === true || input.isolateAssertions === true,
      ...(input.manifestLine !== undefined ? { manifestLine: input.manifestLine } : {}),
      ...(input.timeoutMs !== undefined ? { timeoutMs: input.timeoutMs } : {}),
    }
  })
  const validated = await Promise.all(targets.map((target) => validateTarget(target, rootDir, manifest !== undefined)))
  rejectDuplicateTargets(validated, manifest)
  return { rootDir, targets: validated }
}

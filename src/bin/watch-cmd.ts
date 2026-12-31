// lemmascript-exempt(io-adapter): Debounced `--watch` loop for `screenproof check` reusing a shared `VcCache` until SIGINT/SIGTERM.
import { watch, type FSWatcher } from "node:fs"
import { EXIT_CANCELLED } from "./cli-args"

const IGNORED_PATH_RE = /(?:^|[/\\])(?:\.git|node_modules|dist|\.screenproof-cache|\.cache|coverage|\.next|build|out)(?:[/\\]|$)/
const WATCH_EXT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs|vue|svelte|css|scss|html?|json|jsonc|contract)$/i
const DEFAULT_DEBOUNCE_MS = 180

export interface WatchLoopOptions {
  readonly rootDir: string
  readonly signal: AbortSignal
  readonly debounceMs?: number
  readonly onRun: () => Promise<number>
}

const shouldTriggerForFile = (fileName: string | Buffer | null | undefined): boolean => {
  if (fileName === null || fileName === undefined) return true
  const raw = String(fileName)
  if (IGNORED_PATH_RE.test(raw)) return false
  return WATCH_EXT_RE.test(raw)
}

const openWatcher = (rootDir: string, onEvent: (fileName: string | Buffer | null) => void): FSWatcher | undefined => {
  try {
    return watch(rootDir, { recursive: true }, (_event, fileName) => onEvent(fileName))
  } catch {
    try {
      return watch(rootDir, (_event, fileName) => onEvent(fileName))
    } catch {
      return undefined
    }
  }
}

/** Run an initial check pass, then watch `rootDir` with debounced re-runs until `signal` aborts. */
export const runWatchLoop = async (opts: WatchLoopOptions): Promise<number> => {
  const debounceMs = opts.debounceMs ?? DEFAULT_DEBOUNCE_MS
  await opts.onRun()
  if (opts.signal.aborted) return EXIT_CANCELLED
  process.stderr.write(`Watching ${opts.rootDir} for changes (Ctrl+C to stop)...\n`)
  return new Promise<number>((resolve) => {
    let timer: ReturnType<typeof setTimeout> | undefined
    let running = false
    let pending = false
    const execute = async (): Promise<void> => {
      if (opts.signal.aborted) return
      running = true
      pending = false
      process.stderr.write("\nChange detected; re-running screenproof check...\n")
      await opts.onRun()
      running = false
      if (pending && !opts.signal.aborted) void execute()
    }
    const schedule = (fileName: string | Buffer | null): void => {
      if (!shouldTriggerForFile(fileName)) return
      if (timer !== undefined) clearTimeout(timer)
      timer = setTimeout(() => {
        if (running) pending = true
        else void execute()
      }, debounceMs)
    }
    const watcher = openWatcher(opts.rootDir, schedule)
    const cleanup = (): void => {
      if (timer !== undefined) clearTimeout(timer)
      watcher?.close()
      resolve(EXIT_CANCELLED)
    }
    opts.signal.addEventListener("abort", cleanup, { once: true })
  })
}

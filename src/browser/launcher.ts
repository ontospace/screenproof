// Dual-engine pure-CDP launcher for blood-browser and Chromium with capability negotiation and gap routing.
import { spawn, type ChildProcess } from "node:child_process"
import { accessSync, constants, existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, type Dirent } from "node:fs"
import { homedir, tmpdir } from "node:os"
import { delimiter, join } from "node:path"
import { CdpError, connectCdpPage, type CdpPage } from "./cdp-client"

export type BrowserEngineMode = "auto" | "blood" | "chromium"
export type LaunchedEngineKind = "blood-browser" | "chromium"
export type BrowserCapabilityGap = "page-scale-factor" | "layout-shift" | "vision-deficiency" | "dom-snapshot" | "scrolled-node-location" | "cross-tab-broadcast" | "strict-layout"

/** Documented upstream issue references for each `blood-browser` gap. */
export const BLOOD_BROWSER_GAP_REGISTRY: Readonly<Record<BrowserCapabilityGap, { readonly issue: string; readonly method: string; readonly reason: string }>> = {
  "page-scale-factor": { issue: "#1085", method: "Emulation.setPageScaleFactor", reason: "blood-browser does not support non-unit page scale factors." },
  "layout-shift": { issue: "#1086", method: "PerformanceObserver(layout-shift)", reason: "blood-browser does not emit layout-shift performance entries." },
  "vision-deficiency": { issue: "#1087", method: "Emulation.setEmulatedVisionDeficiency", reason: "blood-browser does not support emulated vision deficiencies." },
  "dom-snapshot": { issue: "#1088", method: "DOMSnapshot.captureSnapshot", reason: "blood-browser does not implement DOMSnapshot.captureSnapshot." },
  "scrolled-node-location": { issue: "#1077", method: "DOM.getNodeForLocation", reason: "blood-browser hit-testing can diverge when the page is scrolled." },
  "cross-tab-broadcast": { issue: "#965", method: "BroadcastChannel", reason: "blood-browser does not propagate cross-tab BroadcastChannel messages." },
  "strict-layout": { issue: "strict-layout", method: "--strict-layout", reason: "Strict Blink layout parity mode requires Chromium." },
}

/** Standard contract returned when Chromium is required but unavailable (never silently passes). */
export interface SkippedNeedsChromiumResult {
  readonly status: "skipped-needs-chromium"
  readonly engine: "none"
  readonly reason: string
  readonly gaps: readonly BrowserCapabilityGap[]
  readonly hint: "Set CHROME_PATH or install Chromium / blood-browser"
  readonly exitCodeHint: 2
}

/** Probed runtime CDP capabilities for a live session. */
export interface BrowserCapabilities {
  readonly domSnapshot: boolean
  readonly pageScaleFactor: boolean
  readonly visionDeficiency: boolean
  readonly bloodCheckpoint: boolean
  readonly computedStyleForNode: boolean
  readonly layoutShift: boolean
}

/** Active launched browser session with guaranteed process and temp-dir cleanup. */
export interface BrowserSession {
  readonly status: "ready"
  readonly engine: LaunchedEngineKind
  readonly binaryPath: string
  readonly wsUrl: string
  readonly port: number
  readonly host: string
  readonly pid: number | undefined
  readonly userDataDir: string
  readonly capabilities: BrowserCapabilities
  readonly page: CdpPage
  readonly close: () => Promise<void>
}

export type LaunchBrowserResult = BrowserSession | SkippedNeedsChromiumResult

/** Options for launching a dual-engine pure-CDP session. */
export interface LaunchBrowserOptions {
  readonly engine?: BrowserEngineMode
  readonly strictLayout?: boolean
  readonly requiredGaps?: readonly BrowserCapabilityGap[]
  readonly bloodBinary?: string
  readonly chromiumPath?: string
  readonly chromiumSearchDirs?: readonly string[]
  readonly skipSystemChrome?: boolean
  readonly allowRemoteBlood?: boolean
  readonly host?: string
  readonly token?: string
  readonly startupTimeoutMs?: number
  readonly extraArgs?: readonly string[]
}

const LOOPBACK_HOSTS = new Set(["127.0.0.1", "localhost", "::1"])
const CHROMIUM_EXEC_NAMES = new Set(["chrome-headless-shell", "chrome", "chromium", "chromium-browser", "google-chrome", "Google Chrome"])
const WS_URL_RE = /DevTools listening on (ws:\/\/[^\s]+)/i
const DEFAULT_STARTUP_TIMEOUT_MS = 25_000
const PROCESS_KILL_GRACE_MS = 1500
const DEVTOOLS_POLL_INTERVAL_MS = 40
const MAX_OUTPUT_SNIPPET = 400
const CHROMIUM_SCAN_DEPTH = 3

const isExecutable = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.X_OK)
    return true
  } catch {
    return false
  }
}

const findInPath = (name: string): string | undefined => {
  for (const dir of (process.env.PATH ?? "").split(delimiter)) {
    if (dir.length > 0 && isExecutable(join(dir, name))) return join(dir, name)
  }
  return undefined
}

const scanDirForChromium = (dir: string, depth: number): string | undefined => {
  if (depth < 0 || !existsSync(dir)) return undefined
  let entries: Dirent[]
  try {
    entries = readdirSync(dir, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))
  } catch {
    return undefined
  }
  for (const entry of entries) {
    const full = join(dir, entry.name)
    if (entry.isFile() && CHROMIUM_EXEC_NAMES.has(entry.name) && isExecutable(full)) return full
  }
  for (const entry of entries) {
    if (!entry.isDirectory()) continue
    const found = scanDirForChromium(join(dir, entry.name), depth - 1)
    if (found !== undefined) return found
  }
  return undefined
}

/** Locate the `blood-browser` binary from explicit options, env, local bin, or PATH. */
export const findBloodBrowserBinary = (options: Pick<LaunchBrowserOptions, "bloodBinary"> = {}): string | undefined => {
  const candidates = [options.bloodBinary, process.env.BLOOD_BROWSER_PATH, join(homedir(), ".local", "bin", "blood-browser"), findInPath("blood-browser")]
  return candidates.find((c) => c !== undefined && c.length > 0 && isExecutable(c))
}

/** Locate Chromium from `CHROME_PATH`, local browser cache dirs, and system Chrome installations. */
export const findChromiumBinary = (options: Pick<LaunchBrowserOptions, "chromiumPath" | "chromiumSearchDirs" | "skipSystemChrome"> = {}): string | undefined => {
  if (options.chromiumPath !== undefined && isExecutable(options.chromiumPath)) return options.chromiumPath
  const envChrome = options.chromiumSearchDirs === undefined ? process.env.CHROME_PATH : undefined
  if (envChrome !== undefined && envChrome.length > 0 && isExecutable(envChrome)) return envChrome
  const cacheRoots =
    options.chromiumSearchDirs !== undefined
      ? [...options.chromiumSearchDirs]
      : [
          process.env.E2E_BROWSERS_PATH ?? "",
          process.env.XDG_CACHE_HOME !== undefined ? join(process.env.XDG_CACHE_HOME, "e2e", "browsers") : "",
          join(homedir(), "Library", "Caches", "e2e", "browsers"),
          join(homedir(), ".cache", "e2e", "browsers"),
        ].filter((p) => p.length > 0)
  for (const root of cacheRoots) {
    const found = scanDirForChromium(root, CHROMIUM_SCAN_DEPTH)
    if (found !== undefined) return found
  }
  if (options.skipSystemChrome === true) return undefined
  const systemPaths = [
    "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
    "/Applications/Chromium.app/Contents/MacOS/Chromium",
    "/usr/bin/google-chrome",
    "/usr/bin/chromium",
    "/usr/bin/chromium-browser",
    findInPath("google-chrome"),
    findInPath("chromium"),
  ]
  return systemPaths.find((c) => c !== undefined && isExecutable(c))
}

/** Decide whether requested engine/gaps must route to Chromium. */
export const getRoutingGaps = (options: Pick<LaunchBrowserOptions, "strictLayout" | "requiredGaps"> = {}): BrowserCapabilityGap[] => {
  const gaps = new Set<BrowserCapabilityGap>(options.requiredGaps ?? [])
  if (options.strictLayout === true) gaps.add("strict-layout")
  return [...gaps]
}

const makeSkippedResult = (reason: string, gaps: readonly BrowserCapabilityGap[]): SkippedNeedsChromiumResult => ({
  status: "skipped-needs-chromium",
  engine: "none",
  reason,
  gaps,
  hint: "Set CHROME_PATH or install Chromium / blood-browser",
  exitCodeHint: 2,
})

const waitForDevToolsEndpoint = async (proc: ChildProcess, userDataDir: string, host: string, timeoutMs: number): Promise<{ readonly wsUrl: string; readonly port: number }> => {
  const activePortFile = join(userDataDir, "DevToolsActivePort")
  let output = ""
  const onData = (chunk: Buffer): void => {
    output += chunk.toString("utf8")
  }
  proc.stdout?.on("data", onData)
  proc.stderr?.on("data", onData)
  let exitError: Error | undefined
  const onExit = (code: number | null, signal: NodeJS.Signals | null): void => {
    exitError = new Error(`Browser exited early (code=${code ?? "null"}, signal=${signal ?? "null"}). Output: ${output.trim().slice(0, MAX_OUTPUT_SNIPPET)}`)
  }
  proc.once("exit", onExit)
  const deadline = Date.now() + timeoutMs
  try {
    while (Date.now() < deadline) {
      if (exitError !== undefined) throw exitError
      if (existsSync(activePortFile)) {
        const lines = readFileSync(activePortFile, "utf8").trim().split(/\r?\n/)
        const portNum = Number(lines[0])
        const wsPath = lines[1] ?? ""
        if (Number.isInteger(portNum) && portNum > 0 && wsPath.startsWith("/")) {
          const urlHost = host.includes(":") && !host.startsWith("[") ? `[${host}]` : host
          return { wsUrl: `ws://${urlHost}:${portNum}${wsPath}`, port: portNum }
        }
      }
      const match = WS_URL_RE.exec(output)
      if (match?.[1] !== undefined) {
        return { wsUrl: match[1], port: Number(new URL(match[1]).port) }
      }
      await new Promise<void>((resolve) => {
        setTimeout(resolve, DEVTOOLS_POLL_INTERVAL_MS)
      })
    }
    throw new CdpError(`Timed out waiting for DevTools endpoint after ${timeoutMs}ms. Output: ${output.trim().slice(0, MAX_OUTPUT_SNIPPET)}`)
  } finally {
    proc.off("exit", onExit)
    proc.stdout?.off("data", onData)
    proc.stderr?.off("data", onData)
  }
}

const probeOk = async (fn: () => Promise<unknown>): Promise<boolean> => {
  try {
    await fn()
    return true
  } catch {
    return false
  }
}

/** Negotiate live CDP domain and method capabilities for an attached page session. */
export const probeCapabilities = async (page: CdpPage, engine: LaunchedEngineKind): Promise<BrowserCapabilities> => {
  const [domSnapshot, computedStyleForNode, layoutShift] = await Promise.all([
    probeOk(() => page.send("DOMSnapshot.captureSnapshot", { computedStyles: [] })),
    probeOk(async () => {
      const doc = await page.send("DOM.getDocument", {})
      const root = doc.root as { nodeId?: number } | undefined
      if (typeof root?.nodeId !== "number") throw new Error("Missing root nodeId")
      const html = await page.send("DOM.querySelector", { nodeId: root.nodeId, selector: "html" })
      const targetNodeId = typeof html.nodeId === "number" && html.nodeId > 0 ? html.nodeId : root.nodeId
      await page.send("CSS.getComputedStyleForNode", { nodeId: targetNodeId })
    }),
    probeOk(async () => {
      const supported = await page.evaluate<boolean>(
        `Boolean(typeof PerformanceObserver === "function" && Array.isArray(PerformanceObserver.supportedEntryTypes) && PerformanceObserver.supportedEntryTypes.includes("layout-shift"))`
      )
      if (!supported) throw new Error("layout-shift unsupported")
    }),
  ])
  const pageScaleFactor = await probeOk(async () => {
    await page.send("Emulation.setPageScaleFactor", { pageScaleFactor: 2 })
    await page.send("Emulation.setPageScaleFactor", { pageScaleFactor: 1 })
  })
  const visionDeficiency = await probeOk(async () => {
    await page.send("Emulation.setEmulatedVisionDeficiency", { type: "deuteranopia" })
    await page.send("Emulation.setEmulatedVisionDeficiency", { type: "none" })
  })
  const bloodCheckpoint =
    engine === "blood-browser"
      ? await probeOk(async () => {
          await page.send("Blood.checkpoint", {})
          await page.send("Blood.restore", {})
        })
      : false
  return { domSnapshot, pageScaleFactor, visionDeficiency, bloodCheckpoint, computedStyleForNode, layoutShift }
}

const stopProcessAndCleanup = async (proc: ChildProcess, userDataDir: string): Promise<void> => {
  if (proc.exitCode === null && proc.signalCode === null) {
    await new Promise<void>((resolve) => {
      let killTimer: ReturnType<typeof setTimeout> | undefined
      const done = (): void => {
        if (killTimer !== undefined) clearTimeout(killTimer)
        resolve()
      }
      proc.once("exit", done)
      try {
        proc.kill("SIGTERM")
      } catch {
        proc.off("exit", done)
        resolve()
        return
      }
      killTimer = setTimeout(() => {
        try {
          if (proc.exitCode === null && proc.signalCode === null) proc.kill("SIGKILL")
        } catch {
          // Process exited between status check and SIGKILL.
        }
        resolve()
      }, PROCESS_KILL_GRACE_MS)
    })
  }
  try {
    rmSync(userDataDir, { recursive: true, force: true })
  } catch {
    // Best-effort cleanup of ephemeral profile directory.
  }
}

const assertBloodHostAllowed = (host: string, options: LaunchBrowserOptions): void => {
  if (!LOOPBACK_HOSTS.has(host) && options.allowRemoteBlood !== true) {
    throw new CdpError(`Refusing non-loopback blood-browser host "${host}". Pass allowRemoteBlood: true to override.`)
  }
}

const resolveEngineSelection = (
  options: LaunchBrowserOptions,
  gaps: readonly BrowserCapabilityGap[],
  host: string
): { readonly kind: "selected"; readonly engine: LaunchedEngineKind; readonly binaryPath: string } | { readonly kind: "skipped"; readonly result: SkippedNeedsChromiumResult } => {
  const requested = options.engine ?? "auto"
  const gapSummary = gaps.map((g) => `${g} (${BLOOD_BROWSER_GAP_REGISTRY[g].issue})`).join(", ")
  if (requested === "chromium" || (requested === "auto" && gaps.length > 0) || (requested === "blood" && gaps.length > 0)) {
    const chromiumBin = findChromiumBinary(options)
    if (chromiumBin === undefined) {
      const reason = gaps.length > 0 ? `Routing gaps (${gapSummary}) require Chromium.` : "Chromium engine requested but no Chromium binary was found."
      return { kind: "skipped", result: makeSkippedResult(reason, gaps) }
    }
    return { kind: "selected", engine: "chromium", binaryPath: chromiumBin }
  }
  if (requested === "blood") {
    assertBloodHostAllowed(host, options)
    const bloodBin = findBloodBrowserBinary(options)
    if (bloodBin === undefined) throw new CdpError("blood-browser binary not found. Set BLOOD_BROWSER_PATH or install blood-browser.")
    return { kind: "selected", engine: "blood-browser", binaryPath: bloodBin }
  }
  const bloodBin = findBloodBrowserBinary(options)
  if (bloodBin !== undefined) {
    assertBloodHostAllowed(host, options)
    return { kind: "selected", engine: "blood-browser", binaryPath: bloodBin }
  }
  const chromiumBin = findChromiumBinary(options)
  if (chromiumBin === undefined) return { kind: "skipped", result: makeSkippedResult("Neither blood-browser nor Chromium is installed.", gaps) }
  return { kind: "selected", engine: "chromium", binaryPath: chromiumBin }
}

type SignalCleanup = () => Promise<void>
const activeSignalCleanups = new Set<SignalCleanup>()
let signalHandlersInstalled = false
let handlingSignal = false

const uninstallSignalHandlers = (): void => {
  if (!signalHandlersInstalled) return
  signalHandlersInstalled = false
  process.off("SIGINT", onSigint)
  process.off("SIGTERM", onSigterm)
}

const runSignalCleanups = (signal: NodeJS.Signals): void => {
  if (handlingSignal) return
  handlingSignal = true
  const callbacks = [...activeSignalCleanups]
  activeSignalCleanups.clear()
  uninstallSignalHandlers()
  void Promise.allSettled(callbacks.map((fn) => fn())).finally(() => {
    handlingSignal = false
    if (process.listenerCount(signal) === 0) {
      process.kill(process.pid, signal)
    }
  })
}

const onSigint = (): void => {
  runSignalCleanups("SIGINT")
}
const onSigterm = (): void => {
  runSignalCleanups("SIGTERM")
}

const registerSignalCleanup = (cleanup: SignalCleanup): (() => void) => {
  activeSignalCleanups.add(cleanup)
  if (!signalHandlersInstalled) {
    signalHandlersInstalled = true
    process.on("SIGINT", onSigint)
    process.on("SIGTERM", onSigterm)
  }
  return () => {
    activeSignalCleanups.delete(cleanup)
    if (activeSignalCleanups.size === 0) uninstallSignalHandlers()
  }
}

/** Launch `blood-browser` or Chromium via pure CDP with ephemeral port, capability negotiation, and guaranteed teardown. */
export const launchBrowser = async (options: LaunchBrowserOptions = {}): Promise<LaunchBrowserResult> => {
  const host = options.host ?? "127.0.0.1"
  const selection = resolveEngineSelection(options, getRoutingGaps(options), host)
  if (selection.kind === "skipped") return selection.result

  const { engine: selectedEngine, binaryPath } = selection
  const userDataDir = mkdtempSync(join(tmpdir(), `screenproof-${selectedEngine === "blood-browser" ? "blood" : "chromium"}-`))
  const args =
    selectedEngine === "blood-browser"
      ? ["serve", "--cdp", "--port=0", `--host=${host}`, `--user-data-dir=${userDataDir}`, ...(options.extraArgs ?? [])]
      : [
          "--headless=new",
          "--disable-gpu",
          "--no-sandbox",
          "--disable-dev-shm-usage",
          "--remote-debugging-port=0",
          `--remote-debugging-address=${host}`,
          `--user-data-dir=${userDataDir}`,
          ...(options.extraArgs ?? []),
          "about:blank",
        ]
  const env =
    selectedEngine === "blood-browser" && options.allowRemoteBlood === true && options.token !== undefined ? { ...process.env, BLOOD_BROWSER_TOKEN: options.token } : process.env

  const proc = spawn(binaryPath, args, { stdio: ["ignore", "pipe", "pipe"], env })
  let closed = false
  let activePage: CdpPage | undefined

  const close = async (): Promise<void> => {
    if (closed) return
    closed = true
    unregisterSignalCleanup()
    if (activePage !== undefined) await activePage.client.close()
    await stopProcessAndCleanup(proc, userDataDir)
  }
  const unregisterSignalCleanup = registerSignalCleanup(close)

  try {
    const { wsUrl, port } = await waitForDevToolsEndpoint(proc, userDataDir, host, options.startupTimeoutMs ?? DEFAULT_STARTUP_TIMEOUT_MS)
    activePage = await connectCdpPage(wsUrl)
    const capabilities = await probeCapabilities(activePage, selectedEngine)
    return { status: "ready", engine: selectedEngine, binaryPath, wsUrl, port, host, pid: proc.pid, userDataDir, capabilities, page: activePage, close }
  } catch (error) {
    await close()
    throw error
  }
}

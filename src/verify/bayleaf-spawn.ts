// lemmascript-exempt(io-adapter): Process-group spawn and clean tree termination helper for native bayleaf CLI invocations.
import { spawn, type ChildProcess } from "node:child_process"
import { killChildCleanly } from "./smt-pool"

const CLOSE_GRACE_MS = 300
const FORCE_GRACE_MS = 250

const killGroup = (pid: number, sig: NodeJS.Signals): boolean => {
  try {
    process.kill(-pid, sig)
    return true
  } catch {
    return false
  }
}

const scheduleGroupKill = (pid: number): void => {
  const timer = setTimeout(() => {
    killGroup(pid, "SIGKILL")
  }, FORCE_GRACE_MS)
  timer.unref?.()
}

const destroyStdio = (child: ChildProcess): void => {
  child.stdout?.destroy()
  child.stderr?.destroy()
}

/** Terminate a child process and its POSIX process group cleanly when spawned detached. */
export const killProcessTree = (child: ChildProcess, forceKill = false): void => {
  if (process.platform === "win32" || child.pid === undefined) {
    killChildCleanly(child, forceKill)
    return
  }
  const sig: NodeJS.Signals = forceKill ? "SIGKILL" : "SIGTERM"
  if (!killGroup(child.pid, sig)) {
    killChildCleanly(child, forceKill)
    return
  }
  if (!forceKill) scheduleGroupKill(child.pid)
}

export interface NativeSpawnResult {
  readonly stdout: string
  readonly stderr: string
  readonly code: number | null
  readonly timedOut: boolean
  readonly aborted: boolean
}

const attachOutput = (child: ChildProcess, onChunk: (isErr: boolean, chunk: string) => void): void => {
  child.stdout?.setEncoding("utf8").on("data", (c: string) => onChunk(false, c))
  child.stderr?.setEncoding("utf8").on("data", (c: string) => onChunk(true, c))
}

/** Spawn native `bayleaf` detached so timeout/abort kills any solver child processes cleanly. */
export const spawnNativeBayleaf = (
  bin: string,
  args: readonly string[],
  timeoutMs: number,
  signal: AbortSignal | undefined,
  activeChildren: Set<ChildProcess>,
  ensureExitHook: () => void
): Promise<NativeSpawnResult> => {
  ensureExitHook()
  return new Promise((resolve) => {
    let stdout = "",
      stderr = "",
      timedOut = false,
      aborted = false,
      settled = false
    let exitCap: ReturnType<typeof setTimeout> | undefined
    const child = spawn(bin, [...args], { stdio: ["ignore", "pipe", "pipe"], detached: process.platform !== "win32" })
    activeChildren.add(child)
    const finish = (code: number | null): void => {
      if (settled) return
      settled = true
      clearTimeout(timer)
      if (exitCap !== undefined) clearTimeout(exitCap)
      signal?.removeEventListener("abort", onAbort)
      activeChildren.delete(child)
      resolve({ stdout, stderr, code, timedOut, aborted })
    }
    const scheduleClose = (code: number | null): void => {
      if (settled || exitCap !== undefined) return
      exitCap = setTimeout(() => finish(code), CLOSE_GRACE_MS)
      exitCap.unref?.()
    }
    const terminate = (): void => {
      killProcessTree(child)
      destroyStdio(child)
      scheduleClose(child.exitCode)
    }
    const onAbort = (): void => {
      aborted = true
      terminate()
    }
    const timer = setTimeout(
      () => {
        timedOut = true
        terminate()
      },
      Math.max(10, timeoutMs)
    )
    timer.unref?.()
    if (signal?.aborted) onAbort()
    else signal?.addEventListener("abort", onAbort, { once: true })
    attachOutput(child, (isErr, chunk) => {
      if (isErr) stderr += chunk
      else stdout += chunk
    })
    child.on("error", () => finish(null))
    child.on("exit", (code) => {
      exitCap = setTimeout(() => finish(code), CLOSE_GRACE_MS)
      exitCap.unref?.()
    })
    child.on("close", (code) => finish(code))
  })
}

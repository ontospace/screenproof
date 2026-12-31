// lemmascript-exempt(test-harness): Stress tests for CLI --fix --dry-run idempotency and SIGINT cancellation with zero orphaned children.
import { afterEach, describe, expect, test } from "bun:test"
import { spawn, spawnSync } from "node:child_process"
import { createHash } from "node:crypto"
import { existsSync, mkdtempSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, relative, resolve } from "node:path"

const ROOT = resolve(import.meta.dir, "../..")
const CLI_PATH = join(ROOT, "src/bin/screenproof.ts")

const tempDirs: string[] = []
const makeTempDir = (): string => {
  const dir = mkdtempSync(join(tmpdir(), "screenproof-stress-cli-"))
  tempDirs.push(dir)
  return dir
}

afterEach(() => {
  while (tempDirs.length > 0) {
    const dir = tempDirs.pop()
    if (dir !== undefined) rmSync(dir, { recursive: true, force: true })
  }
})

const snapshotTree = (rootDir: string): Record<string, string> => {
  const entries: Record<string, string> = {}
  const walk = (dir: string): void => {
    const names = readdirSync(dir).sort()
    for (const name of names) {
      const full = join(dir, name)
      const st = statSync(full)
      if (st.isDirectory()) {
        walk(full)
      } else {
        const digest = createHash("sha256").update(readFileSync(full)).digest("hex")
        entries[relative(rootDir, full)] = digest
      }
    }
  }
  walk(rootDir)
  return entries
}

const listChildPids = (parentPid: number): number[] => {
  const res = spawnSync("pgrep", ["-P", String(parentPid)], { encoding: "utf8" })
  if (res.status !== 0 || !res.stdout.trim()) return []
  return res.stdout
    .trim()
    .split(/\s+/)
    .map((raw) => Number(raw))
    .filter((n) => Number.isInteger(n) && n > 0)
}

const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0)
    return true
  } catch {
    return false
  }
}

const makeMachineSource = (index: number): string => `
type State = { count: number; max: number; step: number }
type Msg = { kind: "inc" } | { kind: "dec" } | { kind: "reset" }

export const init = (): State => ({ count: 0, max: ${10 + index}, step: ${1 + (index % 3)} })

export const update = (state: State, msg: Msg) => {
  if (msg.kind === "inc") {
    const next = state.count + state.step
    return { state: { ...state, count: next <= state.max ? next : state.max } }
  }
  if (msg.kind === "dec") {
    const next = state.count - state.step
    return { state: { ...state, count: next >= 0 ? next : 0 } }
  }
  return { state: { ...state, count: 0 } }
}

export const invariant = (state: State): boolean =>
  state.max >= 0 && state.step >= 1 && state.count >= 0 && state.count <= state.max
`

describe("stress: CLI safety (--fix --dry-run idempotency and SIGINT cancellation)", () => {
  test("check --fix --dry-run is idempotent and performs zero file mutations", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "screenproof.config.json"), `${JSON.stringify({ extends: ["recommended"] }, null, 2)}\n`, "utf8")
    writeFileSync(join(dir, "App.tsx"), 'export const App = () => <button type="button">OK</button>\n', "utf8")
    writeFileSync(join(dir, "Bad.tsx"), "export const Bad = () => <div onClick={() => {}} />\n", "utf8")
    writeFileSync(join(dir, "helper.ts"), "export const add = (a: number, b: number): number => a + b\n", "utf8")

    const before = snapshotTree(dir)

    const run1 = spawnSync(process.execPath, [CLI_PATH, "check", dir, "--fix", "--dry-run", "--json"], {
      cwd: dir,
      encoding: "utf8",
      timeout: 15_000,
    })
    const afterRun1 = snapshotTree(dir)

    const run2 = spawnSync(process.execPath, [CLI_PATH, "check", dir, "--fix", "--dry-run", "--json"], {
      cwd: dir,
      encoding: "utf8",
      timeout: 15_000,
    })
    const afterRun2 = snapshotTree(dir)

    expect(afterRun1).toEqual(before)
    expect(afterRun2).toEqual(before)
    expect(run1.status).toBe(run2.status)
    expect(run1.stderr).toContain("dry-run")
    expect(run2.stderr).toContain("dry-run")

    const receipt1 = JSON.parse(run1.stdout) as { digest: string; findings: unknown[] }
    const receipt2 = JSON.parse(run2.stdout) as { digest: string; findings: unknown[] }
    expect(receipt1.digest).toBe(receipt2.digest)
    expect(receipt1.findings).toEqual(receipt2.findings)

    const initDir = makeTempDir()
    const dryInit = spawnSync(process.execPath, [CLI_PATH, "init", initDir, "--dry-run"], {
      cwd: initDir,
      encoding: "utf8",
      timeout: 15_000,
    })
    expect(dryInit.status).toBe(0)
    expect(existsSync(join(initDir, "screenproof.config.json"))).toBe(false)
  }, 30_000)

  test("SIGINT cancels spawned prove CLI cleanly with exit code 130 and zero orphaned children", async () => {
    const dir = makeTempDir()
    for (let i = 0; i < 60; i += 1) {
      writeFileSync(join(dir, `machine-${i}.ts`), makeMachineSource(i), "utf8")
    }

    const child = spawn(process.execPath, [CLI_PATH, "prove", dir, "--max-duration", "30000", "--json"], {
      cwd: dir,
      stdio: ["ignore", "pipe", "pipe"],
    })
    const cliPid = child.pid
    expect(cliPid).toBeDefined()

    const observedDescendantPids = new Set<number>()
    let exited = false
    const exitPromise = new Promise<{ readonly code: number | null; readonly signal: NodeJS.Signals | null }>((resolve) => {
      child.once("exit", (code, signal) => {
        exited = true
        resolve({ code, signal })
      })
    })

    // Collect spawned solver child PIDs briefly before firing SIGINT.
    const probeDeadline = Date.now() + 150
    while (Date.now() < probeDeadline && !exited && cliPid !== undefined) {
      const kids = listChildPids(cliPid)
      for (const kid of kids) {
        observedDescendantPids.add(kid)
        for (const grandKid of listChildPids(kid)) observedDescendantPids.add(grandKid)
      }
      if (observedDescendantPids.size > 0) break
      await new Promise<void>((resolve) => {
        setTimeout(resolve, 20)
      })
    }

    let sentSigint = false
    if (!exited) {
      sentSigint = true
      child.kill("SIGINT")
    }

    const result = await Promise.race([
      exitPromise,
      new Promise<never>((_, reject) => {
        const t = setTimeout(() => {
          child.kill("SIGKILL")
          reject(new Error("CLI did not terminate within 5000ms after SIGINT"))
        }, 5000)
        t.unref?.()
      }),
    ])

    // Allow SIGTERM -> SIGKILL grace period (250ms in smt.ts/bayleaf.ts) to settle.
    const settleDeadline = Date.now() + 1000
    while (Date.now() < settleDeadline) {
      const anyAlive = [...observedDescendantPids].some((pid) => isPidAlive(pid))
      if (!anyAlive) break
      await new Promise<void>((resolve) => {
        setTimeout(resolve, 50)
      })
    }

    const leaked = [...observedDescendantPids].filter((pid) => isPidAlive(pid))
    expect(leaked).toEqual([])
    if (cliPid !== undefined) {
      expect(listChildPids(cliPid)).toEqual([])
    }
    expect(sentSigint).toBe(true)
    expect(result.code === 130 || result.signal === "SIGINT").toBe(true)
  }, 15_000)
})

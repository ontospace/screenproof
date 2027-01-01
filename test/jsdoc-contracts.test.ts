import { afterEach, describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { hasJsdocContractCue, verifyJsdocContracts } from "../src/verify/jsdoc-contracts"

const tempDirs: string[] = []
const makeTempDir = (prefix: string): string => {
  const dir = mkdtempSync(join(tmpdir(), prefix))
  tempDirs.push(dir)
  return dir
}

afterEach(() => {
  while (tempDirs.length > 0) {
    const dir = tempDirs.pop()
    if (dir !== undefined) rmSync(dir, { recursive: true, force: true })
  }
})

describe("jsdoc-contracts", () => {
  test("hasJsdocContractCue matches all supported tags", () => {
    expect(hasJsdocContractCue("/** @screenproof-cleanup */")).toBe(true)
    expect(hasJsdocContractCue("/** @screenproof-no-destructure */")).toBe(true)
    expect(hasJsdocContractCue("/** @screenproof-pure */")).toBe(true)
    expect(hasJsdocContractCue("/** @screenproof-invariant result >= 0 */")).toBe(true)
    expect(hasJsdocContractCue("/** normal comment */")).toBe(false)
  })

  test("@screenproof-cleanup flags leaks and accepts valid lifecycle cleanups", async () => {
    const lib = {
      path: "lib.ts",
      code: `
/**
 * Subscribe to stream and return disposer.
 * @screenproof-cleanup
 */
export function useStream(): () => void {
  return () => {}
}
`,
    }
    const bad = {
      path: "bad.ts",
      code: `
import { useStream } from "./lib"
export function leak() {
  useStream()
  const unsub = useStream()
  void unsub
}
`,
    }
    const good = {
      path: "good.ts",
      code: `
import { useStream as sub } from "./lib"
export function safeReact() {
  useEffect(() => {
    return sub()
  }, [])
}
export function safeVue() {
  const stop = sub()
  onUnmounted(() => { stop() })
}
export function safeSolid() {
  onCleanup(sub())
}
export function safeAngular(destroyRef: { onDestroy: (fn: () => void) => void }) {
  const stop = sub()
  destroyRef.onDestroy(() => { stop() })
}
export function safeFinally() {
  const stop = sub()
  try {
    return 1
  } finally {
    stop()
  }
}
export function safeUsing() {
  using stop = sub()
  return stop
}
export async function safeAwaitUsing() {
  await using stop = sub()
  return stop
}
`,
    }
    const report = await verifyJsdocContracts([lib, bad, good])
    const leaks = report.findings.filter((f) => f.code === "core/jsdoc-cleanup-leak")
    expect(leaks.length).toBe(2)
    expect(leaks.every((f) => f.location.startsWith("bad.ts:"))).toBe(true)
    expect(report.coveredRuleIds.has("core/jsdoc-cleanup-leak")).toBe(true)
  })

  test("@screenproof-no-destructure flags object and array destructuring", async () => {
    const lib = {
      path: "hooks.ts",
      code: `
/** @screenproof-no-destructure */
export const useReactiveState = () => ({ count: 0 })
/** @screenproof-no-destructure */
export const useReactiveTuple = () => [0, () => {}] as const
`,
    }
    const consumer = {
      path: "app.ts",
      code: `
import { useReactiveState, useReactiveTuple } from "./hooks"
const { count } = useReactiveState()
const [val] = useReactiveTuple()
const state = useReactiveState()
void count; void val; void state.count
`,
    }
    const report = await verifyJsdocContracts([lib, consumer])
    const hits = report.findings.filter((f) => f.code === "core/jsdoc-reactive-destructure")
    expect(hits.length).toBe(2)
    expect(hits.every((f) => f.location.startsWith("app.ts:"))).toBe(true)
  })

  test("@screenproof-pure catches global mutations and nondeterministic calls", async () => {
    const file = {
      path: "pure.ts",
      code: `
/** @screenproof-pure */
export const goodAdd = (a: number, b: number) => a + b

/** @screenproof-pure */
export function badWin() { window.title = "x" }

/** @screenproof-pure */
export function badDoc() { document.body.id = "y" }

/** @screenproof-pure */
export function badEnv() { process.env.MODE = "prod" }

/** @screenproof-pure */
export const badNow = () => Date.now()

/** @screenproof-pure */
export const badRand = () => Math.random()

/** @screenproof-pure */
export const badUuid = () => crypto.randomUUID()
`,
    }
    const report = await verifyJsdocContracts([file])
    const hits = report.findings.filter((f) => f.code === "core/jsdoc-purity-violation")
    expect(hits.length).toBe(6)
    expect(report.proved.some((p) => p.subject === "pure.ts:goodAdd")).toBe(true)
  })

  test("@screenproof-invariant verifies via Z3 and records trustBoundary when unsupported or skipped", async () => {
    const file = {
      path: "math.ts",
      code: `
/** @screenproof-invariant x >= 0 => result >= x */
export const inc = (x: number) => x + 1

/** @screenproof-invariant result > x */
export const buggySame = (x: number) => x

/** @screenproof-invariant x > 0 => result > 0 */
export function complexBody(x: number) {
  const y = x + 1
  return y
}
`,
    }
    const skipped = await verifyJsdocContracts([file], { skipSmt: true })
    expect(skipped.findings.length).toBe(0)
    expect(skipped.trustBoundary.length).toBe(3)

    const report = await verifyJsdocContracts([file])
    expect(report.trustBoundary.some((t) => t.surface.includes("complexBody"))).toBe(true)
    const smtAvailable = report.proved.some((p) => p.subject === "math.ts:inc") || report.findings.some((f) => f.code === "core/jsdoc-invariant-violation")
    if (smtAvailable) {
      expect(report.proved.some((p) => p.subject === "math.ts:inc" && p.level === "smt-proved")).toBe(true)
      expect(report.findings.some((f) => f.code === "core/jsdoc-invariant-violation" && f.location.startsWith("math.ts:"))).toBe(true)
    } else {
      expect(report.trustBoundary.length).toBe(3)
    }
  })

  test("resolves JSDoc contracts from dependency .d.ts files in node_modules", async () => {
    const root = makeTempDir("sp-dts-")
    const pkgA = join(root, "node_modules", "my-lib")
    const pkgB = join(root, "node_modules", "@acme", "reactive")
    mkdirSync(pkgA, { recursive: true })
    mkdirSync(pkgB, { recursive: true })

    writeFileSync(join(pkgA, "package.json"), JSON.stringify({ name: "my-lib", types: "index.d.ts" }), "utf8")
    writeFileSync(
      join(pkgA, "index.d.ts"),
      `
/** @screenproof-cleanup */
export declare function listenEvents(): () => void;
`,
      "utf8"
    )

    writeFileSync(join(pkgB, "package.json"), JSON.stringify({ name: "@acme/reactive", exports: { ".": { types: "./types/index.d.ts" } } }), "utf8")
    mkdirSync(join(pkgB, "types"), { recursive: true })
    writeFileSync(
      join(pkgB, "types", "index.d.ts"),
      `
/** @screenproof-no-destructure */
export declare function useStore(): { count: number };
`,
      "utf8"
    )

    const consumer = {
      path: "consumer.ts",
      code: `
import { listenEvents } from "my-lib"
import { useStore } from "@acme/reactive"
listenEvents()
const { count } = useStore()
void count
`,
    }
    const report = await verifyJsdocContracts([consumer], { rootDir: root })
    expect(report.findings.some((f) => f.code === "core/jsdoc-cleanup-leak")).toBe(true)
    expect(report.findings.some((f) => f.code === "core/jsdoc-reactive-destructure")).toBe(true)
  })
})

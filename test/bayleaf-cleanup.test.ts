import { afterEach, describe, expect, test } from "bun:test"
import { chmodSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { getActiveBayleafChildCount, proveDafnyWithBayleaf } from "../src/verify/bayleaf"

const tempDirs: string[] = []
const makeFakeBayleaf = (scriptBody: string): string => {
  const dir = mkdtempSync(join(tmpdir(), "screenproof-bayleaf-cleanup-"))
  tempDirs.push(dir)
  const binPath = join(dir, "fake-bayleaf.sh")
  writeFileSync(binPath, `#!/bin/sh\n${scriptBody}\n`, "utf8")
  chmodSync(binPath, 0o755)
  return binPath
}

afterEach(() => {
  while (tempDirs.length > 0) {
    const dir = tempDirs.pop()
    if (dir !== undefined) rmSync(dir, { recursive: true, force: true })
  }
})

const SAMPLE_DFY = "method Id(x: int) returns (y: int)\n  ensures y == x\n{\n  y := x;\n}\n"

describe("bayleaf native process-group cleanup", () => {
  test("timeout kills process group and drops active child count to 0 even when grandchild holds stdio", async () => {
    const fakeBin = makeFakeBayleaf('if [ "$1" = "--version" ]; then echo "0.0.0-fake"; exit 0; fi\n(sleep 30) &\nsleep 30')
    const started = Date.now()
    const res = await proveDafnyWithBayleaf(SAMPLE_DFY, {
      backend: "native",
      bayleafPath: fakeBin,
      timeoutMs: 60,
      skipVacuityCheck: true,
    })
    const elapsed = Date.now() - started
    expect(res.status).toBe("timeout")
    expect(res.backendUsed).toBe("native")
    expect(getActiveBayleafChildCount()).toBe(0)
    expect(elapsed).toBeLessThan(5000)
  })

  test("AbortSignal kills process group and drops active child count to 0", async () => {
    const fakeBin = makeFakeBayleaf('if [ "$1" = "--version" ]; then echo "0.0.0-fake"; exit 0; fi\n(sleep 30) &\nsleep 30')
    const controller = new AbortController()
    const timer = setTimeout(() => controller.abort(), 50)
    const started = Date.now()
    try {
      const res = await proveDafnyWithBayleaf(SAMPLE_DFY, {
        backend: "native",
        bayleafPath: fakeBin,
        timeoutMs: 15_000,
        signal: controller.signal,
        skipVacuityCheck: true,
      })
      const elapsed = Date.now() - started
      expect(res.status).toBe("timeout")
      expect(res.reason).toContain("aborted")
      expect(getActiveBayleafChildCount()).toBe(0)
      expect(elapsed).toBeLessThan(5000)
    } finally {
      clearTimeout(timer)
    }
  })

  test("pre-aborted AbortSignal returns promptly with active child count 0", async () => {
    const fakeBin = makeFakeBayleaf('if [ "$1" = "--version" ]; then echo "0.0.0-fake"; exit 0; fi\nsleep 30')
    const controller = new AbortController()
    controller.abort()
    const res = await proveDafnyWithBayleaf(SAMPLE_DFY, {
      backend: "native",
      bayleafPath: fakeBin,
      timeoutMs: 15_000,
      signal: controller.signal,
      skipVacuityCheck: true,
    })
    expect(res.status).toBe("timeout")
    expect(getActiveBayleafChildCount()).toBe(0)
  })
})

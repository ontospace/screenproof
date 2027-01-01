// Tests that security-rule inconclusive findings fail closed by default while non-security inconclusive findings preserve existing exit codes.
import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { finalizeCheckRun, isSecurityInconclusive, type FinalizeCheckInput } from "../src/bin/check-finalize"
import { EXIT_FAIL, EXIT_INCONCLUSIVE, EXIT_OK, parseCliArgs } from "../src/bin/cli-args"
import { exitCodeForReceipt } from "../src/bin/commands-extra"
import type { ProjectFeatures } from "../src/bin/fs-scan"
import type { ReceiptFinding, VerificationReceipt } from "../src/receipt"

const ROOT = resolve(import.meta.dir, "..")
const CLI_PATH = join(ROOT, "src/bin/screenproof.ts")
const tempDirs: string[] = []

const makeTempDir = (): string => {
  const dir = mkdtempSync(join(tmpdir(), "sp-sec-inconclusive-"))
  tempDirs.push(dir)
  return dir
}

const emptyFeatures: ProjectFeatures = {
  frameworks: [],
  capabilities: {},
  isLibrary: false,
}

const runFinalize = async (
  findings: readonly ReceiptFinding[],
  extraArgs: readonly string[] = []
): Promise<{ readonly exitCode: number; readonly receipt: VerificationReceipt }> => {
  const dir = makeTempDir()
  const cli = parseCliArgs(["check", dir, "--no-config", "--json", ...extraArgs])
  const chunks: string[] = []
  const origWrite = process.stdout.write.bind(process.stdout)
  process.stdout.write = ((chunk: string | Uint8Array): boolean => {
    chunks.push(typeof chunk === "string" ? chunk : Buffer.from(chunk).toString("utf8"))
    return true
  }) as typeof process.stdout.write
  let exitCode = -1
  try {
    const input: FinalizeCheckInput = {
      cli,
      target: dir,
      rootDir: dir,
      fileCount: 1,
      capHit: undefined,
      didTimeout: false,
      loaded: { path: undefined, config: {}, warnings: [] },
      effectiveConfig: {},
      features: emptyFeatures,
      onlyFiles: undefined,
      scopeLabel: undefined,
      baselineSet: undefined,
      findings,
      proved: [],
      trustBoundary: [],
      discoveredWarnings: [],
      runnerInconclusive: false,
      crawlMissingChromium: false,
      crawlUrl: undefined,
      crawlHtml: undefined,
      callerAborted: false,
      startMs: performance.now(),
    }
    exitCode = await finalizeCheckRun(input)
  } finally {
    process.stdout.write = origWrite
  }
  const receipt = JSON.parse(chunks.join("")) as VerificationReceipt
  return { exitCode, receipt }
}

afterEach(() => {
  for (const dir of tempDirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

describe("isSecurityInconclusive", () => {
  test("matches every required security rule code (raw and deep/security/ prefixed) only when inconclusive", () => {
    const matchingCodes = [
      "nextjs/server-action-auth",
      "nextjs/route-handler-auth",
      "nextjs/cache-tenant-isolation",
      "http/unauthenticated-mutation",
      "http/ssrf-url-bypass",
      "http/path-traversal-bypass",
      "db/toctou-double-spend",
      "db/webhook-non-idempotent",
      "prisma/find-then-create-race",
      "prisma/tenant-scope-missing",
      "tenant-purge/uncleared-state",
      "deep/security/tenant-purge/stale-async-write",
      "core/postmessage-sandbox",
      "core/proto-clobber",
      "perm/client-only-guard",
      "deep/security/perm/rbac-ui-action-drift",
      "rsc/unauthenticated-server-action",
      "deep/security/rsc/missing-tenant-scope",
    ]
    for (const code of matchingCodes) {
      expect(isSecurityInconclusive({ severity: "inconclusive", code, location: "a.ts:1", message: "unknown" })).toBe(true)
      expect(isSecurityInconclusive({ severity: "error", code, location: "a.ts:1", message: "err" })).toBe(false)
      expect(isSecurityInconclusive({ severity: "warning", code, location: "a.ts:1", message: "warn" })).toBe(false)
    }

    for (const nonSecurity of ["ts/contract-error", "core/parse-error", "cap/max-files", "react/lost-updates", "deep/security/xsleak/redirect-fragment-oracle"]) {
      expect(isSecurityInconclusive({ severity: "inconclusive", code: nonSecurity, location: "a.ts:1", message: "x" })).toBe(false)
    }
  })
})

describe("finalizeCheckRun security fail-closed exit policy", () => {
  test("security inconclusive finding exits 3 with passed: false without --strict", async () => {
    const finding: ReceiptFinding = {
      severity: "inconclusive",
      code: "nextjs/server-action-auth",
      location: "app/actions.ts:4",
      message: "Unrecognised auth guard source in Server Action.",
    }
    const { exitCode, receipt } = await runFinalize([finding])
    expect(exitCode).toBe(EXIT_INCONCLUSIVE)
    expect(receipt.passed).toBe(false)
    expect(receipt.inconclusive).toBe(true)

    const strictRes = await runFinalize([finding], ["--strict"])
    expect(strictRes.exitCode).toBe(EXIT_INCONCLUSIVE)
    expect(strictRes.receipt.passed).toBe(false)
  })

  test("deep/security/ prefixed inconclusive finding also fails closed without --strict", async () => {
    const { exitCode, receipt } = await runFinalize([
      {
        severity: "inconclusive",
        code: "deep/security/tenant-purge/stale-async-write",
        location: "src/session.ts:12",
        message: "Z3 unavailable for tenant purge check.",
      },
    ])
    expect(exitCode).toBe(EXIT_INCONCLUSIVE)
    expect(receipt.passed).toBe(false)
    expect(receipt.inconclusive).toBe(true)
  })

  test("non-security inconclusive finding (ts/contract-error) exits 0 without --strict and 3 with --strict", async () => {
    const finding: ReceiptFinding = {
      severity: "inconclusive",
      code: "ts/contract-error",
      location: "src/math.ts:1",
      message: "Contract could not be lowered.",
    }
    const normal = await runFinalize([finding])
    expect(normal.exitCode).toBe(EXIT_OK)
    expect(normal.receipt.passed).toBe(true)
    expect(normal.receipt.inconclusive).toBe(true)

    const strict = await runFinalize([finding], ["--strict"])
    expect(strict.exitCode).toBe(EXIT_INCONCLUSIVE)
    expect(strict.receipt.passed).toBe(true)
    expect(strict.receipt.inconclusive).toBe(true)
  })

  test("core/parse-error still exits 1 without --strict, and hard errors override EXIT_INCONCLUSIVE", async () => {
    const parseErr = await runFinalize([
      {
        severity: "inconclusive",
        code: "core/parse-error",
        location: "src/broken.ts:1",
        message: "Syntax error.",
      },
    ])
    expect(parseErr.exitCode).toBe(EXIT_FAIL)
    expect(parseErr.receipt.passed).toBe(false)

    const mixed = await runFinalize([
      { severity: "error", code: "react/lost-updates", location: "src/A.tsx:2", message: "Lost update." },
      { severity: "inconclusive", code: "nextjs/server-action-auth", location: "src/actions.ts:1", message: "Unknown guard." },
    ])
    expect(mixed.exitCode).toBe(EXIT_FAIL)
    expect(mixed.receipt.passed).toBe(false)
  })

  test("exitCodeForReceipt preserves default 6-arg behavior and supports inconclusiveFailure", () => {
    expect(exitCodeForReceipt(false, true, false, false)).toBe(EXIT_FAIL)
    expect(exitCodeForReceipt(false, true, false, false, 0, undefined, true)).toBe(EXIT_INCONCLUSIVE)
    expect(exitCodeForReceipt(false, true, true, false, 1, undefined, true)).toBe(EXIT_FAIL)
    expect(exitCodeForReceipt(true, true, false, false, 0, undefined, false)).toBe(EXIT_OK)
    expect(exitCodeForReceipt(true, true, true, false, 0, undefined, false)).toBe(EXIT_INCONCLUSIVE)
  })

  test("CLI check exits 3 with passed: false without --strict for Next.js Server Action with unrecognised guard", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "package.json"), JSON.stringify({ name: "next-auth-inconclusive", dependencies: { next: "15.0.0" } }), "utf8")
    writeFileSync(
      join(dir, "actions.ts"),
      `"use server"\ndeclare function loadPrincipal(): Promise<{ admin: boolean } | null>\nasync function mustBeAdmin() {\n  const u = await loadPrincipal()\n  if (!u || !u.admin) throw new Error("forbidden")\n}\nexport async function deleteAccount(id: string) {\n  await mustBeAdmin()\n  await db.user.delete({ where: { id } })\n}\n`,
      "utf8"
    )
    const res = spawnSync(process.execPath, [CLI_PATH, "check", dir, "--no-config", "--json"], {
      cwd: dir,
      encoding: "utf8",
      timeout: 30_000,
    })
    const receipt = JSON.parse(res.stdout) as VerificationReceipt
    expect(receipt.findings.some((f) => f.code === "nextjs/server-action-auth" && f.severity === "inconclusive")).toBe(true)
    expect(receipt.passed).toBe(false)
    expect(receipt.inconclusive).toBe(true)
    expect(res.status).toBe(EXIT_INCONCLUSIVE)
  }, 35_000)
})

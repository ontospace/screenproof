import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { existsSync } from "node:fs"
import { delimiter, join, resolve } from "node:path"
import type { VerificationReceipt } from "../src/receipt"
import { findBayleafBinary, findZ3Binary } from "../src/verify/core"

const ROOT = resolve(import.meta.dir, "..")
const DIST_CLI = join(ROOT, "dist/bin/screenproof.mjs")
const SRC_CLI = join(ROOT, "src/bin/screenproof.ts")
const CLI_PATH = existsSync(DIST_CLI) ? DIST_CLI : SRC_CLI
const EXAMPLES_DIR = join(ROOT, "example-bugs")

const hasBayleaf = findBayleafBinary() !== undefined
const hasZ3 = findZ3Binary() !== undefined

const findBy = (receipt: VerificationReceipt, prefix: string, code: string) => receipt.findings.find((f) => f.location.startsWith(prefix) && f.code === code)

describe("example-bugs showcase", () => {
  test("catches curated un-lintable bugs across React, Expo, Effect, Exact, and TypeScript", () => {
    const res = spawnSync(process.execPath, [CLI_PATH, "check", EXAMPLES_DIR, "--json", "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 20_000,
    })
    expect(res.status).toBe(1)
    const receipt = JSON.parse(res.stdout) as VerificationReceipt
    expect(receipt.passed).toBe(false)

    // React (cross-component ping-pong, concurrent useOptimistic, React 19 contracts)
    expect(findBy(receipt, "react/FilterBar.tsx", "deep/react/react-tree-ping-pong-divergence")?.message).toContain("SearchPage -> FilterBar")
    expect(findBy(receipt, "react/ConcurrentFeed.tsx", "deep/react/concurrent-optimistic-rollback-clobber")?.counterexample).toContain("deleteAt(0)")
    expect(findBy(receipt, "react/SyncStoreTear.tsx", "deep/react/react-sync-store-unstable-snapshot")).toBeDefined()
    expect(findBy(receipt, "react/TransitionScopeLoss.tsx", "deep/react/react-transition-post-await-scope-loss")).toBeDefined()
    expect(findBy(receipt, "react/ReducerBailout.tsx", "deep/react/react-reducer-inplace-mutation-bailout")).toBeDefined()

    // Expo / React Native (identity leak + optimistic cache linearizability)
    expect(findBy(receipt, "expo/AccountSheet.tsx", "deep/react/identity-leak-missing-key")?.counterexample).toContain('selectedUserId="bob"')
    expect(findBy(receipt, "expo/OfflineCartSync.tsx", "deep/concurrency/optimistic-wholesale-rollback")?.counterexample).toContain("M1 500 rollback erases M2")

    // Effect UI (human-legible descriptions, no raw http:cmd jargon)
    expect(findBy(receipt, "effect/InfiniteFeed.ts", "screenproof/effect-infinite-duplicate-page")).toBeDefined()
    expect(findBy(receipt, "effect/InfiniteFeed.ts", "screenproof/effect-infinite-page-reset-race")?.message).toContain("previous filter")
    expect(findBy(receipt, "effect/InfiniteFeed.ts", "screenproof/effect-stream-no-disconnect-pause")).toBeDefined()
    expect(findBy(receipt, "effect/InfiniteFeed.ts", "screenproof/effect-stream-revocation-not-terminal")).toBeDefined()
    expect(findBy(receipt, "effect/PaymentRuntime.ts", "effect/missing-layer-dependency")).toBeDefined()
    expect(findBy(receipt, "effect/PaymentRuntime.ts", "screenproof/effect-command-switch-race")?.message).toContain("older in-flight request")

    // Exact (Bayleaf UI machines with concrete readable traces)
    if (hasBayleaf) {
      const escrow = findBy(receipt, "exact/EscrowLedger.ts", "prove/refuted")
      expect(escrow?.counterexample).toContain("reserve(amount:")
      expect(escrow?.counterexample).toContain("release(amount:")
      expect(escrow?.counterexample).not.toContain("DafnyDt!")
      const tabs = findBy(receipt, "exact/TabSelection.ts", "prove/refuted")
      expect(tabs?.counterexample).toContain("open ->")
      expect(tabs?.counterexample).toContain("selectNext ->")
      expect(tabs?.counterexample).toContain("close ->")
      expect(tabs?.counterexample).not.toContain("DafnyDt!")
    }

    // TypeScript (DFA origin synthesis, tenant purge, resource typestate, symbolic CSS)
    const origin = findBy(receipt, "typescript/OriginBridge.ts", "core/postmessage-sandbox")
    expect(origin?.counterexample).toContain("https://app.example.com.attacker.test")
    expect(findBy(receipt, "typescript/WorkspaceSwitchLeak.ts", "deep/security/tenant-purge/uncleared-state")).toBeDefined()
    expect(findBy(receipt, "typescript/WorkspaceSwitchLeak.ts", "deep/security/tenant-purge/stale-async-write")).toBeDefined()
    expect(findBy(receipt, "typescript/AuthCallback.ts", "deep/security/auth/idp-mixup")).toBeDefined()
    expect(findBy(receipt, "typescript/MediaPreviewLeak.ts", "deep/systems/resource-leak-early-return")).toBeDefined()

    if (hasZ3) {
      expect(findBy(receipt, "typescript/ResponsiveHeader.tsx", "deep/systems/css-stacking-context-occlusion")?.counterexample).toContain("vw=")
    }
  }, 25_000)

  test("completes cleanly via Bayleaf WASM when native bayleaf is absent from PATH", () => {
    const filteredPath = (process.env.PATH ?? "")
      .split(delimiter)
      .filter((dir) => dir.length > 0 && !existsSync(join(dir, "bayleaf")))
      .join(delimiter)
    const res = spawnSync(process.execPath, [CLI_PATH, "check", EXAMPLES_DIR, "--json", "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 25_000,
      env: { ...process.env, PATH: filteredPath, BAYLEAF_PATH: "" },
    })
    expect(res.stderr).not.toContain("JSON Parse error")
    expect(res.status).toBe(1)
    const receipt = JSON.parse(res.stdout) as VerificationReceipt
    expect(receipt.passed).toBe(false)
  }, 30_000)
})

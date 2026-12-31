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
  test("catches curated heisenbugs across React, Expo, Effect, Exact, and TypeScript", () => {
    const res = spawnSync(process.execPath, [CLI_PATH, "check", EXAMPLES_DIR, "--json", "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 15_000,
    })
    expect(res.status).toBe(1)
    const receipt = JSON.parse(res.stdout) as VerificationReceipt
    expect(receipt.passed).toBe(false)

    // React
    const asyncRace = findBy(receipt, "react/AsyncUnmountRace.tsx", "react/async-unmount-race")
    expect(asyncRace?.counterexample).toContain("unmounted component")
    expect(findBy(receipt, "react/AsyncUnmountRace.tsx", "react/strict-mode-idempotency")?.counterexample).toContain("StrictMode")
    expect(findBy(receipt, "react/EffectLoop.tsx", "react/effect-termination")?.counterexample).toContain("count=0 -> count=1")
    expect(findBy(receipt, "react/LostUpdate.tsx", "react/lost-updates")?.counterexample).toContain("value batch yields 1")

    // Expo / React Native
    expect(findBy(receipt, "expo/FeedRefresh.tsx", "react/async-unmount-race")?.counterexample).toContain("setItems")
    expect(findBy(receipt, "expo/FeedRefresh.tsx", "react/strict-mode-idempotency")?.counterexample).toContain("StrictMode")
    expect(findBy(receipt, "expo/QuantityStepper.tsx", "react/lost-updates")?.counterexample).toContain("value batch yields 1")

    // Effect UI
    expect(findBy(receipt, "effect/InfiniteFeed.ts", "screenproof/effect-infinite-duplicate-page")).toBeDefined()
    expect(findBy(receipt, "effect/InfiniteFeed.ts", "screenproof/effect-infinite-page-reset-race")?.message).toContain("filter_change")
    expect(findBy(receipt, "effect/InfiniteFeed.ts", "screenproof/effect-stream-no-disconnect-pause")).toBeDefined()
    expect(findBy(receipt, "effect/InfiniteFeed.ts", "screenproof/effect-stream-revocation-not-terminal")).toBeDefined()
    expect(findBy(receipt, "effect/PaymentRuntime.ts", "effect/missing-layer-dependency")).toBeDefined()
    expect(findBy(receipt, "effect/PaymentRuntime.ts", "screenproof/effect-command-switch-race")).toBeDefined()

    // Exact (Bayleaf UI machines)
    if (hasBayleaf) {
      const quota = findBy(receipt, "exact/QuotaStepper.ts", "prove/refuted")
      expect(quota?.counterexample).toContain("Msg_dec")
      const tabs = findBy(receipt, "exact/TabSelection.ts", "prove/refuted")
      expect(tabs?.counterexample).toContain("Msg_close")
    }

    // TypeScript (framework-agnostic)
    const origin = findBy(receipt, "typescript/OriginBridge.ts", "core/postmessage-sandbox")
    expect(origin?.counterexample).toContain("https://app.example.com.attacker.test")
    expect(findBy(receipt, "typescript/ProtoMerge.ts", "core/proto-clobber")?.message).toContain("constructor, prototype")
    expect(findBy(receipt, "typescript/ScrollJank.ts", "deep/jank/forced-reflow-loop-cycle")).toBeDefined()
    expect(findBy(receipt, "typescript/ScrollJank.ts", "deep/jank/non-passive-scroll-listener")).toBeDefined()

    if (hasZ3) {
      expect(findBy(receipt, "typescript/ScrollJank.ts", "deep/jank/frame-budget-exceeded")?.message).toContain("16.67ms")
      const negTotal = findBy(receipt, "typescript/CheckoutMath.ts", "deep/systems/financial-negative-total")
      expect(negTotal?.counterexample).toContain("couponAmount=1.0")
      expect(findBy(receipt, "typescript/CheckoutMath.ts", "deep/systems/financial-float-arithmetic")).toBeDefined()
      expect(findBy(receipt, "typescript/CheckoutMath.ts", "deep/systems/checkout-non-stable-idempotency-key")).toBeDefined()
    }
  }, 20_000)

  test("completes cleanly via Bayleaf WASM when native bayleaf is absent from PATH", () => {
    const filteredPath = (process.env.PATH ?? "")
      .split(delimiter)
      .filter((dir) => dir.length > 0 && !existsSync(join(dir, "bayleaf")))
      .join(delimiter)
    const res = spawnSync(process.execPath, [CLI_PATH, "check", EXAMPLES_DIR, "--json", "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 20_000,
      env: { ...process.env, PATH: filteredPath, BAYLEAF_PATH: "" },
    })
    expect(res.stderr).not.toContain("JSON Parse error")
    expect(res.status).toBe(1)
    const receipt = JSON.parse(res.stdout) as VerificationReceipt
    expect(receipt.passed).toBe(false)
  }, 25_000)
})

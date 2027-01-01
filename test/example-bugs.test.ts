import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { existsSync, readFileSync } from "node:fs"
import { delimiter, join, resolve } from "node:path"
import { getFrameworkPlugin, registerFrameworkPlugin, solidFrameworkPlugin, unregisterFrameworkPlugin } from "../src/frameworks"
import type { VerificationReceipt } from "../src/receipt"
import { findBayleafBinary, findZ3Binary } from "../src/verify/core"

const ROOT = resolve(import.meta.dir, "..")
const DIST_CLI = join(ROOT, "dist/bin/screenproof.mjs")
const SRC_CLI = join(ROOT, "src/bin/screenproof.ts")
const CLI_PATH = existsSync(DIST_CLI) ? DIST_CLI : SRC_CLI
const EXAMPLES_DIR = join(ROOT, "examples")

const hasBayleaf = findBayleafBinary() !== undefined
const hasZ3 = findZ3Binary() !== undefined

const findBy = (receipt: VerificationReceipt, prefix: string, code: string) => receipt.findings.find((f) => f.location.startsWith(prefix) && f.code === code)

describe("examples showcase", () => {
  test("catches curated un-lintable bugs across all frameworks and TypeScript", () => {
    const res = spawnSync(process.execPath, [CLI_PATH, "check", EXAMPLES_DIR, "--config", join(EXAMPLES_DIR, "screenproof.config.json"), "--json", "--no-cache"], {
      cwd: ROOT,
      encoding: "utf8",
      timeout: 45_000,
    })
    expect(res.status).toBe(1)
    const receipt = JSON.parse(res.stdout) as VerificationReceipt
    expect(receipt.passed).toBe(false)

    // React (cross-component ping-pong, concurrent useOptimistic, React 19 contracts)
    expect(findBy(receipt, "react/FilterBar.tsx", "deep/react/react-tree-ping-pong-divergence")).toMatchObject({
      location: "react/FilterBar.tsx:18",
      level: "bounded-model-checked",
      message: expect.stringContaining("SearchPage -> FilterBar"),
      counterexample: expect.stringContaining("react/FilterBar.tsx:18 -> react/SearchPage.tsx:18"),
    })
    const optimistic = findBy(receipt, "react/ConcurrentFeed.tsx", "deep/react/concurrent-optimistic-rollback-clobber")
    expect(optimistic?.level).toBe("smt-proved")
    expect(optimistic?.counterexample).toMatch(/Reapplying .* to the same row after a list edit changes its projected value/)
    const position = /original position=(\d+).*action.index=(\d+).*replayed position=(\d+)/.exec(optimistic?.counterexample ?? "")
    expect(position).not.toBeNull()
    expect(position![1]).not.toBe(position![3])
    expect([position![1], position![3]]).toContain(position![2])
    expect(findBy(receipt, "react/SyncStoreTear.tsx", "deep/react/react-sync-store-unstable-snapshot")).toBeDefined()
    expect(findBy(receipt, "react/TransitionScopeLoss.tsx", "deep/react/react-transition-post-await-scope-loss")).toBeDefined()
    expect(findBy(receipt, "react/ReducerBailout.tsx", "deep/react/react-reducer-inplace-mutation-bailout")).toBeDefined()

    // Expo / React Native (identity leak + optimistic cache linearizability)
    const draft = findBy(receipt, "expo/AccountSheet.tsx", "deep/react/identity-leak-missing-key")
    expect(draft?.level).toBe("smt-proved")
    const reused = /initialNote: ("[^"]*") -> ("[^"]*"). The reused NotesDraft renders \1, while a fresh mount renders \2/.exec(draft?.counterexample ?? "")
    expect(reused).not.toBeNull()
    expect(reused![1]).not.toBe(reused![2])
    expect(findBy(receipt, "expo/OfflineCartSync.tsx", "deep/concurrency/optimistic-wholesale-rollback")?.counterexample).toMatch(
      /M1 500 rollback erases M2|erases committed Mutation #2/
    )

    // Effect UI. Require counterexamples from the actual query and dispatch models.
    const feed = "effect/InfiniteFeed.ts"
    const payment = "effect/PaymentRuntime.ts"
    expect(findBy(receipt, feed, "screenproof/effect-infinite-duplicate-page")).toMatchObject({
      level: "bounded-model-checked",
      counterexample: 'item from page 1: key "1" → item from page 2: key "2"',
    })
    expect(findBy(receipt, feed, "screenproof/effect-infinite-page-reset-race")).toMatchObject({
      level: "bounded-model-checked",
      message: expect.stringContaining("new filter"),
      counterexample: expect.stringContaining("filter.page: undefined → null"),
    })
    expect(findBy(receipt, feed, "screenproof/effect-stream-no-disconnect-pause")?.counterexample).toContain("streaming:disconnect")
    expect(findBy(receipt, feed, "screenproof/effect-stream-revocation-not-terminal")?.counterexample).toContain("revoked:retry")
    expect(findBy(receipt, feed, "effect/unguarded-stream")?.counterexample).toContain("EventTarget.removeEventListener")
    expect(findBy(receipt, payment, "effect/missing-layer-dependency")?.counterexample).toContain('Context service lookup "PaymentGateway"')
    expect(findBy(receipt, payment, "screenproof/effect-command-switch-race")).toMatchObject({
      level: "bounded-model-checked",
      message: expect.stringContaining("newer same-group dispatch"),
      counterexample: expect.stringMatching(/submit 1 .*submit 2 .*deliver result of 1/),
    })

    // UI machines (Bayleaf with concrete readable traces)
    if (hasBayleaf) {
      const escrow = findBy(receipt, "machines/EscrowLedger.ts", "prove/refuted")
      expect(escrow?.counterexample).toContain("reserve(amount:")
      expect(escrow?.counterexample).toContain("release(amount:")
      expect(escrow?.counterexample).not.toContain("DafnyDt!")
      const tabs = findBy(receipt, "machines/TabSelection.ts", "prove/refuted")
      expect(tabs?.counterexample).toContain("open ->")
      expect(tabs?.counterexample).toContain("selectNext ->")
      expect(tabs?.counterexample).toContain("close ->")
      expect(tabs?.counterexample).not.toContain("DafnyDt!")
    }

    // Vue 3 (SFC reactivity loss, impure computed, async tracking/race, Pinia store + watch cycle)
    expect(findBy(receipt, "vue/WatchAsyncLeak.vue", "vue/reactive-destructure-loss")).toBeDefined()
    expect(findBy(receipt, "vue/WatchAsyncLeak.vue", "vue/computed-impure-write")).toBeDefined()
    expect(findBy(receipt, "vue/WatchAsyncLeak.vue", "vue/watch-effect-async-tracking-loss")).toBeDefined()
    expect(findBy(receipt, "vue/WatchAsyncLeak.vue", "vue/watch-async-stale-race")).toBeDefined()
    expect(findBy(receipt, "vue/WatchAsyncLeak.vue", "vue/watch-cycle-divergence")).toBeDefined()
    expect(findBy(receipt, "vue/ReactiveStoreLoop.vue", "vue/reactive-destructure-loss")).toBeDefined()
    expect(findBy(receipt, "vue/ReactiveStoreLoop.vue", "vue/watch-cycle-divergence")).toBeDefined()

    // Svelte 5 (effect state cycle, raw state in-place mutation, impure derived, async tracking loss)
    expect(findBy(receipt, "svelte/EffectCycle.svelte", "svelte/effect-state-cycle")).toBeDefined()
    expect(findBy(receipt, "svelte/RawStateBailout.svelte", "svelte/state-raw-inplace-mutation")).toBeDefined()
    expect(findBy(receipt, "svelte/RawStateBailout.svelte", "svelte/derived-impure-write")).toBeDefined()
    expect(findBy(receipt, "svelte/RawStateBailout.svelte", "svelte/effect-async-tracking-loss")).toBeDefined()

    // SolidJS (props destructuring, impure memo, async owner loss, missing cleanup)
    expect(findBy(receipt, "solid/SignalDestructure.tsx", "solid/props-destructure-reactivity-loss")).toBeDefined()
    expect(findBy(receipt, "solid/AsyncOwnerRace.tsx", "solid/memo-impure-write")).toBeDefined()
    expect(findBy(receipt, "solid/AsyncOwnerRace.tsx", "solid/async-owner-loss")).toBeDefined()
    expect(findBy(receipt, "solid/AsyncOwnerRace.tsx", "solid/effect-missing-cleanup")).toBeDefined()

    // Angular (subscription leak, OnPush mutation bailout, impure computed, effect signal cycle)
    expect(findBy(receipt, "angular/LeakedSubscription.ts", "angular/subscription-lifecycle-leak")).toBeDefined()
    expect(findBy(receipt, "angular/OnPushSignalCycle.ts", "angular/onpush-inplace-mutation-bailout")).toBeDefined()
    expect(findBy(receipt, "angular/OnPushSignalCycle.ts", "angular/computed-impure-write")).toBeDefined()
    expect(findBy(receipt, "angular/OnPushSignalCycle.ts", "angular/effect-signal-cycle")).toBeDefined()

    // Next.js Server (cache tenant isolation, swallowed redirect)
    expect(findBy(receipt, "nextjs/UncachedTenantLeak.ts", "nextjs/cache-tenant-isolation")).toBeDefined()
    expect(findBy(receipt, "nextjs/SwallowedRedirect.ts", "nextjs/redirect-swallowed")).toBeDefined()

    // HTTP Server (double response, SSRF allowlist bypass)
    expect(findBy(receipt, "http/DoubleSendRoute.ts", "http/double-response")).toBeDefined()
    expect(findBy(receipt, "http/SsrfAllowlistBypass.ts", "http/ssrf-url-bypass")).toBeDefined()

    // Database & Workflows (TOCTOU double-spend, leaked manual transaction)
    expect(findBy(receipt, "db/DoubleSpendCheckout.ts", "db/toctou-double-spend")).toBeDefined()
    expect(findBy(receipt, "db/LeakedTransaction.ts", "db/transaction-leak")).toBeDefined()

    // Prisma ORM (transaction client escape, unscoped tenant delete)
    expect(findBy(receipt, "prisma/TxClientEscape.ts", "prisma/tx-client-escape")).toBeDefined()
    expect(findBy(receipt, "prisma/UnscopedTenantDelete.ts", "prisma/tenant-scope-missing")).toBeDefined()

    // TypeScript (DFA origin synthesis, tenant purge, resource typestate, symbolic CSS)
    const origin = findBy(receipt, "typescript/OriginBridge.ts", "core/postmessage-sandbox")
    expect(origin?.counterexample).toContain("https://app.example.com.attacker.test")
    expect(findBy(receipt, "typescript/WorkspaceSwitchLeak.ts", "deep/security/tenant-purge/uncleared-state")).toBeDefined()
    expect(findBy(receipt, "typescript/WorkspaceSwitchLeak.ts", "deep/security/tenant-purge/stale-async-write")).toBeDefined()
    expect(findBy(receipt, "typescript/AuthCallback.ts", "deep/security/auth/idp-mixup")).toBeDefined()
    expect(findBy(receipt, "typescript/MediaPreviewLeak.ts", "deep/systems/resource-leak-early-return")).toBeDefined()

    // Pure TypeScript auto-proofs, Bayleaf //@ contracts, and financial/CRDT BMC
    expect(findBy(receipt, "typescript/BillingProration.ts", "ts/div-by-zero")).toBeDefined()
    expect(findBy(receipt, "typescript/BillingProration.ts", "ts/bounds-out-of-range")).toBeDefined()
    expect(findBy(receipt, "typescript/BillingProration.ts", "ts/unsafe-non-null-assertion")).toBeDefined()
    expect(findBy(receipt, "typescript/BillingProration.ts", "ts/integer-overflow-nan")).toBeDefined()
    expect(findBy(receipt, "typescript/BillingProration.ts", "ts/non-termination")).toBeDefined()
    if (hasBayleaf) {
      expect(findBy(receipt, "typescript/EscrowSplitContracts.ts", "ts/contract-violation")).toBeDefined()
    }
    expect(findBy(receipt, "typescript/CheckoutPricingCrdt.ts", "deep/systems/financial-float-arithmetic")).toBeDefined()
    expect(findBy(receipt, "typescript/CheckoutPricingCrdt.ts", "deep/systems/financial-negative-total")).toBeDefined()
    expect(findBy(receipt, "typescript/CheckoutPricingCrdt.ts", "deep/systems/crdt-merge-non-commutative")).toBeDefined()

    // React checkout cart, Next.js Server Action & Route Handler, HTTP prototype pollution, Prisma race & leak, jank
    expect(findBy(receipt, "react/CheckoutCart.tsx", "react/lost-updates")).toBeDefined()
    expect(findBy(receipt, "react/CheckoutCart.tsx", "react/async-unmount-race")).toBeDefined()
    expect(findBy(receipt, "nextjs/BillingServerAction.ts", "nextjs/server-action-auth")).toBeDefined()
    expect(findBy(receipt, "nextjs/app/api/billing/route.ts", "nextjs/route-handler-auth")).toMatchObject({
      severity: "warning",
      level: "smt-proved",
      counterexample: expect.stringContaining("db.invoice.create begins without verified caller identity"),
    })
    expect(findBy(receipt, "http/WebhookPayloadMerge.ts", "core/proto-clobber")).toBeDefined()
    expect(findBy(receipt, "prisma/UserSignupRace.ts", "prisma/find-then-create-race")).toBeDefined()
    expect(findBy(receipt, "prisma/UserSignupRace.ts", "prisma/sensitive-field-leak")).toBeDefined()
    expect(findBy(receipt, "jank/VirtualListScroller.tsx", "deep/jank/forced-reflow-loop-cycle")).toBeDefined()
    expect(findBy(receipt, "jank/VirtualListScroller.tsx", "deep/jank/frame-budget-exceeded")).toBeDefined()
    expect(findBy(receipt, "jank/VirtualListScroller.tsx", "deep/jank/non-passive-scroll-listener")).toBeDefined()
    expect(findBy(receipt, "jank/VirtualListScroller.tsx", "deep/jank/layout-triggering-animation")).toBeDefined()

    if (hasZ3) {
      expect(findBy(receipt, "typescript/ResponsiveHeader.tsx", "deep/systems/css-stacking-context-occlusion")?.counterexample).toContain("viewport-independent")
    }
  }, 50_000)

  test("catches SolidJS example bugs via solidFrameworkPlugin", async () => {
    // Note: src/frameworks/solid/plugin.ts filters by ctx.enabledRuleIds, which CLI commands-verify.ts
    // populates only from ALL_BUILTIN_PLUGINS rather than framework plugins; verify directly here.
    const paths = ["examples/solid/SignalDestructure.tsx", "examples/solid/AsyncOwnerRace.tsx"]
    const codeFiles = paths.map((path) => ({ path, code: readFileSync(join(ROOT, path), "utf8") }))
    const wasRegistered = getFrameworkPlugin(solidFrameworkPlugin.id) !== undefined
    if (!wasRegistered) registerFrameworkPlugin(solidFrameworkPlugin)
    try {
      const out = await solidFrameworkPlugin.verify({ codeFiles, tsxFiles: codeFiles, allProjectPaths: paths })
      expect(out.findings.find((f) => f.location.startsWith("examples/solid/SignalDestructure.tsx") && f.code === "solid/props-destructure-reactivity-loss")).toBeDefined()
      expect(out.findings.find((f) => f.location.startsWith("examples/solid/AsyncOwnerRace.tsx") && f.code === "solid/memo-impure-write")).toBeDefined()
      expect(out.findings.find((f) => f.location.startsWith("examples/solid/AsyncOwnerRace.tsx") && f.code === "solid/async-owner-loss")).toBeDefined()
      expect(out.findings.find((f) => f.location.startsWith("examples/solid/AsyncOwnerRace.tsx") && f.code === "solid/effect-missing-cleanup")).toBeDefined()
    } finally {
      if (!wasRegistered) unregisterFrameworkPlugin(solidFrameworkPlugin.id)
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

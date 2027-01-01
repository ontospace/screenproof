// Planted-bug regression corpus across all 4 isolated fixtures and ESLint 9 / Oxlint rules.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import { buggyEffectUiSpec, cleanEffectMachineSpec, cleanEffectUiSpec } from "../fixtures/effect-ui-app/src/billing-ui"
import { createMockExactTransport } from "../fixtures/exact-app/src/transport"
import { createFakeExpoAppState, mobileScreenMachine } from "../fixtures/expo-app/src/CheckoutScreen"
import { verifyStatechart } from "../src/check/statechart"
import { createTestHostBridge, fromEffectUiComponent, verifyEffectMachine, verifyEffectUi } from "../src/effect/index"
import { configs, rules as eslintRules } from "../src/eslint/index"
import type { AstComment, AstNode, EslintReportDescriptor, EslintRule, EslintRuleContext } from "../src/eslint/index"
import { compileExactContract, createExactAdapter, createExactDriver } from "../src/exact/index"
import { EXPO_MIN_TOUCH_TARGET, createExpoAppStateAdapter, createMobileSurfaceDriver, useExpoScreenproofMachine, verifyExpoSurfaceGeometry } from "../src/expo/index"
import { verifyEngineReceipt } from "../src/receipt"
import type { SurfaceGeometrySnapshot } from "../src/surface"
import { verifyHydration } from "../src/verify/hydration/index"
import { verifyReactComponent, verifyReactTree } from "../src/verify/react/index"
import { createFakeReactHooks } from "./helpers/react-hooks-fake"

const ROOT = resolve(import.meta.dir, "..")
const readFixture = (...parts: readonly string[]): string => readFileSync(resolve(ROOT, "fixtures", ...parts), "utf8")
const readJsonFixture = <T>(...parts: readonly string[]): T => JSON.parse(readFixture(...parts)) as T

const runEslintRule = (rule: EslintRule, nodes: readonly AstNode[], comments: readonly AstComment[] = []): EslintReportDescriptor[] => {
  const reports: EslintReportDescriptor[] = []
  const context: EslintRuleContext = {
    sourceCode: { getAllComments: () => comments },
    report: (descriptor) => {
      reports.push(descriptor)
    },
  }
  const listener = rule.create(context)
  for (const node of nodes) listener[node.type]?.(node)
  return reports
}

describe("Fixture 1: react-app (P11 & P28)", () => {
  test("P11 catches batched lost update and passes functional updater", async () => {
    const buggy = await verifyReactComponent(readFixture("react-app", "src", "components", "Counter.buggy.tsx"))
    const clean = await verifyReactComponent(readFixture("react-app", "src", "components", "Counter.clean.tsx"))
    expect(buggy.ok).toBe(false)
    expect(buggy.findings.some((f) => f.code === "batched-lost-update")).toBe(true)
    expect(clean.ok).toBe(true)
  })

  test("P11 catches async unmount race without cleanup and passes AbortController cleanup", async () => {
    const buggy = await verifyReactComponent(readFixture("react-app", "src", "components", "UserCard.buggy.tsx"))
    const clean = await verifyReactComponent(readFixture("react-app", "src", "components", "UserCard.clean.tsx"))
    expect(buggy.ok).toBe(false)
    expect(buggy.findings.some((f) => f.code === "async-unmount-race")).toBe(true)
    expect(buggy.findings.some((f) => f.code === "strictmode-resource-leak")).toBe(true)
    expect(clean.ok).toBe(true)
  })

  test("P11 catches StrictMode timer/listener leak and passes paired teardown", async () => {
    const buggy = await verifyReactComponent(readFixture("react-app", "src", "components", "Poller.buggy.tsx"))
    const clean = await verifyReactComponent(readFixture("react-app", "src", "components", "Poller.clean.tsx"))
    expect(buggy.ok).toBe(false)
    expect(buggy.findings.filter((f) => f.code === "strictmode-resource-leak").length).toBe(2)
    expect(clean.ok).toBe(true)
  })

  test("P11 catches infinite useEffect loop and proves ranked loop termination", async () => {
    const buggy = await verifyReactComponent(readFixture("react-app", "src", "components", "EffectLoop.buggy.tsx"))
    const clean = await verifyReactComponent(readFixture("react-app", "src", "components", "EffectLoop.clean.tsx"))
    expect(buggy.ok).toBe(false)
    expect(buggy.termination.status).toBe("fail")
    expect(buggy.findings.some((f) => f.code === "effect-infinite-loop")).toBe(true)
    expect(clean.ok).toBe(true)
    expect(clean.termination.status).toBe("proved")
  })

  test("P11 catches useRef render mutation and unstable sync store snapshot", async () => {
    const buggy = await verifyReactComponent(readFixture("react-app", "src", "components", "RefMutation.buggy.tsx"))
    const clean = await verifyReactComponent(readFixture("react-app", "src", "components", "RefMutation.clean.tsx"))
    expect(buggy.ok).toBe(false)
    expect(buggy.findings.some((f) => f.code === "use-ref-render-mutation")).toBe(true)
    expect(buggy.findings.some((f) => f.code === "sync-store-unstable-snapshot")).toBe(true)
    expect(clean.ok).toBe(true)
  })

  test("P11 catches missing Context Provider and passes wrapped tree", async () => {
    const label = readFixture("react-app", "src", "components", "ThemeLabel.tsx")
    const buggyRoot = readFixture("react-app", "src", "components", "ContextTree.buggy.tsx")
    const cleanRoot = readFixture("react-app", "src", "components", "ContextTree.clean.tsx")

    const buggy = await verifyReactTree({
      rootComponent: "App",
      components: [
        { name: "App", source: buggyRoot },
        { name: "ThemeLabel", source: label },
      ],
    })
    const clean = await verifyReactTree({
      rootComponent: "App",
      components: [
        { name: "App", source: cleanRoot },
        { name: "ThemeLabel", source: label },
      ],
    })
    expect(buggy.ok).toBe(false)
    expect(buggy.findings.some((f) => f.code === "missing-context-provider")).toBe(true)
    expect(clean.ok).toBe(true)
  })

  test("P28 catches SSR timezone/clock/random/env/nesting mismatches and passes pure SSR", async () => {
    const buggy = await verifyHydration(readFixture("react-app", "src", "components", "SsrBanner.buggy.tsx"))
    const clean = await verifyHydration(readFixture("react-app", "src", "components", "SsrBanner.clean.tsx"))
    expect(buggy.ok).toBe(false)
    const codes = new Set(buggy.findings.map((f) => f.code))
    expect(codes.has("hydration-clock-mismatch")).toBe(true)
    expect(codes.has("hydration-locale-timezone-mismatch")).toBe(true)
    expect(codes.has("hydration-random-mismatch")).toBe(true)
    expect(codes.has("hydration-env-branch")).toBe(true)
    expect(buggy.findings.find((f) => f.code === "hydration-external-env-call")).toMatchObject({ level: "unverified" })
    expect(buggy.inconclusive.length).toBeGreaterThan(0)
    expect(codes.has("hydration-invalid-html-nesting")).toBe(true)
    expect(clean.ok).toBe(true)
    expect(clean.suppressedFindings.length).toBeGreaterThan(0)
  })
})

describe("Fixture 2: expo-app (geometry & AppState lifecycle)", () => {
  test("verifies iOS 44pt and Android 48dp touch targets, SafeArea, and keyboard occlusion", async () => {
    expect(EXPO_MIN_TOUCH_TARGET.ios).toBe(44)
    expect(EXPO_MIN_TOUCH_TARGET.android).toBe(48)

    const iosClean = verifyExpoSurfaceGeometry(readJsonFixture<SurfaceGeometrySnapshot>("expo-app", "snapshots", "ios-clean.json"))
    expect(iosClean.ok).toBe(true)
    expect(verifyEngineReceipt(iosClean.receipt, "screenproof/expo-surface-geometry", ["interval"]).ok).toBe(true)

    const iosBad = verifyExpoSurfaceGeometry(readJsonFixture<SurfaceGeometrySnapshot>("expo-app", "snapshots", "ios-violations.json"))
    expect(iosBad.ok).toBe(false)
    const iosRules = new Set(iosBad.diagnostics.map((d) => d.ruleId))
    expect(iosRules.has("screenproof/expo-touch-target")).toBe(true)
    expect(iosRules.has("screenproof/expo-safe-area-top")).toBe(true)
    expect(iosRules.has("screenproof/expo-keyboard-occlusion")).toBe(true)

    const androidClean = verifyExpoSurfaceGeometry(readJsonFixture<SurfaceGeometrySnapshot>("expo-app", "snapshots", "android-clean.json"))
    expect(androidClean.ok).toBe(true)

    const androidBadSnap = readJsonFixture<SurfaceGeometrySnapshot>("expo-app", "snapshots", "android-violations.json")
    const driver = createMobileSurfaceDriver({
      backend: "maestro",
      describeHierarchy: async () => androidBadSnap,
      tap: async () => undefined,
    })
    const androidBad = await driver.verifyGeometry()
    expect(androidBad.ok).toBe(false)
    const androidRules = new Set(androidBad.diagnostics.map((d) => d.ruleId))
    expect(androidRules.has("screenproof/expo-touch-target")).toBe(true)
    expect(androidRules.has("screenproof/expo-safe-area-top")).toBe(true)
    expect(androidRules.has("screenproof/expo-safe-area-bottom")).toBe(true)
    expect(androidRules.has("screenproof/expo-keyboard-occlusion")).toBe(true)
  })

  test("handles AppState backgrounding and cleans up subscriptions on unmount", () => {
    const fakeApp = createFakeExpoAppState("active")
    const adapter = createExpoAppStateAdapter(fakeApp.appState, { now: () => 500 })
    fakeApp.transition("background")
    expect(adapter.isBackground()).toBe(true)
    expect(adapter.getHistory()).toEqual([{ from: "active", to: "background", timestampMs: 500 }])
    adapter.dispose()
    expect(fakeApp.getRemovedCount()).toBe(1)

    const fakeApp2 = createFakeExpoAppState("active")
    const fakeHooks = createFakeReactHooks()
    const hooked = useExpoScreenproofMachine(mobileScreenMachine, {
      hooks: fakeHooks.hooks,
      appState: fakeApp2.appState,
      onBackgroundMessage: { type: "app_background" },
      onInactiveMessage: { type: "app_inactive" },
      onForegroundMessage: { type: "app_foreground" },
    })
    fakeHooks.runEffects()
    fakeApp2.transition("background")
    expect(hooked.machine.getState().status).toBe("paused")
    expect(hooked.machine.getState().backgroundTransitions).toBe(1)
    fakeApp2.transition("active")
    expect(hooked.machine.getState().status).toBe("foreground")
    fakeHooks.cleanupEffects()
    expect(fakeApp2.getRemovedCount()).toBe(1)
  })
})

describe("Fixture 3: effect-ui-app (effect >= 4.2.0 / effect/ui)", () => {
  test("passes clean Effect 4.2 queries, streams, commands, subscriptions, Clock retries, and Schema round-trips", async () => {
    const clean = verifyEffectUi(cleanEffectUiSpec)
    expect(clean.ok).toBe(true)
    expect(clean.retrySchedules).toEqual([{ id: "Clock/ExponentialRetry", delaysMs: [100, 200, 400, 500], totalDelayMs: 1200 }])
    expect(verifyEngineReceipt(clean.receipt, "screenproof/effect-ui", ["model-checker"]).ok).toBe(true)

    const machine = verifyEffectMachine(cleanEffectMachineSpec)
    expect(machine.ok).toBe(true)

    const bridge = createTestHostBridge({
      initialState: { phase: "idle" },
      getControls: (s) => [{ id: "submit", label: s.phase, x: 0, y: 0, width: 120, height: 44, occluded: false, disabled: false }],
      onAction: (s, action) => (action === "submit" ? { phase: "submitted" } : s),
    })
    const adapter = fromEffectUiComponent({
      id: cleanEffectMachineSpec.id,
      initial: cleanEffectMachineSpec.initial,
      states: cleanEffectMachineSpec.stateVariants,
      transitions: cleanEffectMachineSpec.transitions,
      createDriver: async () => bridge,
    })
    expect(adapter.framework).toBe("effect-ui")
    expect(verifyStatechart(await adapter.extractStatechart()).ok).toBe(true)
    await bridge.invokeAction("submit")
    expect(bridge.getState().phase).toBe("submitted")
  })

  test("catches planted bugs across all Effect 4.2 service categories", () => {
    const buggy = verifyEffectUi(buggyEffectUiSpec)
    expect(buggy.ok).toBe(false)
    const rules = new Set(buggy.diagnostics.map((d) => d.ruleId))
    expect(rules.has("screenproof/effect-query-cache-key-collision")).toBe(true)
    expect(rules.has("screenproof/effect-infinite-page-reset-race")).toBe(true)
    expect(rules.has("screenproof/effect-infinite-duplicate-page")).toBe(true)
    expect(rules.has("screenproof/effect-stream-no-disconnect-pause")).toBe(true)
    expect(rules.has("screenproof/effect-stream-no-reconnect")).toBe(true)
    expect(rules.has("screenproof/effect-stream-revocation-not-terminal")).toBe(true)
    expect(rules.has("screenproof/effect-command-queue-race")).toBe(true)
    expect(rules.has("screenproof/effect-command-drop-race")).toBe(true)
    expect(rules.has("screenproof/effect-command-exhaust-race")).toBe(true)
    expect(rules.has("screenproof/effect-command-switch-race")).toBe(true)
    expect(rules.has("screenproof/effect-command-unhandled-error")).toBe(true)
    expect(rules.has("screenproof/effect-subscription-leak")).toBe(true)
    expect(rules.has("screenproof/effect-subscription-non-idempotent")).toBe(true)
    expect(rules.has("screenproof/effect-subscription-dangling")).toBe(true)
    expect(rules.has("screenproof/effect-subscription-live-leak")).toBe(true)
    expect(rules.has("screenproof/effect-retry-nondeterministic-clock")).toBe(true)
    expect(rules.has("screenproof/effect-layer-merge-interleaving")).toBe(true)
    expect(rules.has("screenproof/effect-schema-roundtrip")).toBe(true)
    expect(rules.has("screenproof/effect-tagged-error-non-exhaustive")).toBe(true)
  })
})

describe("Fixture 4: exact-app (0.x contracts & transport)", () => {
  test("compiles valid 0.x contract, emits unmodeled diagnostics on unknown directives, and rejects 2.0", async () => {
    const valid = compileExactContract(readFixture("exact-app", "contracts", "checkout.contract"))
    expect(valid.ok).toBe(true)
    expect(valid.unmodeled).toHaveLength(0)
    expect(verifyStatechart(valid.statechart).ok).toBe(true)
    expect(valid.linearSpec.logic).toBe("QF_LRA")
    expect(valid.views["idle"]?.children?.[0]?.actionId).toBe("pay")

    const unmodeled = compileExactContract(readFixture("exact-app", "contracts", "checkout-unmodeled.contract"))
    expect(unmodeled.ok).toBe(true)
    expect(unmodeled.unmodeled.map((d) => d.directive)).toEqual(["layout grid", "animate", "telemetry"])
    expect(unmodeled.unmodeled.every((d) => d.code === "unmodeled")).toBe(true)

    const unsupported = compileExactContract(readFixture("exact-app", "contracts", "future-unsupported.contract"))
    expect(unsupported.ok).toBe(false)
    expect(unsupported.diagnostics.some((d) => d.code === "unsupported-version")).toBe(true)

    const transport = createMockExactTransport()
    const driver = createExactDriver(transport)
    expect(await driver.listControls()).toEqual(["email-input", "pay-btn"])
    await driver.type("email-input", "qa@example.com")
    await driver.tap("pay-btn")
    await driver.clockAdvance(200)
    await driver.clockSettle()
    expect(await driver.state()).toEqual({ phase: "done", email: "qa@example.com", clockMs: 200 })

    const adapter = createExactAdapter(readFixture("exact-app", "contracts", "checkout.contract"), transport)
    expect(adapter.framework).toBe("exact")
    expect(verifyStatechart(await adapter.extractStatechart()).ok).toBe(true)
  })
})

describe("ESLint 9 / Oxlint plugin regression corpus", () => {
  test("detects unsafe iframe sandbox, dynamic eval escapes, and unannotated exhaustive-deps", () => {
    expect(configs.recommended.rules?.["screenproof/no-unsafe-iframe-sandbox"]).toBe("error")

    const sandboxRule = eslintRules["no-unsafe-iframe-sandbox"]
    const evalRule = eslintRules["no-dynamic-eval-escape"]
    const depsRule = eslintRules["require-deps-intent"]
    expect(sandboxRule && evalRule && depsRule).toBeDefined()
    if (!sandboxRule || !evalRule || !depsRule) return

    const badIframe: AstNode = {
      type: "JSXOpeningElement",
      name: { type: "JSXIdentifier", name: "iframe" },
      attributes: [{ type: "JSXAttribute", name: { type: "JSXIdentifier", name: "sandbox" }, value: { type: "Literal", value: "allow-scripts allow-same-origin" } }],
    }
    expect(runEslintRule(sandboxRule, [badIframe])).toHaveLength(1)

    const newFn: AstNode = { type: "NewExpression", callee: { type: "Identifier", name: "Function" }, loc: { start: { line: 1, column: 0 }, end: { line: 1, column: 16 } } }
    expect(runEslintRule(evalRule, [newFn])).toHaveLength(1)

    const badDisable: AstComment[] = [
      { type: "Line", value: " eslint-disable-next-line react-hooks/exhaustive-deps", loc: { start: { line: 3, column: 0 }, end: { line: 3, column: 50 } } },
    ]
    expect(runEslintRule(depsRule, [{ type: "Program" }], badDisable)).toHaveLength(1)
  })
})

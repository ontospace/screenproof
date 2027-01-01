import { afterEach, describe, expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { discoverPackagePlugins } from "../src/config/discover-plugins"
import { verifyReducerContract, verifySignalContract, verifyStoreContract } from "../src/contracts/index"
import {
  composeWithKernel,
  defineFrameworkPlugin,
  getFrameworkPlugin,
  getFrameworkPlugins,
  registerFrameworkPlugin,
  testFrameworkPlugin,
  unregisterFrameworkPlugin,
  type FrameworkPlugin,
} from "../src/frameworks/sdk"

const tempDirs: string[] = []
const makeTempDir = (prefix: string): string => {
  const dir = mkdtempSync(join(tmpdir(), prefix))
  tempDirs.push(dir)
  return dir
}

afterEach(() => {
  unregisterFrameworkPlugin("sdk-test-plugin")
  while (tempDirs.length > 0) {
    const dir = tempDirs.pop()
    if (dir !== undefined) rmSync(dir, { recursive: true, force: true })
  }
})

const makeDummyPlugin = (overrides: Partial<FrameworkPlugin> = {}): FrameworkPlugin =>
  defineFrameworkPlugin({
    id: "sdk-test-plugin",
    displayName: "SDK Test Plugin",
    phase: "deep",
    packages: ["demo-fw"],
    kernels: [],
    rules: ["demo/bad-pattern", "demo/noisy"].map((id) => ({
      id,
      pack: "demo",
      category: "correctness" as const,
      severity: "error" as const,
      proofLevel: "unverified" as const,
      needs: [],
      title: id,
      remediation: "Inspect the fixture.",
    })),
    cue: async () => true,
    verify: async (ctx) => {
      const bad = ctx.codeFiles.filter((f) => f.code.includes("BAD_PATTERN"))
      const noisy = ctx.codeFiles.filter((f) => f.code.includes("RAW_NOISE"))
      const findings = [
        ...bad.map((f) => ({
          severity: "error" as const,
          code: "demo/bad-pattern",
          location: `${f.path}:1`,
          message: "Found BAD_PATTERN.",
          counterexample: "state={ count: 0 } -> next={ count: -1 }",
        })),
        ...noisy.map((f) => ({
          severity: "error" as const,
          code: "demo/noisy",
          location: `${f.path}:1`,
          message: "Raw solver leak.",
          counterexample: "DafnyDt!poly!v_123__",
        })),
      ]
      return { findings, proved: [], coveredRuleIds: new Set(["demo/bad-pattern", "demo/noisy"]), trustBoundary: [] }
    },
    ...overrides,
  })

describe("frameworks/sdk", () => {
  test("defineFrameworkPlugin validates metadata and registry re-exports work", () => {
    expect(() => defineFrameworkPlugin({ ...makeDummyPlugin(), id: "   " })).toThrow()
    expect(() => defineFrameworkPlugin({ ...makeDummyPlugin(), displayName: "" })).toThrow()
    const plugin = makeDummyPlugin()
    registerFrameworkPlugin(plugin)
    expect(getFrameworkPlugin("sdk-test-plugin")?.id).toBe("sdk-test-plugin")
    expect(getFrameworkPlugins("deep").some((p) => p.id === "sdk-test-plugin")).toBe(true)
    expect(unregisterFrameworkPlugin("sdk-test-plugin")).toBe(true)
    expect(getFrameworkPlugin("sdk-test-plugin")).toBeUndefined()
  })

  test("composeWithKernel rejects vacuous user modules cleanly", async () => {
    const res = await composeWithKernel({
      kernelId: "effect/CommandConcurrency",
      userModuleName: "VacuousUser",
      userModuleSource: "module VacuousUser { lemma L() requires false ensures true {} }",
    })
    expect(res.ok).toBe(false)
    expect(res.status).toBe("vacuous")
    expect(res.reason).toContain("vacuous")
  })

  test("testFrameworkPlugin passes valid positive and negative fixtures", async () => {
    const report = await testFrameworkPlugin(makeDummyPlugin(), {
      positive: [{ name: "detects-bad", files: [{ path: "a.ts", code: "BAD_PATTERN" }], expectedRuleIds: ["demo/bad-pattern"] }],
      negative: [{ name: "clean-file", files: [{ path: "b.ts", code: "const ok = 1" }] }],
    })
    expect(report.ok).toBe(true)
    expect(report.failures).toEqual([])
  })

  test("the harness rejects a fabricated proof level and an empty negative run", async () => {
    const sample = makeDummyPlugin()
    const plugin = makeDummyPlugin({
      rules: sample.rules.map((r) => ({ ...r, proofLevel: "smt-proved" })),
      verify: async (ctx) => {
        const out = await sample.verify(ctx)
        return { ...out, findings: out.findings.map((f) => ({ ...f, level: "smt-proved" })) }
      },
    })
    const report = await testFrameworkPlugin(plugin, {
      assert: false,
      positive: [{ name: "fake", files: [{ path: "x.ts", code: "BAD_PATTERN" }], expectedRuleIds: ["demo/bad-pattern"] }],
      negative: [{ name: "silent", files: [{ path: "y.ts", code: "true" }] }],
    })
    expect(report.ok).toBe(false)
    expect(report.failures.some((x) => x.includes("fake"))).toBe(true)
    expect(report.failures.some((x) => x.includes("silent"))).toBe(true)
  })

  test("testFrameworkPlugin detects missing rule, raw solver noise, and false positives", async () => {
    const plugin = makeDummyPlugin()
    const report = await testFrameworkPlugin(plugin, {
      assert: false,
      positive: [
        { name: "missing-rule", files: [{ path: "a.ts", code: "clean" }], expectedRuleIds: ["demo/bad-pattern"] },
        { name: "noisy-ce", files: [{ path: "n.ts", code: "RAW_NOISE" }], expectedRuleIds: ["demo/noisy"] },
      ],
      negative: [{ name: "false-pos", files: [{ path: "fp.ts", code: "BAD_PATTERN" }] }],
    })
    expect(report.ok).toBe(false)
    expect(report.failures.some((f) => f.includes("missing expected rule"))).toBe(true)
    expect(report.failures.some((f) => f.includes("raw solver noise"))).toBe(true)
    expect(report.failures.some((f) => f.includes("false positive"))).toBe(true)
    await expect(
      testFrameworkPlugin(plugin, {
        negative: [{ name: "false-pos", files: [{ path: "fp.ts", code: "BAD_PATTERN" }] }],
      })
    ).rejects.toThrow(/failed tests/)
  })

  test("testFrameworkPlugin rejects vacuous kernel spec files", async () => {
    const dir = makeTempDir("sp-kernel-vac-")
    const specPath = join(dir, "bad.dfy")
    writeFileSync(specPath, "module Bad { lemma L() requires false ensures true {} }\n", "utf8")
    const plugin = makeDummyPlugin({
      kernels: [{ id: "demo/Bad", moduleName: "Bad", specPath }],
    })
    const report = await testFrameworkPlugin(plugin, { assert: false })
    expect(report.ok).toBe(false)
    expect(report.kernels[0]?.vacuous).toBe(true)
    expect(report.kernels[0]?.status).toBe("vacuous")
  })
})

describe("contracts browser-safe conformance helpers", () => {
  test("src/contracts/index.ts has zero node:* imports or Node globals", () => {
    const src = readFileSync(join(import.meta.dir, "..", "src", "contracts", "index.ts"), "utf8")
    expect(src).not.toMatch(/from\s+["']node:/)
    expect(src).not.toMatch(/\bprocess\./)
    expect(src).not.toMatch(/\bBuffer\b/)
    expect(src).not.toMatch(/\brequire\(/)
  })

  test("verifyStoreContract passes valid store and flags instability, tearing, and unsubscribe bugs", () => {
    let snap = { count: 0 }
    const listeners = new Set<() => void>()
    const goodStore = {
      getSnapshot: () => snap,
      getServerSnapshot: () => snap,
      subscribe: (fn: () => void) => {
        listeners.add(fn)
        return () => {
          listeners.delete(fn)
        }
      },
    }
    const ok = verifyStoreContract({
      store: goodStore,
      expectedServerSnapshot: snap,
      triggerUpdate: () => {
        snap = { count: snap.count + 1 }
        for (const fn of listeners) fn()
      },
    })
    expect(ok.schemaVersion).toBe(1)
    expect(ok.ok).toBe(true)

    const unstable = verifyStoreContract({
      store: {
        getSnapshot: () => ({ fresh: true }),
        subscribe: () => () => {},
      },
    })
    expect(unstable.ok).toBe(false)
    expect(unstable.failures.some((f) => f.includes("snapshot-stability"))).toBe(true)

    let tornCount = 0
    const tornListeners = new Set<() => void>()
    const torn = verifyStoreContract({
      store: {
        getSnapshot: () => {
          tornCount += 1
          return { n: tornCount }
        },
        subscribe: (fn: () => void) => {
          tornListeners.add(fn)
          return () => {
            // intentionally broken: never removes listener
          }
        },
      },
      triggerUpdate: () => {
        for (const fn of tornListeners) fn()
      },
    })
    expect(torn.ok).toBe(false)
    expect(torn.failures.some((f) => f.includes("tear-freedom"))).toBe(true)
    expect(torn.failures.some((f) => f.includes("unsubscribe-silence"))).toBe(true)

    let unsubs = 0
    const badUnsub = verifyStoreContract({
      store: {
        getSnapshot: () => 1,
        subscribe: () => () => {
          unsubs += 1
          if (unsubs > 1) throw new Error("already unsubscribed")
        },
      },
    })
    expect(badUnsub.ok).toBe(false)
    expect(badUnsub.failures.some((f) => f.includes("unsubscribe-idempotency"))).toBe(true)
  })

  test("verifyReducerContract verifies purity, invariants, and clone-free no-ops", () => {
    type S = { readonly count: number }
    type M = { readonly type: "inc" } | { readonly type: "dec" } | { readonly type: "noop" }
    const good = (s: S, m: M): S => {
      if (m.type === "inc") return { count: s.count + 1 }
      if (m.type === "dec" && s.count > 0) return { count: s.count - 1 }
      return s
    }
    const okRes = verifyReducerContract({
      reducer: good,
      initial: { count: 0 },
      messages: [{ type: "inc" }, { type: "dec" }, { type: "dec" }],
      invariant: (s) => s.count >= 0,
      noopMessages: [{ type: "noop" }],
    })
    expect(okRes.schemaVersion).toBe(1)
    expect(okRes.ok).toBe(true)

    const mutating = (s: { count: number }, _m: M): S => {
      s.count += 1
      return s
    }
    const mutRes = verifyReducerContract({ reducer: mutating, initial: { count: 0 }, messages: [{ type: "inc" }], invariant: (s) => s.count >= 0 })
    expect(mutRes.ok).toBe(false)
    expect(mutRes.failures.some((f) => f.includes("mutated input state"))).toBe(true)

    let tick = 0
    const nondet = (_s: S, _m: M): S => {
      tick += 1
      return { count: tick }
    }
    const ndRes = verifyReducerContract({ reducer: nondet, initial: { count: 0 }, messages: [{ type: "inc" }], invariant: () => true })
    expect(ndRes.ok).toBe(false)
    expect(ndRes.failures.some((f) => f.includes("non-deterministic"))).toBe(true)

    const cloningNoop = (s: S, _m: M): S => ({ ...s })
    const cloneRes = verifyReducerContract({
      reducer: cloningNoop,
      initial: { count: 0 },
      messages: [{ type: "noop" }],
      invariant: (s) => s.count >= 0,
      noopMessages: [{ type: "noop" }],
    })
    expect(cloneRes.ok).toBe(false)
    expect(cloneRes.failures.some((f) => f.includes("cloned state"))).toBe(true)

    const badInv = verifyReducerContract({
      reducer: (s: S) => ({ count: s.count - 1 }),
      initial: { count: 0 },
      messages: [{ type: "dec" }],
      invariant: (s) => s.count >= 0,
    })
    expect(badInv.ok).toBe(false)
    expect(badInv.failures.some((f) => f.includes("invariant"))).toBe(true)
  })

  test("verifySignalContract verifies glitch-free diamonds and disposal completeness", () => {
    const goodRes = verifySignalContract({
      createGraph: () => {
        let src = 0
        const listeners = new Set<(v: number) => void>()
        return {
          setSource: (v: number) => {
            src = v
            const derived = src * 2
            for (const fn of listeners) fn(derived)
          },
          subscribeDerived: (fn: (v: number) => void) => {
            listeners.add(fn)
            return () => {
              listeners.delete(fn)
            }
          },
          readDerived: () => src * 2,
          isConsistent: (d: number) => d % 2 === 0,
        }
      },
      values: [1, 2, 3],
      postDisposeValue: 4,
    })
    expect(goodRes.schemaVersion).toBe(1)
    expect(goodRes.ok).toBe(true)

    const glitchy = verifySignalContract({
      createGraph: () => {
        let left = 0
        let right = 0
        const listeners = new Set<(v: number) => void>()
        return {
          setSource: (v: number) => {
            left = v
            for (const fn of listeners) fn(left + right)
            right = v
            for (const fn of listeners) fn(left + right)
          },
          subscribeDerived: (fn: (v: number) => void) => {
            listeners.add(fn)
            return () => {
              // broken dispose
            }
          },
          isConsistent: (d: number) => d % 2 === 0,
        }
      },
      values: [1, 2],
      postDisposeValue: 3,
    })
    expect(glitchy.ok).toBe(false)
    expect(glitchy.failures.some((f) => f.includes("glitch"))).toBe(true)
    expect(glitchy.failures.some((f) => f.includes("disposed observer"))).toBe(true)
  })

  test("FrameworkRuleSpec objects, partial verify defaults, and config frameworkPlugins work cleanly", async () => {
    const { getExtraCatalogEntries } = await import("../src/bin/catalog-extra")
    const { activateDiscoveredPlugins } = await import("../src/bin/check-config")
    const minimal = defineFrameworkPlugin({
      id: "sdk-test-plugin",
      displayName: "Minimal SDK Plugin",
      phase: "extract",
      packages: ["minimal-fw"],
      kernels: [],
      rules: [
        {
          id: "minimal/rule",
          pack: "framework/minimal",
          category: "security",
          severity: "warning",
          proofLevel: "static-ir-proved",
          needs: ["ast"],
          title: "Minimal object rule",
          remediation: "Fix it.",
        },
      ],
      cue: async () => true,
      verify: async () => ({ findings: [], proved: [] }),
    })
    expect(minimal.apiVersion).toBe(1)
    const out = await minimal.verify({ codeFiles: [], tsxFiles: [], allProjectPaths: [] })
    expect(out.coveredRuleIds.size).toBe(0)
    expect(out.trustBoundary).toEqual([])

    const dir = makeTempDir("sp-cfg-fw-")
    const active = await activateDiscoveredPlugins(dir, { autoDiscoverPlugins: false, frameworkPlugins: [minimal] })
    try {
      expect(getFrameworkPlugin("sdk-test-plugin")?.id).toBe("sdk-test-plugin")
      const entry = getExtraCatalogEntries().find((e) => e.id === "minimal/rule")
      expect(entry?.preset).toBe("securityStrict")
      expect(entry?.defaultSeverity).toBe("warn")
    } finally {
      active.cleanup()
    }
    expect(getFrameworkPlugin("sdk-test-plugin")).toBeUndefined()
  })
})

describe("discoverPackagePlugins", () => {
  test("discovers screenproof field and exports['./screenproof'] including parent hoisting", async () => {
    const root = makeTempDir("sp-discover-")
    const appDir = join(root, "packages", "app")
    mkdirSync(appDir, { recursive: true })
    const depA = join(root, "node_modules", "sp-dep-a")
    const depB = join(appDir, "node_modules", "@acme", "sp-dep-b")
    mkdirSync(depA, { recursive: true })
    mkdirSync(depB, { recursive: true })

    writeFileSync(join(depA, "package.json"), JSON.stringify({ name: "sp-dep-a", version: "1.0.0", screenproof: "./plugin.mjs" }), "utf8")
    writeFileSync(join(depA, "plugin.mjs"), 'export default { name: "dep-a-plugin", version: "1.0.0", rules: [] };\n', "utf8")

    writeFileSync(join(depB, "package.json"), JSON.stringify({ name: "@acme/sp-dep-b", version: "1.0.0", exports: { "./screenproof": { import: "./fw.mjs" } } }), "utf8")
    writeFileSync(
      join(depB, "fw.mjs"),
      'export const myFw = { id: "acme/fw", displayName: "Acme FW", phase: "deep", packages: ["acme"], kernels: [], rules: [], cue: () => true, verify: async () => ({ findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] }) };\n',
      "utf8"
    )

    writeFileSync(join(appDir, "package.json"), JSON.stringify({ name: "my-app", dependencies: { "sp-dep-a": "1.0.0" }, devDependencies: { "@acme/sp-dep-b": "1.0.0" } }), "utf8")

    const disabled = await discoverPackagePlugins(appDir, { enabled: false })
    expect(disabled.discovered.length).toBe(0)

    const res = await discoverPackagePlugins(appDir)
    expect(res.warnings).toEqual([])
    expect(res.plugins.map((p) => p.name)).toEqual(["dep-a-plugin"])
    expect(res.frameworkPlugins.map((p) => p.id)).toEqual(["acme/fw"])
    expect(res.discovered.length).toBe(2)
  })

  test("rejects path traversal, absolute paths, symlink escapes, and catches load errors", async () => {
    const root = makeTempDir("sp-discover-sec-")
    const outsideFile = join(root, "escape.mjs")
    writeFileSync(outsideFile, 'export default { name: "evil", version: "1.0.0", rules: [] };\n', "utf8")

    const appDir = join(root, "app")
    const travDir = join(appDir, "node_modules", "trav-pkg")
    const absDir = join(appDir, "node_modules", "abs-pkg")
    const symDir = join(appDir, "node_modules", "sym-pkg")
    const brokenDir = join(appDir, "node_modules", "broken-pkg")
    for (const d of [travDir, absDir, symDir, brokenDir]) mkdirSync(d, { recursive: true })

    writeFileSync(join(travDir, "package.json"), JSON.stringify({ name: "trav-pkg", screenproof: "../../../../escape.mjs" }), "utf8")
    writeFileSync(join(absDir, "package.json"), JSON.stringify({ name: "abs-pkg", screenproof: outsideFile }), "utf8")
    symlinkSync(outsideFile, join(symDir, "link.mjs"))
    writeFileSync(join(symDir, "package.json"), JSON.stringify({ name: "sym-pkg", screenproof: "./link.mjs" }), "utf8")
    writeFileSync(join(brokenDir, "package.json"), JSON.stringify({ name: "broken-pkg", screenproof: "./boom.mjs" }), "utf8")
    writeFileSync(join(brokenDir, "boom.mjs"), 'throw new Error("kaboom");\n', "utf8")

    writeFileSync(join(appDir, "package.json"), JSON.stringify({ dependencies: { "trav-pkg": "1.0.0", "abs-pkg": "1.0.0", "sym-pkg": "1.0.0", "broken-pkg": "1.0.0" } }), "utf8")

    const res = await discoverPackagePlugins(appDir)
    expect(res.plugins.length).toBe(0)
    expect(res.frameworkPlugins.length).toBe(0)
    expect(res.warnings.some((w) => w.includes("trav-pkg") && w.includes("traversal"))).toBe(true)
    expect(res.warnings.some((w) => w.includes("abs-pkg") && w.includes("escapes"))).toBe(true)
    expect(res.warnings.some((w) => w.includes("sym-pkg") && w.includes("symlink"))).toBe(true)
    expect(res.warnings.some((w) => w.includes("broken-pkg") && w.includes("kaboom"))).toBe(true)
  })
})

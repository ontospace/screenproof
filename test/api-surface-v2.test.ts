import { describe, expect, test } from "bun:test"
import { formatAgentReceiptOutput } from "../src/bin/agent-output"
import { validateScreenproofConfig } from "../src/config/load"
import * as contractsMod from "../src/contracts/index"
import { BUILTIN_FRAMEWORK_PLUGINS } from "../src/frameworks/index"
import * as reactMod from "../src/react/index"
import { createReceipt } from "../src/receipt"
import * as verifyMod from "../src/verify/index"

describe("v2 public API surface", () => {
  test("zero colliding exports between @ontoapp/screenproof/contracts and @ontoapp/screenproof/react", () => {
    const contractKeys = new Set(Object.keys(contractsMod))
    const collisions = Object.keys(reactMod).filter((k) => contractKeys.has(k))
    expect(collisions).toEqual([])
  })

  test("@ontoapp/screenproof/verify hides internal plumbing and lopsided framework leaks", () => {
    const verifyKeys = new Set(Object.keys(verifyMod))
    const forbidden = [
      "getActiveBayleafChildCount",
      "getActiveSmtChildCount",
      "createWorkerPool",
      "runPool",
      "PoolAbortedError",
      "resolvePoolConcurrency",
      "loadTypeScript",
      "stripDafnyComments",
      "stripSmtCommentsAndStrings",
      "fastCalleeName",
      "fastNodeText",
      "tarjanScc",
      "buildSmtOpts",
      "buildActionSelector",
      "escapeCssAttrValue",
      "verifyEffectSpecWithBayleaf",
      "verifyExpoNavigationWithBayleaf",
      "verifyExpoOfflineSyncWithBayleaf",
      "verifyExactContractWithBayleaf",
      "verifyExactMachineWithBayleaf",
      "verifyExactProductWithBayleaf",
    ]
    for (const key of forbidden) {
      expect(verifyKeys.has(key)).toBe(false)
    }
  })

  test("all built-in framework plugins declare apiVersion: 1 and structured FrameworkRuleSpec rules", () => {
    expect(BUILTIN_FRAMEWORK_PLUGINS.length).toBe(14)
    for (const plugin of BUILTIN_FRAMEWORK_PLUGINS) {
      expect(plugin.apiVersion).toBe(1)
      for (const rule of plugin.rules) {
        expect(Array.isArray(rule)).toBe(false)
        expect(typeof rule.id).toBe("string")
        expect(typeof rule.remediation).toBe("string")
      }
    }
  })

  test("validateScreenproofConfig accepts v2 keys and warns on removed z3TimeoutMs", () => {
    const clean = validateScreenproofConfig({
      schemaVersion: 1,
      mode: "library",
      autoDiscoverPlugins: true,
      frameworkPlugins: [],
      extends: ["recommended"],
      engines: { smtTimeoutMs: 5000 },
    })
    expect(clean.warnings).toEqual([])

    const legacy = validateScreenproofConfig({
      engines: { z3TimeoutMs: 5000 },
    })
    expect(legacy.warnings.some((w) => w.includes("z3TimeoutMs"))).toBe(true)
  })

  test("VerificationReceipt and agent output emit schemaVersion: 1 without legacy version field", () => {
    const receipt = createReceipt({ target: "src", proved: [] })
    expect(receipt.schemaVersion).toBe(1)
    expect("version" in receipt).toBe(false)

    const agent = JSON.parse(formatAgentReceiptOutput(receipt, 0)) as Record<string, unknown>
    expect(agent.schemaVersion).toBe(1)
    expect("version" in agent).toBe(false)
  })
})

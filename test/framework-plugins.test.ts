import { describe, expect, test } from "bun:test"
import { getExtraCatalogEntries } from "../src/bin/catalog-extra"
import {
  BUILTIN_FRAMEWORK_PLUGINS,
  getAllFrameworkKernelSpecs,
  getFrameworkPlugins,
  registerFrameworkPlugin,
  runFrameworkPlugins,
  unregisterFrameworkPlugin,
  type FrameworkPlugin,
} from "../src/frameworks/index"
import { shouldUseParallelShards } from "../src/verify/shard-dispatch"

describe("framework plugins", () => {
  test("registers all 14 built-in framework plugins and 26 kernels", () => {
    const ids = BUILTIN_FRAMEWORK_PLUGINS.map((p) => p.id)
    expect(ids).toEqual(["react", "effect", "expo", "exact", "vue", "svelte", "solid", "angular", "nextjs", "http", "db", "prisma", "web", "node"])
    expect(getFrameworkPlugins().map((p) => p.id)).toEqual(expect.arrayContaining(ids))
    expect(getAllFrameworkKernelSpecs().length).toBe(26)
  })

  test("supports registering and running a custom framework plugin without editing core files", async () => {
    const customId = "test-vue-plugin"
    const ruleId = "deep/vue/reactive-destructure-loss"
    const plugin: FrameworkPlugin = {
      apiVersion: 1,
      id: customId,
      displayName: "Vue Test Plugin",
      phase: "deep",
      packages: ["vue"],
      kernels: [{ id: "vue/Reactivity", moduleName: "VueReactivity" }],
      rules: [
        {
          id: ruleId,
          pack: "deep/vue",
          category: "correctness",
          severity: "error",
          proofLevel: "static-ir-proved",
          needs: ["ast"],
          title: "Destructuring reactive props loses reactivity",
          remediation: "Use toRefs(props).",
        },
      ],
      cue: (ctx) => ctx.codeFiles.some((f) => f.code.includes("defineProps")),
      verify: async (ctx) => ({
        findings: [
          {
            severity: "error",
            code: ruleId,
            location: `${ctx.codeFiles[0]?.path ?? "App.vue"}:1`,
            message: "Destructured defineProps loses reactivity.",
            level: "static-ir-proved",
          },
        ],
        proved: [],
        coveredRuleIds: new Set([ruleId]),
        trustBoundary: [],
      }),
    }

    registerFrameworkPlugin(plugin)
    try {
      expect(getAllFrameworkKernelSpecs().some((k) => k.id === "vue/Reactivity")).toBe(true)
      expect(getExtraCatalogEntries().some((entry) => entry.id === ruleId)).toBe(true)

      const out = await runFrameworkPlugins(
        {
          codeFiles: [{ path: "Counter.ts", code: "const { count } = defineProps(['count'])" }],
          tsxFiles: [],
          allProjectPaths: ["Counter.ts"],
        },
        "deep"
      )
      expect(out.findings.some((f) => f.code === ruleId)).toBe(true)
      expect(out.coveredRuleIds.has(ruleId)).toBe(true)
    } finally {
      expect(unregisterFrameworkPlugin(customId)).toBe(true)
    }

    expect(getAllFrameworkKernelSpecs().some((k) => k.id === "vue/Reactivity")).toBe(false)
    expect(getExtraCatalogEntries().some((entry) => entry.id === ruleId)).toBe(false)
  })

  test("disables parallel worker sharding when custom framework plugins are registered", () => {
    const manyFiles = Array.from({ length: 65 }, (_, i) => `file${i}.ts`)
    expect(shouldUseParallelShards(manyFiles, false, false, true)).toBe(false)
  })
})

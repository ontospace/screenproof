import { expect, test } from "bun:test"
import { asAnalysisPlugin, nodePlugin, runPlugin, standardCatalog, webPlugin } from "../src/authoring"
import { nodeFrameworkPlugin, webFrameworkPlugin } from "../src/frameworks"
import { isCatalogRuleInPresets } from "../src/kernel/presets"
import { verifyEngineReceipt } from "../src/receipt"

const scenarios = [
  {
    adapter: nodeFrameworkPlugin,
    plugin: nodePlugin,
    preset: "backend",
    id: "node/eventemitter-unhandled-error",
    setup: 'import {EventEmitter as Bus} from "node:events"; const events=new Bus();',
    error: 'events.emit("error",new Error("unobserved"));',
    safe: 'events.on("error",()=>{});events.emit("error",new Error("observed"));',
  },
  {
    adapter: webFrameworkPlugin,
    plugin: webPlugin,
    preset: "frontend",
    id: "web/blob-url-lifecycle-race",
    setup: 'const image=new Image();const ref=URL.createObjectURL(new Blob(["a"]));',
    error: "image.src=ref;URL.revokeObjectURL(ref);",
    safe: "URL.revokeObjectURL(ref);",
  },
  {
    adapter: webFrameworkPlugin,
    plugin: webPlugin,
    preset: "frontend",
    id: "web/transferable-use-after-transfer",
    setup: "const buf=new ArrayBuffer(8); const next=structuredClone(buf,{transfer:[buf]});",
    error: "buf.slice(0);",
    safe: "next.slice(0);",
  },
] as const

for (const { adapter, plugin, preset, id, setup, error, safe } of scenarios) {
  test(
    id + " uses the selected source model and preserves the certified polarity",
    async () => {
      expect(plugin.rules.filter((r) => r.id === id)).toHaveLength(1)
      const entry = standardCatalog.find((r) => r.id === id)!
      expect(isCatalogRuleInPresets(entry, new Set([preset]))).toBe(true)
      expect(isCatalogRuleInPresets(entry, new Set(["recommended"]))).toBe(false)
      const options = { config: { extends: [], rules: { [id]: "error" as const } }, bayleafBackend: "native" as const }
      const failure = await runPlugin(plugin, { "entry.ts": setup + "\n" + error }, options)
      expect(failure.findings).toMatchObject([{ code: id, severity: "error" }])
      expect(verifyEngineReceipt(failure.findings[0]?.receipt, id, ["bayleaf"])).toMatchObject({ ok: true, meta: { projection: "violated" } })
      // Transfer and use are distinct obligations. The transfer itself can be legal.
      for (const passed of failure.proved) {
        expect(passed.ruleId).toBe(id)
        expect(passed.subject).not.toBe(failure.findings[0]!.location)
        expect(verifyEngineReceipt(passed.receipt, id, ["bayleaf"])).toMatchObject({ ok: true, meta: { projection: "holds" } })
      }
      const result = await runPlugin(asAnalysisPlugin(adapter), { "entry.ts": setup + "\n" + safe }, options)
      expect(result.findings).toEqual([])
      expect(result.proved.length).toBeGreaterThan(0)
      for (const claim of result.proved) {
        expect(claim.ruleId).toBe(id)
        expect(verifyEngineReceipt(claim.receipt, id, ["bayleaf"])).toMatchObject({ ok: true, meta: { projection: "holds" } })
      }
    },
    30000
  )
}

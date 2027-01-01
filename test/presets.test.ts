import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { filterRulesByProfile, RULE_CATALOG } from "../src/bin/catalog"
import { applyConfigSeverities, buildRuleSeverityMap, resolveEffectiveConfig } from "../src/bin/check-config"
import { isCatalogRuleInPresets } from "../src/bin/presets-map"
import { validateScreenproofConfig } from "../src/config/load"
import { presets } from "../src/kernel/define"
import type { PresetName } from "../src/kernel/types"

const ROOT = resolve(import.meta.dir, "..")
const SRC_CLI = join(ROOT, "src/bin/screenproof.ts")

describe("screenproof presets", () => {
  test("all 11 presets are recognized by presets map and config validator", () => {
    const expected: readonly PresetName[] = [
      "recommended",
      "strict",
      "backend",
      "frontend",
      "contracts",
      "a11yStrict",
      "securityStrict",
      "compliance",
      "agentic",
      "performance",
      "all",
    ]
    expect(Object.keys(presets).sort()).toEqual([...expected].sort())
    const validation = validateScreenproofConfig({ schemaVersion: 1, extends: expected })
    expect(validation.warnings).toEqual([])
  })

  test("recommended includes critical backend, security, auth, and jank rules while keeping strict policies opt-in", () => {
    const rec = new Set<PresetName>(["recommended"])
    const byId = new Map(RULE_CATALOG.map((r) => [r.id, r]))

    for (const id of [
      "nextjs/server-action-auth",
      "nextjs/cache-tenant-isolation",
      "nextjs/redirect-swallowed",
      "nextjs/route-handler-auth",
      "http/double-response",
      "http/unauthenticated-mutation",
      "http/ssrf-url-bypass",
      "http/path-traversal-bypass",
      "db/transaction-leak",
      "db/toctou-double-spend",
      "db/webhook-non-idempotent",
      "db/lock-unreleased",
      "prisma/tx-client-escape",
      "prisma/tenant-scope-missing",
      "prisma/find-then-create-race",
      "prisma/sensitive-field-leak",
      "deep/security/auth/idp-mixup",
      "deep/security/tenant-purge/stale-async-write",
      "deep/security/rsc/flight-secret-leak",
      "deep/jank/forced-reflow-loop-cycle",
      "deep/jank/frame-budget-exceeded",
      "deep/jank/non-passive-scroll-listener",
      "deep/jank/layout-triggering-animation",
      "deep/systems/css-stacking-context-occlusion",
    ]) {
      const rule = byId.get(id)
      expect(rule, `missing rule ${id}`).toBeDefined()
      expect(isCatalogRuleInPresets(rule!, rec), `${id} should be in recommended`).toBe(true)
    }

    for (const id of [
      "a11y/text-expansion",
      "security/incontext-clickjacking",
      "compliance/consent-cancel-symmetry",
      "agentic/dual-lattice-ifc",
      "deep/jank/transition-all",
      "deep/jank/gpu-layer-explosion",
    ]) {
      const rule = byId.get(id)
      expect(rule, `missing rule ${id}`).toBeDefined()
      expect(isCatalogRuleInPresets(rule!, rec), `${id} should stay opt-in`).toBe(false)
    }
  })

  test("backend, frontend, contracts, and strict partition rules cleanly", () => {
    const byId = new Map(RULE_CATALOG.map((r) => [r.id, r]))
    const backend = new Set<PresetName>(["backend"])
    const frontend = new Set<PresetName>(["frontend"])
    const contracts = new Set<PresetName>(["contracts"])
    const strict = new Set<PresetName>(["strict"])
    const perf = new Set<PresetName>(["performance"])

    expect(isCatalogRuleInPresets(byId.get("prisma/tx-client-escape")!, backend)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("http/ssrf-url-bypass")!, backend)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("react/lost-updates")!, backend)).toBe(false)
    expect(isCatalogRuleInPresets(byId.get("deep/jank/frame-budget-exceeded")!, backend)).toBe(false)

    expect(isCatalogRuleInPresets(byId.get("react/lost-updates")!, frontend)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("deep/jank/frame-budget-exceeded")!, frontend)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("prisma/tx-client-escape")!, frontend)).toBe(false)
    expect(isCatalogRuleInPresets(byId.get("http/ssrf-url-bypass")!, frontend)).toBe(false)

    expect(isCatalogRuleInPresets(byId.get("ts/div-by-zero")!, contracts)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("ts/contract-violation")!, contracts)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("prove/refuted")!, contracts)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("react/lost-updates")!, contracts)).toBe(false)

    expect(isCatalogRuleInPresets(byId.get("a11y/contrast")!, strict)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("security/xs-leak-headers")!, strict)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("deep/jank/transition-all")!, strict)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("deep/jank/transition-all")!, perf)).toBe(true)
    expect(isCatalogRuleInPresets(byId.get("deep/jank/frame-budget-exceeded")!, perf)).toBe(true)
  })

  test("filterRulesByProfile matches buildRuleSeverityMap and explicit rules re-enable disabled rules", () => {
    const standardRules = new Set(filterRulesByProfile("standard").map((r) => r.id))
    const stdMap = buildRuleSeverityMap({ extends: ["recommended"] })
    for (const rule of RULE_CATALOG) {
      expect(stdMap.get(rule.id) !== "off", `mismatch for ${rule.id}`).toBe(standardRules.has(rule.id))
    }

    const strictCfg = resolveEffectiveConfig({ extends: ["recommended"] }, "strict")
    expect(strictCfg.extends).toContain("strict")

    const backendMap = buildRuleSeverityMap({
      extends: ["backend"],
      rules: { "deep/jank/transition-all": "error" },
    })
    expect(backendMap.get("react/lost-updates")).toBe("off")
    expect(backendMap.get("deep/jank/transition-all")).toBe("error")

    const filtered = applyConfigSeverities(
      [
        { severity: "error", code: "react/lost-updates", location: "a.tsx:1", message: "m" },
        { severity: "warning", code: "deep/jank/transition-all", location: "a.css:1", message: "m" },
      ],
      { extends: ["backend"], rules: { "deep/jank/transition-all": "error" } },
      backendMap
    )
    expect(filtered.length).toBe(1)
    expect(filtered[0]?.code).toBe("deep/jank/transition-all")
    expect(filtered[0]?.severity).toBe("error")
  })

  test("screenproof init selects backend preset for pure server repos and recommended for frontend apps", () => {
    const tmp = mkdtempSync(join(tmpdir(), "sp-init-presets-"))
    try {
      const apiDir = join(tmp, "api")
      const webDir = join(tmp, "web")
      writeFileSync(join(tmp, "placeholder"), "")
      const mk = (d: string, pkg: object) => {
        mkdirSync(d, { recursive: true })
        writeFileSync(join(d, "package.json"), JSON.stringify(pkg))
      }
      mk(apiDir, { name: "api", dependencies: { express: "^5.0.0", "@prisma/client": "^6.0.0" } })
      mk(webDir, { name: "web", dependencies: { react: "^19.0.0" } })

      const r1 = spawnSync(process.execPath, [SRC_CLI, "init", apiDir], { encoding: "utf8" })
      expect(r1.status).toBe(0)
      const c1 = JSON.parse(readFileSync(join(apiDir, "screenproof.config.json"), "utf8")) as { extends: string[]; engines: { browserEngine: string } }
      expect(c1.extends).toEqual(["backend"])
      expect(c1.engines.browserEngine).toBe("off")

      const r2 = spawnSync(process.execPath, [SRC_CLI, "init", webDir], { encoding: "utf8" })
      expect(r2.status).toBe(0)
      const c2 = JSON.parse(readFileSync(join(webDir, "screenproof.config.json"), "utf8")) as { extends: string[]; engines: { browserEngine: string } }
      expect(c2.extends).toEqual(["recommended"])
      expect(c2.engines.browserEngine).toBe("auto")
    } finally {
      rmSync(tmp, { recursive: true, force: true })
    }
  })
})

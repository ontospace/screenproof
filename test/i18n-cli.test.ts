import { expect, test } from "bun:test"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import type { VerificationReceipt } from "../src/receipt"

test("CLI composes real namespaced catalogs, TypeScript calls and authored models", () => {
  const root = mkdtempSync(join(tmpdir(), "screenproof-i18n-cli-"))
  const rule = "core/i18n-cldr"
  try {
    mkdirSync(join(root, "locales/en"), { recursive: true })
    writeFileSync(join(root, "locales/en/common.json"), '{"status":{"ready":"Ready"}}')
    writeFileSync(join(root, "screenproof.config.json"), JSON.stringify({ extends: [], rules: { [rule]: "error" } }))
    writeFileSync(join(root, "model.i18n.json"), JSON.stringify({ sourceLocale: "en", catalogs: { en: { title: "Title" } } }))
    const run = (): { report: VerificationReceipt; exitCode: number | null } => {
      const process = Bun.spawnSync({
        cmd: [Bun.argv[0]!, resolve(import.meta.dir, "../src/bin/screenproof.ts"), "check", ".", "--no-cache", "--format", "json"],
        cwd: root,
        timeout: 15_000,
      })
      expect(process.stderr.toString()).not.toContain("Panic")
      return { report: JSON.parse(process.stdout.toString()) as VerificationReceipt, exitCode: process.exitCode }
    }
    const example = `
      import { useTranslation } from "react-i18next";
      export function row(kind: "ready" | "missing") {
        const { t: say } = useTranslation("common", { keyPrefix: "status" });
        return say(kind);
      }
    `
    writeFileSync(join(root, "row.ts"), example)
    const failed = run()
    expect(failed.exitCode).toBe(1)
    const finding = failed.report.findings.find((item) => item.code === rule)
    expect(finding).toMatchObject({ severity: "error", level: "model-checked", location: expect.stringMatching(/^row\.ts:/) })
    expect(JSON.parse(finding!.counterexample!)).toMatchObject({ keys: ["common.status.missing"], inputs: { kind: "missing" } })
    expect(failed.report.proved.some((claim) => claim.ruleId === rule && claim.subject === rule)).toBe(false)

    writeFileSync(join(root, "row.ts"), example.replace("return say(kind);", 'if (kind === "ready") return say(kind);'))
    const passed = run()
    expect(passed.exitCode).toBe(0)
    expect(passed.report.findings.some((item) => item.code === rule)).toBe(false)
    expect(
      passed.report.proved
        .filter((claim) => claim.ruleId === rule)
        .map((claim) => [claim.subject, claim.level])
        .sort()
    ).toEqual([
      ["Source locale catalogs and translation calls", "model-checked"],
      [rule, "model-checked"],
    ])
  } finally {
    rmSync(root, { recursive: true, force: true })
  }
}, 35_000)

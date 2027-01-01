import { afterEach, describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { existsSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { encodeReplayToken } from "../src/testing/index"
import pkg from "../package.json"

const ROOT = resolve(import.meta.dir, "..")
const CLI_PATH = join(ROOT, "src/bin/screenproof.ts")

const runCli = (args: readonly string[], cwd: string = ROOT) => {
  const res = spawnSync(process.execPath, [CLI_PATH, ...args], {
    cwd,
    encoding: "utf8",
    timeout: 15_000,
  })
  return {
    status: res.status ?? -1,
    stdout: res.stdout ?? "",
    stderr: res.stderr ?? "",
  }
}

const tempDirs: string[] = []
const makeTempDir = (): string => {
  const dir = mkdtempSync(join(tmpdir(), "screenproof-cli-test-"))
  tempDirs.push(dir)
  return dir
}

afterEach(() => {
  while (tempDirs.length > 0) {
    const dir = tempDirs.pop()
    if (dir !== undefined) rmSync(dir, { recursive: true, force: true })
  }
})

describe("screenproof CLI", () => {
  test("--help prints usage, commands, and exit codes", () => {
    const res = runCli(["--help"])
    expect(res.status).toBe(0)
    expect(res.stdout).toContain("screenproof v")
    for (const cmd of ["check", "prove", "fuzz", "diff", "statechart", "crawl", "replay", "rules", "explain", "init", "skill"]) {
      expect(res.stdout).toContain(cmd)
    }
    expect(res.stdout).toContain("130")
  })

  test("--version prints package.json version", () => {
    const res = runCli(["--version"])
    expect(res.status).toBe(0)
    expect(res.stdout.trim()).toBe(pkg.version)
  })

  test("invalid flag and invalid option values exit 2", () => {
    expect(runCli(["--does-not-exist"]).status).toBe(2)
    expect(runCli(["check", "--profile", "bogus"]).status).toBe(2)
    expect(runCli(["crawl", "--engine", "safari", "http://127.0.0.1:9999"]).status).toBe(2)
    expect(runCli(["crawl"]).status).toBe(2)
    expect(runCli(["crawl", "not-a-url"]).status).toBe(2)
    expect(runCli(["unknown-command"]).status).toBe(2)
  })

  test("rules lists built-in catalog and supports --profile and --json", () => {
    const text = runCli(["rules"])
    expect(text.status).toBe(0)
    expect(text.stdout).toContain("core/statechart")
    expect(text.stdout).toContain("core/layout-overlap")
    expect(text.stdout).toContain("react/lost-updates")

    const fast = runCli(["rules", "--profile", "fast", "--json"])
    expect(fast.status).toBe(0)
    const fastParsed = JSON.parse(fast.stdout) as { profile: string; count: number; rules: Array<{ needs: string[] }> }
    expect(fastParsed.profile).toBe("fast")
    expect(fastParsed.count).toBeGreaterThan(0)
    expect(fastParsed.rules.every((r) => !r.needs.includes("bayleaf") && !r.needs.includes("smt"))).toBe(true)

    const all = runCli(["rules", "--profile", "all", "--json"])
    expect(all.status).toBe(0)
    const allParsed = JSON.parse(all.stdout) as { count: number }
    expect(allParsed.count).toBeGreaterThanOrEqual(150)
    expect(allParsed.count).toBeGreaterThan(fastParsed.count)
  })

  test("explain prints rule details and exits 2 on unknown or missing ID", () => {
    const ok = runCli(["explain", "core/statechart"])
    expect(ok.status).toBe(0)
    expect(ok.stdout).toContain("model-checked")
    expect(ok.stdout).toContain("Trust boundary:")
    expect(ok.stdout).toContain("Remediation:")

    const json = runCli(["explain", "core/layout-overlap", "--json"])
    expect(json.status).toBe(0)
    expect((JSON.parse(json.stdout) as { proofLevel: string }).proofLevel).toBe("interval-proved")

    expect(runCli(["explain"]).status).toBe(2)
    expect(runCli(["explain", "nonexistent/rule"]).status).toBe(2)
  })

  test("skill loads SKILL.md and all reference topics read-only", () => {
    const overview = runCli(["skill"])
    expect(overview.status).toBe(0)
    expect(overview.stdout).toContain("Agent loop")
    expect(overview.stdout).toContain("smt-proved")
    expect(overview.stdout).toContain("presets.recommended")
    expect(overview.stdout).toContain("blood-browser")
    expect(overview.stdout).toContain("Done means")

    const effect = runCli(["skill", "effect"])
    expect(effect.status).toBe(0)
    expect(effect.stdout).toContain("Effect 3.x and 4.2")
    expect(effect.stdout).toContain("TestHostBridge")

    for (const topic of ["react", "expo", "effect", "exact", "pillars", "browser", "prove", "ci"]) {
      const res = runCli(["skill", topic, "--json"])
      expect(res.status).toBe(0)
      const parsed = JSON.parse(res.stdout) as { topic: string; content: string }
      expect(parsed.topic).toBe(topic)
      expect(parsed.content.length).toBeGreaterThan(100)
    }

    expect(runCli(["skill", "unknown-topic"]).status).toBe(2)
  })

  test("replay decodes valid sp1_ token and rejects malformed tokens", () => {
    const token = encodeReplayToken({ v: 1, kind: "fuzz", seed: 42, runs: 50, messages: [{ type: "inc" }, { type: "dec" }] })
    const ok = runCli(["replay", token, "--json"])
    expect(ok.status).toBe(0)
    const parsed = JSON.parse(ok.stdout) as { ok: boolean; payload: { kind: string; seed: number; messages: unknown[] } }
    expect(parsed.ok).toBe(true)
    expect(parsed.payload.kind).toBe("fuzz")
    expect(parsed.payload.seed).toBe(42)
    expect(parsed.payload.messages).toHaveLength(2)

    expect(runCli(["replay", "not-a-token"]).status).toBe(2)
    expect(runCli(["replay"]).status).toBe(2)
  })

  test("init writes screenproof.config.json, supports --dry-run, and refuses to overwrite", () => {
    const dir = makeTempDir()
    const dry = runCli(["init", dir, "--dry-run"])
    expect(dry.status).toBe(0)
    expect(existsSync(join(dir, "screenproof.config.json"))).toBe(false)

    const created = runCli(["init", dir])
    expect(created.status).toBe(0)
    const configPath = join(dir, "screenproof.config.json")
    expect(existsSync(configPath)).toBe(true)
    const config = JSON.parse(readFileSync(configPath, "utf8")) as { extends: string[]; engines: { browserEngine: string } }
    expect(config.extends).toEqual(["recommended"])
    expect(config.engines.browserEngine).toBe("auto")

    const duplicate = runCli(["init", dir])
    expect(duplicate.status).toBe(2)
  })

  test("check --no-config and check --json emit valid VerificationReceipt schema", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "App.tsx"), 'export const App = () => <button type="button">Save</button>\n', "utf8")
    writeFileSync(join(dir, ".gitignore"), "ignored/\n", "utf8")
    mkdirSync(join(dir, "ignored"))
    writeFileSync(join(dir, "ignored", "Bad.tsx"), "export const Bad = () => <div onClick={() => {}} />\n", "utf8")

    const res = runCli(["check", dir, "--no-config", "--json"])
    expect(res.status).toBe(0)
    const receipt = JSON.parse(res.stdout) as {
      schemaVersion: number
      target: string
      passed: boolean
      inconclusive: boolean
      digest: string
      proved: Array<{ subject: string; property: string; level: string; detail: string }>
      trustBoundary: Array<{ surface: string; reason: string; mitigation: string }>
      findings: unknown[]
    }
    expect(receipt.schemaVersion).toBe(1)
    expect(receipt.target).toBe(dir)
    expect(receipt.passed).toBe(true)
    expect(typeof receipt.inconclusive).toBe("boolean")
    expect(receipt.digest.startsWith("sp1-")).toBe(true)
    expect(Array.isArray(receipt.proved)).toBe(true)
    expect(Array.isArray(receipt.trustBoundary)).toBe(true)
    expect(Array.isArray(receipt.findings)).toBe(true)
    expect(receipt.trustBoundary.some((item) => item.surface.includes("@ontoapp/screenproof/eslint"))).toBe(true)

    const agent = runCli(["check", dir, "--no-config", "--agent"])
    expect(agent.status).toBe(0)
    const agentObj = JSON.parse(agent.stdout) as { schemaVersion: number; status: string; exitCode: number; digest: string }
    expect(agentObj.schemaVersion).toBe(1)
    expect(agentObj.exitCode).toBe(0)
    expect(agentObj.digest.startsWith("sp1-")).toBe(true)
  })

  test("check --strict exits 2 on missing --config and 3 on --max-files cap", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "a.ts"), "export const a = 1\n", "utf8")
    writeFileSync(join(dir, "b.ts"), "export const b = 2\n", "utf8")

    expect(runCli(["check", dir, "--config", "missing.json"]).status).toBe(2)

    const capped = runCli(["check", dir, "--no-config", "--max-files", "1", "--strict", "--json"])
    expect(capped.status).toBe(3)
    const receipt = JSON.parse(capped.stdout) as { inconclusive: boolean; findings: Array<{ code: string }> }
    expect(receipt.inconclusive).toBe(true)
    expect(receipt.findings.some((f) => f.code === "cap/max-files")).toBe(true)
  })

  test("statechart --mermaid and --json work cleanly", () => {
    const dir = makeTempDir()
    const chartPath = join(dir, "chart.json")
    writeFileSync(
      chartPath,
      JSON.stringify({
        id: "counter",
        initial: "idle",
        nodes: [
          { id: "idle", kind: "atomic" },
          { id: "done", kind: "atomic", isTerminal: true },
        ],
        transitions: [{ id: "go", from: "idle", to: "done", event: "FINISH", kind: "normal" }],
      }),
      "utf8"
    )
    const mermaid = runCli(["statechart", chartPath, "--mermaid"])
    expect(mermaid.status).toBe(0)
    expect(mermaid.stdout).toContain("stateDiagram")

    const json = runCli(["statechart", chartPath, "--json"])
    expect(json.status).toBe(0)
    expect((JSON.parse(json.stdout) as { ok: boolean }).ok).toBe(true)
  })

  test("check executes built-in plugin rules, honors screenproof.config.json, and writes populated --html report", () => {
    const dir = makeTempDir()
    mkdirSync(join(dir, "src"), { recursive: true })
    writeFileSync(
      join(dir, "src/CartButton.tsx"),
      `import { useState } from "react"\nexport function CartButton() {\n  const [count, setCount] = useState(0)\n  const add = () => setCount(count + 1)\n  return <button type="button" onClick={add}>{count}</button>\n}\nexport function DoubleAdd() {\n  const [count, setCount] = useState(0)\n  const twice = () => { setCount(count + 1); setCount(count + 1) }\n  return <button type="button" onClick={twice}>{count}</button>\n}\n`,
      "utf8"
    )
    writeFileSync(
      join(dir, "src/ProfileCard.tsx"),
      `import { useEffect, useState } from "react"\nexport function ProfileCard({ id }: { id: string }) {\n  const [name, setName] = useState("")\n  useEffect(() => {\n    fetch("/api/users/" + id).then((r) => r.json()).then((d) => setName(d.name))\n  }, [id])\n  return <p>{name}</p>\n}\n`,
      "utf8"
    )
    writeFileSync(join(dir, "src/EmbedBridge.tsx"), `export function sendMessage(msg: unknown) {\n  window.parent.postMessage(msg, "*")\n}\n`, "utf8")

    const reportPath = join(dir, "report.html")
    const res = runCli(["check", "src/", "--no-config", "--html", reportPath, "--json"], dir)
    expect(res.status).toBe(1)
    const receipt = JSON.parse(res.stdout) as { passed: boolean; findings: Array<{ code: string; location: string }> }
    expect(receipt.passed).toBe(false)
    const codes = receipt.findings.map((f) => f.code)
    // Only DoubleAdd queues two replacements in the same click.
    expect(receipt.findings.filter((f) => f.code === "react/lost-updates").map((f) => f.location)).toEqual(["CartButton.tsx:9"])
    expect(codes).toContain("react/lost-updates")
    expect(codes).toContain("react/async-unmount-race")
    expect(codes).toContain("core/postmessage-sandbox")

    const html = readFileSync(reportPath, "utf8")
    expect(html).toContain("sp-fail")
    expect(html).toContain("react/lost-updates")
    expect(html).toContain("41.96,20.45")

    writeFileSync(join(dir, "screenproof.config.json"), JSON.stringify({ extends: ["recommended"], rules: { "react/lost-updates": "off" } }), "utf8")
    const configured = runCli(["check", "src/", "--json"], dir)
    expect(configured.status).toBe(1)
    const configuredCodes = (JSON.parse(configured.stdout) as { findings: Array<{ code: string }> }).findings.map((f) => f.code)
    expect(configuredCodes).not.toContain("react/lost-updates")
    expect(configuredCodes).toContain("core/postmessage-sandbox")
  }, 20_000)

  test("check honors warn and off severities for JSX and deep findings in screenproof.config.json", () => {
    const dir = makeTempDir()
    writeFileSync(join(dir, "Bad.tsx"), "export const Bad = () => <div onClick={() => {}} />\n", "utf8")

    writeFileSync(join(dir, "screenproof.config.json"), JSON.stringify({ extends: ["recommended"], rules: { "non-control-click": "warn" } }), "utf8")
    const warned = runCli(["check", dir, "--json"], dir)
    expect(warned.status).toBe(0)
    const warnFindings = (JSON.parse(warned.stdout) as { findings: Array<{ code: string; severity: string }> }).findings
    expect(warnFindings.some((f) => f.code === "non-control-click" && f.severity === "warning")).toBe(true)

    writeFileSync(join(dir, "screenproof.config.json"), JSON.stringify({ extends: ["recommended"], rules: { "non-control-click": "off" } }), "utf8")
    const off = runCli(["check", dir, "--json"], dir)
    expect(off.status).toBe(0)
    const offFindings = (JSON.parse(off.stdout) as { findings: Array<{ code: string }> }).findings
    expect(offFindings.some((f) => f.code === "non-control-click")).toBe(false)
  }, 20_000)

  test("src/bin contains zero Bun.* globals and keeps files at or under 500 lines", () => {
    const files = readdirSync(join(ROOT, "src/bin"), { recursive: true, encoding: "utf8" }).filter((file) => file.endsWith(".ts"))
    expect(files).toContain("screenproof.ts")
    for (const file of files) {
      const content = readFileSync(join(ROOT, "src/bin", file), "utf8")
      expect(/\bBun\.[A-Za-z_]/.test(content)).toBe(false)
      expect(content.split(/\r?\n/).length).toBeLessThanOrEqual(500)
    }
  })
})

// Paired regression tests for CLI exit codes, prove file counts, multi-positional check,
// performance/render-identity rule filing, live browser oracle contrast/CLS, and single-file i18n/fast profile.
import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { createServer } from "node:http"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import { findRuleById } from "../src/bin/catalog"
import { runAnalyses } from "../src/kernel/analysis"
import { renderCost } from "../src/standard/formal"
import { runCrawlProbe } from "../src/standard/crawl-probe"
import { locales } from "../src/standard/locales"
import type { VerificationReceipt } from "../src/receipt"
import { buildProjectSnapshot, detectProjectFeatures, scanProjectFiles } from "../src/bin/fs-scan"

const SRC_CLI = resolve(import.meta.dir, "../src/bin/screenproof.ts")

const runCli = (args: readonly string[], cwd?: string, timeout = 30_000) => spawnSync(process.execPath, [SRC_CLI, ...args], { cwd, encoding: "utf8", timeout })

const withTempDir = async (fn: (dir: string) => Promise<void> | void): Promise<void> => {
  const dir = mkdtempSync(join(tmpdir(), "sp-wave4b-"))
  try {
    await fn(dir)
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

describe("screenproof fuzz exit codes", () => {
  test("valid machine exits 0, invariant failure exits 1, runtime throw exits 1, invalid exports exit 2", async () => {
    await withTempDir((dir) => {
      const passFile = join(dir, "pass-machine.ts")
      const failInvFile = join(dir, "fail-inv-machine.ts")
      const throwFile = join(dir, "throw-machine.ts")
      const badSampleFile = join(dir, "bad-sample-machine.ts")
      const badGenElemFile = join(dir, "bad-gen-elem-machine.ts")
      const missingInitFile = join(dir, "missing-init.ts")

      writeFileSync(
        passFile,
        `export const init = () => ({ count: 0 });
         export const update = (s: { count: number }, m: { type: "inc" }) => ({ state: { count: s.count + (m.type === "inc" ? 1 : 0) } });
         export const invariant = (s: { count: number }) => s.count >= 0;
         export const sampleMessages = [{ type: "inc" as const }];`
      )
      writeFileSync(
        failInvFile,
        `export const init = () => ({ count: 0 });
         export const update = (s: { count: number }) => ({ state: { count: s.count - 1 } });
         export const invariant = (s: { count: number }) => s.count >= 0;
         export const sampleMessages = [{ type: "dec" as const }];`
      )
      writeFileSync(
        throwFile,
        `export const init = () => ({ count: 0 });
         export const update = (_s: unknown) => { const x = undefined as any; return { count: x.count }; };
         export const invariant = () => true;
         export const sampleMessages = [{ type: "boom" as const }];`
      )
      writeFileSync(
        badSampleFile,
        `export const init = () => ({ count: 0 });
         export const update = (s: { count: number }) => s;
         export const sampleMessages = () => [{ type: "inc" }];`
      )
      writeFileSync(
        badGenElemFile,
        `export const init = () => ({ count: 0 });
         export const update = (s: { count: number }) => s;
         export const messageGenerators = ["not-a-function"];`
      )
      writeFileSync(missingInitFile, `export const update = (s: unknown) => s;`)

      const pass = runCli(["fuzz", passFile, "--runs", "20", "--seed", "7"], dir)
      expect(pass.status).toBe(0)

      const invFail = runCli(["fuzz", failInvFile, "--runs", "20", "--seed", "7"], dir)
      expect(invFail.status).toBe(1)
      expect(invFail.stdout).toContain("fuzz/invariant-violation")

      const threw = runCli(["fuzz", throwFile, "--runs", "20", "--seed", "7"], dir)
      expect(threw.status).toBe(1)
      expect(threw.stderr).toContain("threw:")

      const badSample = runCli(["fuzz", badSampleFile], dir)
      expect(badSample.status).toBe(2)
      expect(badSample.stderr).toContain("sampleMessages[]")

      const badGenElem = runCli(["fuzz", badGenElemFile], dir)
      expect(badGenElem.status).toBe(2)
      expect(badGenElem.stderr).toContain("messageGenerators[]")

      const missingInit = runCli(["fuzz", missingInitFile], dir)
      expect(missingInit.status).toBe(2)
      expect(missingInit.stderr).toContain("init()")
    })
  }, 30_000)
})

describe("screenproof prove file count", () => {
  test("reports exact candidate file count instead of 0 file(s)", async () => {
    await withTempDir((dir) => {
      const machine = join(dir, "counter.ts")
      writeFileSync(
        machine,
        `export type State = { count: number };
         export type Msg = { type: "inc" };
         export const init = (): State => ({ count: 0 });
         export const update = (s: State, m: Msg): State => m.type === "inc" && s.count < 10 ? { count: s.count + 1 } : s;
         export const invariant = (s: State): boolean => s.count >= 0 && s.count <= 10;`
      )
      const res = runCli(["prove", machine, "--no-cache"], dir, 45_000)
      expect(res.status).toBe(0)
      expect(res.stdout).toContain("1 proved across 1 file(s)")
      expect(res.stdout).not.toContain("across 0 file(s)")

      const emptyDir = join(dir, "empty")
      writeFileSync(join(dir, "empty.ts"), `export const value = 1;`)
      const none = runCli(["prove", join(dir, "empty.ts"), "--no-cache"], dir)
      expect(none.stdout).toContain("across 0 file(s)")
      expect(emptyDir).toBeTruthy()
    })
  }, 60_000)
})

describe("screenproof check multiple positional file arguments", () => {
  test("scans every positional file argument in either order", async () => {
    await withTempDir((dir) => {
      const cleanA = join(dir, "cleanA.ts")
      const cleanB = join(dir, "cleanB.ts")
      const buggy = join(dir, "buggy.tsx")
      writeFileSync(cleanA, `export const alpha = (x: number) => x + 1;\n`)
      writeFileSync(cleanB, `export const beta = (x: number) => x + 2;\n`)
      writeFileSync(buggy, `export const Bad = () => <a href="javascript:alert(1)">Click</a>;\n`)

      const bothClean = runCli(["check", cleanA, cleanB, "--no-config", "--profile", "fast", "--no-cache", "--json"], dir, 45_000)
      expect(bothClean.status).toBe(0)
      const cleanJson = JSON.parse(bothClean.stdout) as { scannedFiles: number; findings: VerificationReceipt["findings"] }
      expect(cleanJson.scannedFiles).toBe(2)

      for (const args of [
        [cleanA, buggy],
        [buggy, cleanA],
      ]) {
        const res = runCli(["check", ...args, "--no-config", "--profile", "fast", "--no-cache", "--json"], dir, 45_000)
        expect(res.status).toBe(1)
        const json = JSON.parse(res.stdout) as { scannedFiles: number; findings: VerificationReceipt["findings"] }
        expect(json.scannedFiles).toBe(2)
        expect(json.findings.some((f) => f.code === "javascript-url")).toBe(true)
      }
    })
  }, 90_000)
})

describe("performance/render-identity vs performance/dom-cardinality", () => {
  test("files context provider inline value and memo prop churn under performance/render-identity with accurate help text", async () => {
    await withTempDir(async (dir) => {
      const badCtx = `import { createContext, memo } from "react";
        const Ctx = createContext({ n: 0 });
        const Item = memo(() => <span>item</span>);
        export function ServerProvider({ n }: { n: number }) {
          const value = { n };
          return <Ctx.Provider value={value}><Item data={{ n }} /></Ctx.Provider>;
        }`
      const safeCtx = `import { createContext, memo, useMemo } from "react";
        const Ctx = createContext({ n: 0 });
        const Item = memo(() => <span>item</span>);
        export function ServerProvider({ n }: { n: number }) {
          const value = useMemo(() => ({ n }), [n]);
          return <Ctx.Provider value={value}><Item data={value} /></Ctx.Provider>;
        }`
      const nestedList = `export function Grid({ rows }: { rows: { items: string[] }[] }) {
        return <main>{rows.map((r) => <div>{r.items.map((x) => <span>{x}</span>)}</div>)}</main>;
      }`
      const enabled = new Set(["performance/dom-cardinality", "performance/render-identity"])

      const checkFile = async (name: string, content: string) => {
        const filePath = join(dir, name)
        writeFileSync(filePath, content)
        const scan = scanProjectFiles(filePath)
        const project = buildProjectSnapshot(scan, detectProjectFeatures(scan.rootDir, scan.files))
        return runAnalyses(renderCost.rules, { project, enabledRuleIds: enabled, skipSmt: true })
      }

      const bad = await checkFile("bad-ctx.tsx", badCtx)
      const ctxFinding = bad.findings.find((f) => f.meta?.kind === "context-provider-inline-value")
      const memoFinding = bad.findings.find((f) => f.meta?.kind === "broken-memo-inline-prop")
      expect(ctxFinding?.code).toBe("performance/render-identity")
      expect(ctxFinding?.remediation).toContain("useMemo")
      expect(ctxFinding?.remediation).not.toContain("Virtualize long lists")
      expect(memoFinding?.code).toBe("performance/render-identity")
      expect(memoFinding?.remediation).toContain("useMemo")
      expect(bad.findings.some((f) => f.code === "performance/dom-cardinality")).toBe(false)

      const safe = await checkFile("safe-ctx.tsx", safeCtx)
      expect(safe.findings).toEqual([])
      expect(safe.proved.some((p) => p.ruleId === "performance/render-identity")).toBe(true)

      const list = await checkFile("nested.tsx", nestedList)
      const listFinding = list.findings.find((f) => f.meta?.kind === "nested-unvirtualized-map")
      expect(listFinding?.code).toBe("performance/dom-cardinality")
      expect(listFinding?.remediation).toContain("Virtualize long lists")

      const entry = findRuleById("performance/render-identity")
      expect(entry).toBeDefined()
      expect(entry?.preset).toBe("performance")
      expect(entry?.remediation).toContain("useMemo")
      expect(runCli(["explain", "performance/render-identity"]).status).toBe(0)
    })
  }, 30_000)
})

describe("core/i18n-cldr single-file behavior and --profile fast bound", () => {
  test("single-file react-intl scan records trust boundary instead of spurious missing-catalog finding; multi-file keeps inconclusive", async () => {
    await withTempDir(async (dir) => {
      const code = `import { useIntl } from "react-intl";
        export function Tos() { const intl = useIntl(); return <p>{intl.formatMessage({ id: "tos" })}</p>; }`
      const fileA = join(dir, "tos.tsx")
      const fileB = join(dir, "other.tsx")
      writeFileSync(fileA, code)
      const singleScan = scanProjectFiles(fileA)
      const singleProj = buildProjectSnapshot(singleScan, detectProjectFeatures(singleScan.rootDir, singleScan.files))
      const single = await runAnalyses(locales.rules, { project: singleProj, enabledRuleIds: new Set(["core/i18n-cldr"]) })
      expect(single.findings).toEqual([])
      expect(single.proved).toEqual([])
      expect(single.trustBoundary.some((t) => t.surface === "i18n:single-file")).toBe(true)

      writeFileSync(fileB, `export const ok = true;\n`)
      const multiScan = scanProjectFiles(dir)
      const multiProj = buildProjectSnapshot(multiScan, detectProjectFeatures(multiScan.rootDir, multiScan.files))
      const multi = await runAnalyses(locales.rules, { project: multiProj, enabledRuleIds: new Set(["core/i18n-cldr"]) })
      expect(multi.findings.some((f) => f.severity === "inconclusive" && f.message.includes("has no catalog"))).toBe(true)
      expect(multi.proved).toEqual([])
    })
  })

  test("--profile fast bounds combinatorial React exploration without producing false proved claims", async () => {
    await withTempDir((dir) => {
      const tos = join(dir, "tos.tsx")
      writeFileSync(
        tos,
        `import React, { useState, useEffect, useCallback, useMemo } from "react";
         import { FormattedMessage, useIntl } from "react-intl";
         export function TosPage({ sections, accepted, onAccept, loading, error, step }: any) {
           const intl = useIntl();
           const [checked, setChecked] = useState(false);
           const [expanded, setExpanded] = useState<string | null>(null);
           const [filter, setFilter] = useState("");
           const [scrollOk, setScrollOk] = useState(false);
           const [tab, setTab] = useState("terms");
           useEffect(() => { if (accepted) onAccept(); }, [accepted, onAccept]);
           const toggle = useCallback((id: string) => setExpanded((p) => (p === id ? null : id)), []);
           const visible = useMemo(() => (sections || []).filter((s: any) => !filter || s.title.includes(filter)), [sections, filter]);
           if (loading) return <div><FormattedMessage id="loading" defaultMessage="Loading" /></div>;
           if (error) return <div>{error.message}</div>;
           return (
             <main>
               <h1>{intl.formatMessage({ id: "tos.title" })}</h1>
               {step === 1 && <p>{intl.formatMessage({ id: "tos.step1" })}</p>}
               {step === 2 && <p>{intl.formatMessage({ id: "tos.step2" })}</p>}
               {step === 3 && <p>{intl.formatMessage({ id: "tos.step3" })}</p>}
               <nav>
                 <button type="button" onClick={() => setTab("terms")}>{tab === "terms" ? "Terms*" : "Terms"}</button>
                 <button type="button" onClick={() => setTab("privacy")}>{tab === "privacy" ? "Privacy*" : "Privacy"}</button>
                 <button type="button" onClick={() => setTab("rules")}>{tab === "rules" ? "Rules*" : "Rules"}</button>
               </nav>
               <input value={filter} onChange={(e) => setFilter(e.target.value)} />
               {tab === "terms" && visible.map((s: any) => (
                 <section key={s.id}>
                   <button type="button" onClick={() => toggle(s.id)}>{s.title}</button>
                   {expanded === s.id && <div>{s.body}</div>}
                 </section>
               ))}
               <label><input type="checkbox" checked={checked} onChange={(e) => setChecked(e.target.checked)} /> Accept</label>
               <button type="button" disabled={!checked && !scrollOk} onClick={() => setScrollOk(true)}>Continue</button>
             </main>
           );
         }`
      )
      const start = performance.now()
      const res = runCli(["check", tos, "--no-config", "--profile", "fast", "--no-cache", "--json"], dir, 30_000)
      const elapsedMs = performance.now() - start
      expect(res.status).toBe(0)
      const json = JSON.parse(res.stdout) as VerificationReceipt
      expect(json.findings.some((f) => f.code === "core/i18n-cldr")).toBe(false)
      expect(json.proved.some((p) => p.ruleId === "core/i18n-cldr")).toBe(false)
      expect(json.trustBoundary.some((t) => t.surface === "i18n:single-file")).toBe(true)
      expect(elapsedMs).toBeLessThan(20_000)
    })
  }, 40_000)
})

describe("live browser oracle contrast and CLS", () => {
  test("transparent editor overlay passes when backing text has WCAG AA contrast and fails otherwise; CLS never prints cls=0.000", async () => {
    const html = `<!doctype html>
      <html>
      <head>
        <meta charset="utf-8">
        <meta name="viewport" content="width=device-width, initial-scale=1">
        <style>
          html { scroll-behavior: smooth; }
          body { margin: 0; font: 14px/1.4 sans-serif; background: #fff; color: #111; }
          header { position: sticky; top: 0; height: 64px; background: #111; color: #fff; z-index: 10; }
          main { padding: 16px; min-height: 2000px; }
          .editor-wrap { position: relative; width: 320px; height: 80px; background: #0f172a; margin-bottom: 16px; }
          .editor-pre { position: absolute; inset: 0; margin: 0; padding: 8px; color: #e2e8f0; background: #0f172a; pointer-events: none; font: 14px/1.4 monospace; }
          #sp-edit-area { position: absolute; inset: 0; margin: 0; padding: 8px; width: 100%; height: 100%; box-sizing: border-box; background: transparent; color: transparent; border: 0; font: 14px/1.4 monospace; }
          #sp-edit-webkit { position: absolute; inset: 0; margin: 0; padding: 8px; width: 100%; height: 100%; box-sizing: border-box; background: transparent; color: #e2e8f0; -webkit-text-fill-color: transparent; border: 0; font: 14px/1.4 monospace; }
          .bad-wrap { position: relative; width: 320px; height: 80px; background: #fff; margin-bottom: 16px; }
          .bad-pre { position: absolute; inset: 0; margin: 0; padding: 8px; color: #e5e7eb; background: #fff; pointer-events: none; font: 14px/1.4 monospace; }
          #bad-edit-area { position: absolute; inset: 0; margin: 0; padding: 8px; width: 100%; height: 100%; box-sizing: border-box; background: transparent; color: transparent; border: 0; font: 14px/1.4 monospace; }
          #ghost-btn { display: block; width: 120px; height: 44px; color: transparent; background: #fff; border: 1px solid #000; margin-bottom: 16px; }
          #lone-textarea { display: block; width: 200px; height: 60px; color: transparent; background: #fff; border: 1px solid #000; }
        </style>
      </head>
      <body>
        <header><nav><a id="nav-home" href="#top" style="color:#fff;display:inline-block;padding:12px;">Home</a></nav></header>
        <main id="top">
          <div class="editor-wrap"><pre class="editor-pre">const a = 1;</pre><textarea id="sp-edit-area" aria-label="Editor">const a = 1;</textarea></div>
          <div class="editor-wrap"><pre class="editor-pre">const b = 2;</pre><textarea id="sp-edit-webkit" aria-label="Webkit Editor">const b = 2;</textarea></div>
          <div class="bad-wrap"><pre class="bad-pre">const c = 3;</pre><textarea id="bad-edit-area" aria-label="Low contrast editor">const c = 3;</textarea></div>
          <button id="ghost-btn" type="button">Ghost</button>
          <textarea id="lone-textarea" aria-label="Lone textarea">hello</textarea>
        </main>
      </body>
      </html>`
    const server = createServer((_, res) => {
      res.writeHead(200, { "content-type": "text/html" })
      res.end(html)
    })
    await new Promise<void>((r) => server.listen(0, "127.0.0.1", r))
    const port = (server.address() as { port: number }).port
    const url = `http://127.0.0.1:${port}/`
    try {
      for (const engine of ["blood", "chromium"] as const) {
        const res = await runCrawlProbe({ url, engine, strictLayout: false, allowRemoteBlood: false, signal: new AbortController().signal })
        if (res.status === "skipped-needs-chromium") continue
        expect(res.status).toBe("completed")
        if (res.status !== "completed") continue
        const low = res.findings.filter((f) => f.code === "browser/low-contrast").map((f) => f.location)
        expect(low).not.toContain("sp-edit-area")
        expect(low).not.toContain("sp-edit-webkit")
        expect(low).toContain("bad-edit-area")
        expect(low).toContain("ghost-btn")
        expect(low).toContain("lone-textarea")
        expect(res.findings.some((f) => f.code === "browser/cls-shift" && f.message.includes("cls=0.000"))).toBe(false)
        if (res.engine === "blood-browser") {
          expect(res.trustBoundary.some((t) => t.surface === "browser/layout-shift")).toBe(true)
        }
      }
    } finally {
      server.close()
    }
  }, 60_000)
})

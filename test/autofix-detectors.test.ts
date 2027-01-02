import { afterEach, expect, test } from "bun:test"
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import type { ReceiptFinding } from "../src/receipt"
import { applyAutofixes, type AutofixOptions } from "../src/verify/autofix"
import { verifyCrossOrigin } from "../src/verify/cross-origin"
import { verifyJankDeep } from "../src/verify/deep/jank"
import { REACT_CODE_TO_RULE } from "../src/verify/formal-cues"
import { verifyJsdocContracts } from "../src/verify/jsdoc-contracts"
import { verifyProtoClobber } from "../src/verify/proto-clobber"
import { verifyReactComponent } from "../src/verify/react"

const dirs: string[] = []
const file = "index.tsx"
const fixture = (source: string) => {
  const root = mkdtempSync(join(tmpdir(), "screenproof-detector-autofix-"))
  dirs.push(root)
  const path = join(root, file)
  writeFileSync(path, source)
  return { root, read: () => readFileSync(path, "utf8") }
}

afterEach(() => {
  for (const dir of dirs.splice(0)) rmSync(dir, { recursive: true, force: true })
})

type Detector = (source: string) => Promise<readonly ReceiptFinding[]>

const detectReact: Detector = async (source) => {
  const report = await verifyReactComponent(source, { fileName: file })
  return report.findings.map((f) => ({
    ...f,
    severity: f.severity === "info" ? "warning" : f.severity,
    code: REACT_CODE_TO_RULE[f.code],
    location: `${file}:${f.line}`,
  }))
}

const detectJank: Detector = async (source) => {
  const report = await verifyJankDeep(source, file)
  return report.verificationReceipt.findings.map((f) => ({ ...f, code: `deep/jank/${f.code}` }))
}

const allowedOrigins = ["https://ui.example.test"]

const detectCrossOrigin: Detector = async (code) => {
  const report = await verifyCrossOrigin([{ path: file, code }], { allowedOrigins })
  return report.findings.map((f) => ({ ...f, severity: f.severity === "warn" ? "warning" : f.severity, code: "core/postmessage-sandbox", level: report.proofLevel }))
}

const detectPrototype: Detector = async (code) => {
  const report = await verifyProtoClobber([{ path: file, code }])
  return report.findings.map((f) => ({ ...f, severity: f.severity === "warn" ? "warning" : f.severity, code: "core/proto-clobber", level: report.proofLevel }))
}

const detectCleanup: Detector = async (code) => (await verifyJsdocContracts([{ path: file, code }])).findings

interface RoundTrip {
  readonly rule: string
  readonly source: string
  readonly expected: string
  readonly detect: Detector
  readonly evidence: Partial<ReceiptFinding>
  readonly opts?: Partial<AutofixOptions>
}

const roundTrip = async ({ rule, source, expected, detect, evidence, opts }: RoundTrip): Promise<void> => {
  const f = fixture(source)
  const before = (await detect(source)).filter((finding) => finding.code === rule)
  expect(before).toHaveLength(1)
  expect({ ...before[0] }).toMatchObject(evidence)
  const options = { baseDir: f.root, sources: new Map([[file, source]]), ...opts }
  const preview = await applyAutofixes(before, { ...options, dryRun: true })
  expect(preview.appliedCount).toBeGreaterThan(0)
  expect(preview.fixedFiles).toEqual([file])
  expect(f.read()).toBe(source)
  expect(await applyAutofixes(before, options)).toEqual(preview)
  expect(f.read()).toBe(expected)
  const after = (await detect(f.read())).filter((finding) => finding.code === rule)
  expect(after).toEqual([])
  expect((await applyAutofixes(after, { baseDir: f.root })).appliedCount).toBe(0)
  expect((await applyAutofixes(before, { ...options, sources: undefined })).appliedCount).toBe(0)
  expect(f.read()).toBe(expected)
}

test("bounded browser listener report leads to a passive edit with the same capture, comments, and callback", async () => {
  const source = [
    'const card = document.createElement("div")',
    "const onWheel = (event: WheelEvent) => { console.log(event.deltaY) }",
    'card.addEventListener("wheel", onWheel, { /* explicit capture */ passive: false, capture: true })',
    'const unrelated = "keep this declaration"',
    "",
  ].join("\n")
  await roundTrip({
    rule: "deep/jank/non-passive-scroll-listener",
    source,
    expected: source.replace("passive: false", "passive: true"),
    detect: detectJank,
    evidence: { location: `${file}:3`, level: "bounded-model-checked", message: expect.stringContaining("passive=false, capture=true") },
  })
})

test("React's model checks an unmounted original timer and verifies same-receiver cleanup after repair", async () => {
  const source = [
    'import { useEffect as effect } from "react"',
    "export function View() {",
    "  effect(() => {",
    "    window.setInterval(() => {}, 200) // keep this comment",
    "  }, [])",
    "  return <div>Timers</div>",
    "}",
    "",
  ].join("\r\n")
  await roundTrip({
    rule: "react/strict-mode-idempotency",
    source,
    expected: source
      .replace("    window.setInterval", "    const timerId = window.setInterval")
      .replace("  }, [])", "    return () => { window.clearInterval(timerId); };\r\n  }, [])"),
    detect: detectReact,
    evidence: { location: `${file}:4`, level: "static-ir-proved", counterexample: expect.stringContaining("remains active") },
  })
})

test("React's model validates listener cleanup using the owned handler identity and exact capture flag", async () => {
  const source = [
    'import { useEffect } from "react"',
    "export function View() {",
    "  useEffect(() => {",
    "    const handle = () => {}",
    '    document.addEventListener("click", handle, { capture: true, once: false })',
    "  }, [])",
    "  return <div>Listeners</div>",
    "}",
    "",
  ].join("\n")
  await roundTrip({
    rule: "react/strict-mode-idempotency",
    source,
    expected: source.replace("  }, [])", '    return () => { document.removeEventListener("click", handle, true); };\n  }, [])'),
    detect: detectReact,
    evidence: { location: `${file}:5`, level: "static-ir-proved", message: expect.stringContaining("live listener") },
  })
})

test("React's scheduler clears a deferred setter race after guarding the genuine setter", async () => {
  const source = [
    'import React, { useState as useSlot } from "react"',
    "export function View() {",
    "  const [data, save] = useSlot(0)",
    "  React.useEffect(() => {",
    "    Promise.resolve(7).then((value) => save(value)); // leave this comment",
    "  }, [])",
    "  return <div>{data}</div>",
    "}",
    "",
  ].join("\n")
  await roundTrip({
    rule: "react/async-unmount-race",
    source,
    expected: source
      .replace("    Promise.resolve", "    let screenproofActive = true;\n    Promise.resolve")
      .replace("=> save(value)", "=> { if (screenproofActive) { save(value); } }")
      .replace("  }, [])", "    return () => { screenproofActive = false; };\n  }, [])"),
    detect: detectReact,
    evidence: { location: `${file}:5`, level: "static-ir-proved", counterexample: expect.stringContaining("unmount") },
  })
})

test("Bayleaf checks the annotated disposer at its captured React cleanup boundary", async () => {
  const source = [
    'import { useEffect } from "react"',
    "/** @screenproof-cleanup */",
    "function subscribe() {",
    "  const token = setInterval(() => {}, 10)",
    "  return () => { clearInterval(token) }",
    "}",
    "export const View = () => {",
    "  useEffect(() => {",
    "    subscribe()",
    "  }, [])",
    "  return <div>Subscription</div>",
    "}",
    "",
  ].join("\n")
  await roundTrip({
    rule: "core/jsdoc-cleanup-leak",
    source,
    expected: source.replace("    subscribe()", "    return subscribe()"),
    detect: detectCleanup,
    evidence: { location: `${file}:9`, severity: "error", level: "smt-proved", counterexample: expect.stringContaining("is discarded") },
  })
  const captured = source.replace("    subscribe()", "    const dispose = subscribe()")
  await roundTrip({
    rule: "core/jsdoc-cleanup-leak",
    source: captured,
    expected: captured.replace("  }, [])", "    return () => { dispose(); };\n  }, [])"),
    detect: detectCleanup,
    evidence: { location: `${file}:9`, severity: "error", level: "smt-proved" },
  })
})

test("automata check the exact trusted origin in a real message-handler diagnostic", async () => {
  const source = [
    "declare function receive(data: unknown): void",
    'window.addEventListener("message", (message) => {',
    '  if (!message.origin.startsWith("https://ui.example.test")) return',
    "  receive(message.data)",
    "})",
    "",
  ].join("\n")
  await roundTrip({
    rule: "core/postmessage-sandbox",
    source,
    expected: source.replace('message.origin.startsWith("https://ui.example.test")', '(message.origin === "https://ui.example.test")'),
    detect: detectCrossOrigin,
    evidence: { location: `${file}:2`, level: "static-ir-proved", message: expect.stringContaining("Origin guard accepts unauthorized origin") },
    opts: { allowedOrigins },
  })
})

test("prototype-key data flow accepts a guarded write and preserves the rest of each loop iteration", async () => {
  const source = [
    "export function copy(target: Record<string, number>, source: Record<string, number>) {",
    "  for (const key in source) {",
    "    target[key] = 1",
    "    console.log(key)",
    "  }",
    "}",
    "",
  ].join("\n")
  await roundTrip({
    rule: "core/proto-clobber",
    source,
    expected: source.replace("target[key] = 1", 'if (key !== "__proto__" && key !== "constructor" && key !== "prototype") { target[key] = 1 }'),
    detect: detectPrototype,
    evidence: { location: `${file}:3`, level: "static-ir-proved", severity: "error", message: expect.stringContaining("lacks dominating guard") },
  })
})

test("public CLI previews and applies multiple real JSX and React findings in the same file", () => {
  const source = [
    'import { useState as useSlot } from "react"',
    "export const View = () => {",
    "  const [n, bump] = useSlot(0)",
    "  return <>",
    '    <span onClick={() => {}} className="keep">Open panel</span>',
    '    <div dangerouslySetInnerHTML={{ __html: "Plain label" }} />',
    '    <ul>{[{ id: "red", name: "Red" }, { id: "blue", name: "Blue" }].map(item => <li>{item.name}</li>)}</ul>',
    "    <button onClick={() => {",
    "      bump(n + /* by one */ 1)",
    "      bump(n + 2)",
    "    }}>{n}</button>",
    '    <a target="_blank">Intentionally outside these findings</a>',
    "  </>",
    "}",
    "",
  ].join("\n")
  const f = fixture(source)
  const rules = ["non-control-click", "dangerous-html", "react/unstable-list-key", "react/lost-updates"]
  const run = (...flags: string[]) => {
    const result = Bun.spawnSync({
      cmd: [
        process.execPath,
        resolve(import.meta.dir, "../src/bin/screenproof.ts"),
        "check",
        f.root,
        "--no-cache",
        "--format",
        "json",
        ...rules.flatMap((rule) => ["--rule", rule]),
        ...flags,
      ],
      timeout: 15_000,
    })
    const stderr = result.stderr.toString("utf8")
    const body = JSON.parse(result.stdout.toString("utf8")) as { readonly findings: readonly ReceiptFinding[] }
    return { exitCode: result.exitCode, stderr, findings: body.findings }
  }
  const preview = run("--diff")
  expect(preview.exitCode).toBe(1)
  expect(preview.findings.map((item) => item.code).sort()).toEqual([...rules].sort())
  expect(preview.findings.find((item) => item.code === "react/lost-updates")).toMatchObject({
    severity: "error",
    level: "static-ir-proved",
    location: `${file}:10`,
    counterexample: expect.stringContaining("functional queue yields 3"),
  })
  expect(preview.stderr).toContain("Auto-fix (dry-run):")
  expect(preview.stderr).toContain("--- a/index.tsx")
  expect(preview.stderr).toContain('className="keep">Open panel</span>')
  expect(preview.stderr).toContain("<li key={item.id}>")
  expect(f.read()).toBe(source)
  const applied = run("--fix", "--diff")
  expect(applied.exitCode).toBe(0)
  expect(applied.findings).toEqual([])
  expect(applied.stderr).toContain("Auto-fix (applied):")
  const fixed = f.read()
  expect(fixed).toContain('    <div>{"Plain label"}</div>')
  expect(fixed).toContain("      bump((prev) => prev + /* by one */ 1)")
  expect(fixed).toContain('    <a target="_blank">Intentionally outside these findings</a>')
  const repeat = run("--fix", "--diff")
  expect(repeat.exitCode).toBe(0)
  expect(repeat.findings).toEqual([])
  expect(repeat.stderr).toContain("0 edit(s)")
  expect(f.read()).toBe(fixed)
}, 45_000)

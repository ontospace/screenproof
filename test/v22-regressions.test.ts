import { parseSource } from "../src/lang/ts/client"
import { describe, expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join, resolve } from "node:path"
import * as ts from "../src/lang/ts"
import { scanProjectFiles } from "../src/bin/fs-scan"
import { runAutoProofs } from "../src/verify/auto-proof/index"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { verifyBailoutContracts } from "../src/verify/deep/react-tree/bailout-contracts"
import { verifyReconcileHydration } from "../src/verify/deep/react-tree/reconcile-hydration"
import { verifyFinancialBmc } from "../src/verify/deep/systems/financial-bmc"
import { verifyResourceTypestate } from "../src/verify/deep/systems/resource-typestate"
import { verifyProtoClobber } from "../src/verify/proto-clobber/index"
import { verifyReactComponent } from "../src/verify/react/index"
import { parseContracts } from "../src/verify/ts-dafny/contracts"
import { emitTsModuleDafny } from "../src/verify/ts-dafny/emit"
import { lowerTsModule } from "../src/verify/ts-dafny/lower-stmt"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const ROOT = resolve(import.meta.dir, "..")
const SRC_CLI = join(ROOT, "src/bin/screenproof.ts")
const hasBayleaf = findBayleafBinary() !== undefined

describe("v2.2.0 regressions", () => {
  test("ts-dafny scans //@ directives past template literals and supports //@ verify, sp_ temps, reserved fields, forall types, Math.floor, continue step, push, Date, undefined, and destructured params", async () => {
    const code = [
      "const fmt = (a: number, b: number) => `${a}-${b}`",
      "type Ev = { type: string; match: number; at: Date }",
      "export const STATES = ['a', 'b'] as const",
      "export type State = (typeof STATES)[number]",
      "//@ verify",
      "export const check = ({ type, match }: Ev): boolean => {",
      "  //@ ensures \\result ==> match >= 0",
      "  if (type === undefined) return false",
      "  return match >= 0",
      "}",
      "export const build = (flag: boolean): string[] => {",
      "  //@ ensures \\result.length == 1 + (flag ? 1 : 0)",
      "  const out: string[] = ['base']",
      "  if (flag) out.push('extra')",
      "  return out",
      "}",
      "export const sumNonEmpty = (items: readonly string[]): string => {",
      "  //@ ensures items.length == 0 ==> \\result == ''",
      "  if (items.length === 0) return ''",
      "  let acc = ''",
      "  for (let i = 0; i < items.length; i++) {",
      "    //@ invariant 0 <= i && i <= items.length",
      "    if (items[i]!.length === 0) continue",
      "    acc = items[i]!",
      "  }",
      "  return acc",
      "}",
      "export const floored = (cents: number): number => {",
      "  //@ requires cents >= 0",
      "  //@ ensures \\result >= 0",
      "  return Math.floor(cents / 10)",
      "}",
      "export const quant = (count: number): boolean => {",
      "  //@ ensures \\result ==> forall(c: number, c >= count ==> c >= 0)",
      "  return count >= 0",
      "}",
    ].join("\n")

    const sf = await parseSource("sample.ts", code)
    const parsed = parseContracts(ts, sf)
    expect(parsed.directives.length).toBeGreaterThanOrEqual(7)
    expect(parsed.findings.filter((f) => f.message.includes('Unknown //@ directive "verify"'))).toEqual([])

    const mod = await lowerTsModule(ts, sf)
    const emitted = await emitTsModuleDafny(mod)
    expect(emitted.dfySource).not.toContain("__sp_")
    expect(emitted.dfySource).toContain("type_: string")
    expect(emitted.dfySource).toContain("match_: int")
    expect(emitted.dfySource).toContain("at: Date")
    expect(emitted.dfySource).toContain("as real")
    expect(emitted.dfySource).toContain("i := (i + 1);\n        continue;")
    expect(emitted.dfySource).toContain("forall c: int ::")
    expect(emitted.dfySource).not.toContain("(forall c :: :)")
  })

  test("ts-dafny verifies loop with continue and array push with Bayleaf", async () => {
    if (!hasBayleaf) return
    const pushCode = [
      "export const literalModes = (nullable: boolean, list: boolean): string[] => {",
      "  //@ ensures \\result.length == 3 + (nullable ? 1 : 0) + (list ? 1 : 0)",
      "  const modes: string[] = ['text', 'number', 'boolean']",
      "  if (nullable) modes.push('null')",
      "  if (list) modes.push('list')",
      "  return modes",
      "}",
    ].join("\n")
    const r = await verifyTsModuleWithBayleaf(pushCode, { filePath: "literal-modes.ts", resolveImports: false })
    expect(r.status).toBe("verified")
  }, 20_000)

  test("resource-typestate ignores Object.prototype.toString and handles property/object ownership transfer", async () => {
    const code = [
      "export const buildUrl = (p: URLSearchParams) => {",
      "  const qs = p.toString()",
      "  return qs ? `/x?${qs}` : '/x'",
      "}",
      "class Client {",
      "  socket: WebSocket | null = null",
      "  connect(url: string) {",
      "    const sock = new WebSocket(url)",
      "    this.socket = sock",
      "  }",
      "}",
      "export const makeAudio = () => {",
      "  const ctx = new AudioContext()",
      "  return { ctx }",
      "}",
    ].join("\n")
    const rep = await verifyResourceTypestate({ source: code, fileName: "res.ts" })
    expect(rep.findings).toEqual([])
  })

  test("financial-crdt formats nested rational SMT models cleanly and financial-bmc skips 3D scene floats", async () => {
    const crdt = await verifyFinancialBmc({
      fileName: "crdt.ts",
      source: "export function merge(a: { ts: number; val: number }, b: { ts: number; val: number }) { return a.ts >= b.ts ? a : b }",
    })
    const hit = crdt.findings.find((f) => f.code === "crdt-merge-non-commutative")
    expect(hit).toBeDefined()
    expect(hit?.counterexample ?? "").not.toContain("(- (/")

    const scene = await verifyFinancialBmc({
      fileName: "mobile/src/sanctuary/scene/wisp-herd-scene.ts",
      source: "export const f = (x: number) => { const jarGlowAmount = x * 0.18; const total = 0.18 + x * 0.34; return jarGlowAmount + total }",
    })
    expect(scene.findings.filter((f) => f.code === "financial-float-arithmetic")).toEqual([])
  })

  test("react/hook-order allows hooks on LHS of &&/||/?? and condition of ?:, flags RHS", async () => {
    const good = await verifyReactComponent(
      "export const Good = ({ flag }: { flag: boolean }) => { const ok = useMyHook() && !flag; return ok ? useOther() ? <div /> : null : null }",
      {
        fileName: "Good.tsx",
      }
    )
    expect(good.findings.filter((f) => f.code === "hook-slot-conditional").length).toBe(1) // only useOther on RHS of &&
    const lhsOnly = await verifyReactComponent("export const Lhs = ({ flag }: { flag: boolean }) => { const ok = useMyHook() && !flag; return ok ? <div /> : null }", {
      fileName: "Lhs.tsx",
    })
    expect(lhsOnly.findings.filter((f) => f.code === "hook-slot-conditional")).toEqual([])
  })

  test("bailout-contracts recognizes negated boolean state guard", async () => {
    const rep = await verifyBailoutContracts(
      [
        {
          path: "Modal.tsx",
          code: "import { useState } from 'react'; export const Modal = ({ visible }: { visible: boolean }) => { const [held, setHeld] = useState(visible); if (visible && !held) setHeld(true); return <div /> }",
        },
      ],
      {}
    )
    expect(rep.findings.filter((f) => f.code === "react-render-phase-state-adjustment")).toEqual([])
  })

  test("reconcile-hydration skips React Native / Expo projects without SSR cues", async () => {
    const rep = await verifyReconcileHydration(
      [
        { path: "App.tsx", code: "import { View } from 'react-native'; export const App = () => <View />" },
        { path: "Spinner.tsx", code: "export const Spinner = () => <div>{Date.now()}</div>" },
      ],
      {}
    )
    expect(rep.findings.filter((f) => f.code === "react-hydration-nondeterministic-render")).toEqual([])
  })

  test("auto-proof does not mis-size spread arrays and recognizes non-empty const arrays", async () => {
    const code = ["const BASE = [10, 20, 30]", "export const hues = () => { const h = [...BASE]; h[1] = 99; return h }", "export const first = () => BASE[0]!"].join("\n")
    const res = await runAutoProofs([{ path: "colors.ts", code }], { skipSmt: true })
    expect(res.findings.filter((f) => f.code === "ts/bounds-out-of-range")).toEqual([])
    expect(res.findings.filter((f) => f.code === "ts/unsafe-non-null-assertion")).toEqual([])
  })

  test("proto-clobber allows class array/numeric field indexing", async () => {
    const code = "class Board { grid: number[] = [0, 1]; swapA = 0; set(v: number) { this.grid[this.swapA] = v } }"
    const rep = await verifyProtoClobber([{ path: "Board.ts", code }], { skipSmt: true })
    expect(rep.findings).toEqual([])
  })

  test("fs-scan scans explicit roots inside gitignored .claude/worktrees and check honors config.ignore", () => {
    const tmp = mkdtempSync(join(tmpdir(), "sp-wt-"))
    try {
      writeFileSync(join(tmp, ".gitignore"), ".claude/worktrees/\n")
      mkdirSync(join(tmp, ".git"), { recursive: true })
      const wt = join(tmp, ".claude/worktrees/feature")
      mkdirSync(join(wt, "src"), { recursive: true })
      mkdirSync(join(wt, "test"), { recursive: true })
      writeFileSync(join(wt, "src/index.ts"), "export const x = 1\n")
      writeFileSync(join(wt, "test/bad.ts"), "export const leak = () => { const r = new WebSocket('wss://x'); return r ? 1 : 0 }\n")
      writeFileSync(join(wt, "screenproof.config.json"), JSON.stringify({ schemaVersion: 1, extends: ["recommended"], ignore: ["**/test/**", "test/**"] }))

      const scan = scanProjectFiles(wt)
      expect(scan.files).toContain("src/index.ts")

      const cli = spawnSync(process.execPath, [SRC_CLI, "check", wt, "--json", "--no-cache"], { encoding: "utf8", timeout: 20_000 })
      expect(cli.stdout).not.toContain("test/bad.ts")
    } finally {
      rmSync(tmp, { recursive: true, force: true })
    }
  })

  test("screenproof prove CLI runs on //@ contract modules", () => {
    if (!hasBayleaf) return
    const res = spawnSync(process.execPath, [SRC_CLI, "prove", join(ROOT, "examples/typescript/EscrowSplitContracts.ts"), "--json", "--no-cache"], {
      encoding: "utf8",
      timeout: 25_000,
    })
    expect(res.status).toBe(1)
    expect(res.stdout).toContain("ts/contract-violation")
  }, 30_000)
})

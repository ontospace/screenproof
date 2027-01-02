import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import { execFileSync } from "node:child_process"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import * as ts from "../src/lang/ts"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { emitTsModuleDafny, lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const BAYLEAF = findBayleafBinary()
const verify = async (code: string, name: string) => verifyTsModuleWithBayleaf(code, { filePath: `${name}.ts`, resolveImports: false, timeoutMs: 20_000 })
const emitCode = async (code: string, name: string): Promise<{ readonly dfy: string; readonly hasContracts: boolean }> => {
  const sf = await parseSource(`${name}.ts`, code)
  const mod = await lowerTsModule(ts, sf)
  return { dfy: (await emitTsModuleDafny(mod)).dfySource, hasContracts: mod.functions.some((f) => f.hasContracts) }
}
const runBayleafRaw = (dfy: string): string => {
  const dir = mkdtempSync(join(tmpdir(), "sp-r4-"))
  try {
    const file = join(dir, "check.dfy")
    writeFileSync(file, dfy, "utf8")
    return execFileSync(BAYLEAF!, [file], { encoding: "utf8", timeout: 20_000 })
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

describe("ts-dafny R4 regression — destructured parameter defaults", () => {
  const QUIET_WINDOW_SRC = `
export const DEFAULT_QUIET_WINDOW_MS = 200
export interface QuietWindowInput {
  lastHapticAt: number | null
  now: number
  windowMs?: number
}
//@ verify
export const quietWindowAllows = ({ lastHapticAt, now, windowMs = DEFAULT_QUIET_WINDOW_MS }: QuietWindowInput): boolean => {
  //@ ensures lastHapticAt === null ==> \\result
  //@ ensures windowMs <= 0 ==> \\result
  //@ ensures lastHapticAt !== null && windowMs > 0 ==> (\\result <==> now - lastHapticAt >= windowMs)
  if (lastHapticAt === null) return true
  if (windowMs <= 0) return true
  return now - lastHapticAt >= windowMs
}
`

  it("guards optional destructured defaults with .Some? in both body and ensures", async () => {
    const { dfy } = await emitCode(QUIET_WINDOW_SRC, "quiet_window_guard")
    const constant = dfy.match(/const (spConst_\d+): int := 200/)?.[1]
    expect(constant).toBeDefined()
    expect(dfy.split("if sp_1.windowMs.Some? then sp_1.windowMs.value else " + constant).length).toBeGreaterThanOrEqual(4)
    expect(dfy).not.toContain("var windowMs := sp_1.windowMs;")
    expect(dfy).not.toContain("windowMs.value <=")
    if (BAYLEAF !== undefined) {
      expect(runBayleafRaw(dfy)).toContain("0 errors")
    }
  })

  it("does not report a false ts/contract-violation on quietWindowAllows and verifies defaulted params", async () => {
    if (BAYLEAF === undefined) return
    const res = await verify(QUIET_WINDOW_SRC, "quiet_window_real")
    expect(res.findings.some((f) => f.ruleId === "ts/contract-violation")).toBe(false)

    const ok = await verify(
      `
export const DEFAULT_QUIET_WINDOW_MS = 200
export interface QuietWindowInput {
  lastHapticAt: number | null
  windowMs?: number
}
//@ ensures lastHapticAt === null ==> \\result
//@ ensures windowMs <= 0 ==> \\result
export const quietWindowAllowsSimple = ({ lastHapticAt, windowMs = DEFAULT_QUIET_WINDOW_MS }: QuietWindowInput): boolean => {
  if (lastHapticAt === null) return true
  if (windowMs <= 0) return true
  return false
}
`,
      "quiet_window_ok"
    )
    expect(ok.status).toBe("verified")

    const bad = await verify(
      `
export const DEFAULT_QUIET_WINDOW_MS = 200
export interface QuietWindowInput {
  lastHapticAt: number | null
  windowMs?: number
}
//@ ensures \\result
export const quietWindowBad = ({ lastHapticAt, windowMs = DEFAULT_QUIET_WINDOW_MS }: QuietWindowInput): boolean => {
  if (lastHapticAt === null) return true
  if (windowMs <= 0) return true
  return false
}
`,
      "quiet_window_bad"
    )
    expect(bad.status).toBe("sat")
  })

  it("guards optional defaults in local const destructuring and earlier-field default references", async () => {
    const localSrc = `
export interface Cfg {
  base: number
  limit?: number
}
//@ ensures \\result >= cfg.base
export function effectiveLimit(cfg: Cfg): number {
  const { base, limit = base } = cfg
  return limit > base ? limit : base
}
`
    const { dfy } = await emitCode(localSrc, "local_destructure_default")
    expect(dfy).toContain(".limit.Some? then")
    if (BAYLEAF !== undefined) {
      expect(runBayleafRaw(dfy)).toContain("0 errors")
    }
  })
})

describe("ts-dafny R4 regression — finite literal union domains", () => {
  const FLUSH_SRC = `
export type FlushState = "idle" | "running" | "again";
export type FlushEvent = "request" | "end";

//@ verify
//@ ensures event === "request" ==> \\result !== null && \\result !== "idle"
//@ ensures event === "request" && state !== "idle" ==> \\result === "again"
//@ ensures \\result === "running" ==> state === "idle"
//@ ensures event === "end" ==> \\result === null || \\result === "idle"
//@ ensures event === "end" && state !== "idle" ==> \\result === "idle"
export function flushTransition(state: FlushState, event: FlushEvent): FlushState | null {
  switch (event) {
    case "request":
      return state === "idle" ? "running" : "again";
    case "end":
      return state === "idle" ? null : "idle";
  }
}
`

  it("emits requires domain preconditions for string literal union aliases and verifies flushTransition", async () => {
    const { dfy } = await emitCode(FLUSH_SRC, "flush_state_emit")
    expect(dfy).toContain('((state == "idle") || (state == "running")) || (state == "again")')
    expect(dfy).toContain('(event == "request") || (event == "end")')
    if (BAYLEAF === undefined) return
    const ok = await verify(FLUSH_SRC, "flush_state_ok")
    expect(ok.status).toBe("verified")
    expect(ok.verifiedCount).toBe(1)

    const bad = await verify(
      `
export type FlushEvent = "request" | "end";
//@ ensures \\result === "running"
export function flushBad(event: FlushEvent): string {
  switch (event) {
    case "request": return "running";
    case "end": return "idle";
  }
}
`,
      "flush_state_bad"
    )
    expect(bad.status).toBe("sat")
  })

  it("handles inline, nullable, and numeric literal unions without marking contract-free fns as hasContracts", async () => {
    const plain = await emitCode(`export function pick(mode: "a" | "b"): number { return mode === "a" ? 1 : 2 }`, "inline_plain")
    expect(plain.hasContracts).toBe(false)
    expect(plain.dfy).toContain('(mode == "a") || (mode == "b")')

    if (BAYLEAF === undefined) return
    const inlineOk = await verify(
      `//@ ensures \\result === 1 || \\result === 2\nexport function pick(mode: "a" | "b"): number { if (mode === "a") return 1; if (mode === "b") return 2; return 0 }`,
      "inline_lit_ok"
    )
    expect(inlineOk.status).toBe("verified")

    const nullableOk = await verify(
      `export type Ev = "go" | "stop";\n//@ ensures \\result >= 0\nexport function codeOf(ev: Ev | null): number { if (ev === null) return 0; if (ev === "go") return 1; if (ev === "stop") return 2; return -1 }`,
      "nullable_lit_ok"
    )
    expect(nullableOk.status).toBe("verified")

    const numOk = await verify(
      `//@ ensures \\result >= 1\nexport function stepOf(n: 1 | 2 | 3): number { if (n === 1) return 1; if (n === 2) return 2; if (n === 3) return 3; return -1 }`,
      "numeric_lit_ok"
    )
    expect(numOk.status).toBe("verified")
  })
})

describe("ts-dafny R4 regression — loop-variable renaming in invariants and decreases", () => {
  it("renames invariant and decreases in lockstep with the second loop variable", async () => {
    const src = `
export function humanizeMini(raw: string): string {
  //@ ensures raw == "" ==> \\result == ""
  if (raw === "") return raw;
  const words: string[] = [];
  let cur = "";
  for (let i = 0; i < raw.length; i++) {
    //@ invariant 0 <= i && i <= raw.length
    //@ decreases raw.length - i
    const ch = raw.slice(i, i + 1);
    if (ch === "_") {
      if (cur.length > 0) words.push(cur);
      cur = "";
    } else {
      cur = cur + ch;
    }
  }
  if (cur.length > 0) words.push(cur);
  let out = "";
  for (let i = 0; i < words.length; i++) {
    //@ invariant 0 <= i && i <= words.length
    //@ decreases words.length - i
    out = i === 0 ? words[i]! : out + " " + words[i]!;
  }
  return out;
}
`
    const { dfy } = await emitCode(src, "humanize_mini")
    expect(dfy).toContain("var i_2: int := 0;")
    expect(dfy).toContain("invariant ((0 <= i_2) && (i_2 <= |words|))")
    expect(dfy).toContain("decreases (|words| - i_2)")
    if (BAYLEAF === undefined) return
    const res = await verify(src, "humanize_mini_ok")
    expect(res.status).toBe("verified")
    expect(res.verifiedCount).toBe(1)
  })

  it("renames assert expressions referencing a shadowed local variable", async () => {
    const src = `
//@ ensures \\result >= 0
export function twoScopes(xs: number[]): number {
  let sum = 0;
  for (let i = 0; i < xs.length; i++) {
    //@ invariant 0 <= i && i <= xs.length
    //@ invariant sum >= 0
    sum += 1;
  }
  for (let i = 0; i < xs.length; i++) {
    //@ invariant 0 <= i && i <= xs.length
    //@ invariant sum >= 0
    //@ assert i < xs.length
    sum += 1;
  }
  return sum;
}
`
    const { dfy } = await emitCode(src, "loop_assert_rename")
    expect(dfy).toContain("assert (i_2 < |xs|);")
    if (BAYLEAF === undefined) return
    const res = await verify(src, "loop_assert_rename_ok")
    expect(res.status).toBe("verified")
  })
})

describe("ts-dafny R4 regression — constructive SeqToSet cardinality helper", () => {
  const DISTINCT_SRC = `
export interface ProposalRef { id: string }
export const distinctProposals = (decisions: readonly ProposalRef[]): boolean => {
  //@ ensures decisions.length <= 1 ==> \\result
  const ids = decisions.map((d) => d.id);
  return [...new Set(ids)].length === ids.length;
};
`

  it("emits constructive SeqToSet without assume or axiom and only when needed", async () => {
    const { dfy } = await emitCode(DISTINCT_SRC, "distinct_proposals_emit")
    expect(dfy).toContain("function SeqToSet<T(==)>")
    expect(dfy).not.toContain("assume")
    expect(dfy).not.toContain("{:axiom}")

    const unused = await emitCode(`//@ ensures \\result == 1\nexport function one(): number { return 1 }`, "no_seq_to_set")
    expect(unused.dfy).not.toContain("SeqToSet")

    const setCopy = await emitCode(`export function copySet(s: Set<number>): number { return new Set(s).size }`, "set_copy")
    expect(setCopy.dfy).not.toContain("SeqToSet")
  })

  it("verifies distinctProposals for length <= 1 and length == 2", async () => {
    if (BAYLEAF === undefined) return
    const ok = await verify(DISTINCT_SRC, "distinct_proposals_ok")
    expect(ok.status).toBe("verified")
    expect(ok.verifiedCount).toBe(1)

    const pairCode = `
export interface ProposalRef { id: string }
export const distinctProposals2 = (decisions: readonly ProposalRef[]): boolean => {
  //@ ensures decisions.length <= 1 ==> \\result
  //@ ensures decisions.length == 2 ==> (\\result <==> decisions[0].id != decisions[1].id)
  const ids = decisions.map((d) => d.id);
  return [...new Set(ids)].length === ids.length;
};
`
    // A sparse two-slot input can leave either projection undefined.
    const sparsePair = await verify(pairCode, "distinct_proposals_sparse")
    expect(sparsePair.status).toBe("sat")
    expect(sparsePair.findings[0]?.counterexample).toContain("new Array(2)")
    const pairOk = await verify(
      pairCode.replace("decisions.length == 2 ==>", "decisions.length == 2 && decisions[0] !== undefined && decisions[1] !== undefined ==>"),
      "distinct_proposals_pair"
    )
    expect(pairOk.status).toBe("verified")
  })

  it("refutes distinctProposals when claiming result is always true", async () => {
    if (BAYLEAF === undefined) return
    const bad = await verify(
      `
export interface ProposalRef { id: string }
export const distinctProposalsBad = (decisions: readonly ProposalRef[]): boolean => {
  //@ ensures \\result
  const ids = decisions.map((d) => d.id);
  return [...new Set(ids)].length === ids.length;
};
`,
      "distinct_proposals_bad"
    )
    expect(bad.status).toBe("sat")
  })
})

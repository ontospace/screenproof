import { describe, expect, it } from "bun:test"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny/verify"

const HAS_BAYLEAF = findBayleafBinary() !== undefined
const verify = async (code: string, name: string) => verifyTsModuleWithBayleaf(code, { filePath: `${name}.ts`, resolveImports: false, timeoutMs: 15_000 })

describe("L4 ts-dafny full lowering — Arrays", () => {
  it("verifies and refutes reduce (and excludes helper from verifiedCount)", async () => {
    if (!HAS_BAYLEAF) return
    const ok = await verify(
      `//@ ensures \\result == 6\nexport function sumLit(): number { const xs: number[] = [1, 2, 3]; return xs.reduce((acc, x) => acc + x, 0) }`,
      "arr_reduce_ok"
    )
    expect(ok.status).toBe("verified")
    expect(ok.verifiedCount).toBe(1)
    const bad = await verify(`//@ ensures \\result == 0\nexport function sumBad(xs: number[]): number { return xs.reduce((acc, x) => acc + x, 0) }`, "arr_reduce_bad")
    expect(bad.status).toBe("sat")
    expect(ok.verifiedFunctions).toEqual(["sumLit"])
    expect(ok.receipt?.engine).toBe("bayleaf")
    expect(ok.dfySource).toContain("SpFpAdd")
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "sumBad", replayed: true })
  }, 32_000)

  it("verifies and refutes find returning Option<T>", async () => {
    if (!HAS_BAYLEAF) return
    const ok = await verify(`//@ ensures \\result >= 0\nexport function firstPos(xs: number[]): number { return xs.find((x) => x > 0) ?? 0 }`, "arr_find_ok")
    expect(ok.status).toBe("verified")
    expect(ok.verifiedCount).toBe(1)
    const bad = await verify(`//@ ensures \\result > 100\nexport function firstPosBad(xs: number[]): number { return xs.find((x) => x > 0) ?? 0 }`, "arr_find_bad")
    expect(bad.status).toBe("sat")
  })

  it("verifies and refutes findIndex", async () => {
    if (!HAS_BAYLEAF) return
    const ok = await verify(
      `//@ ensures \\result == -1 || (0 <= \\result && \\result < xs.length && xs[\\result] > 0)\nexport function findPosIdx(xs: number[]): number { return xs.findIndex((x) => x > 0) }`,
      "arr_find_idx_ok"
    )
    expect(ok.status).toBe("verified")
    expect(ok.verifiedCount).toBe(1)
    const bad = await verify(`//@ ensures \\result >= 0\nexport function findPosIdxBad(xs: number[]): number { return xs.findIndex((x) => x > 0) }`, "arr_find_idx_bad")
    expect(bad.status).toBe("sat")
  })

  it("verifies and refutes includes and indexOf (including fromIndex)", async () => {
    if (!HAS_BAYLEAF) return
    const search = `//@ ensures \\result == (xs.indexOf(x) >= 0)\nexport function hasViaIdx(xs: number[], x: number): boolean { return xs.includes(x) }`
    const nan = await verify(search, "arr_inc_idx_nan")
    expect(nan.status).toBe("sat")
    expect(nan.counterexamples[0]).toMatchObject({ functionName: "hasViaIdx", replayed: true, bindings: expect.stringContaining("x = NaN, result = true") })
    expect([NaN].includes(NaN)).toBe(true)
    expect([NaN].indexOf(NaN)).toBe(-1)
    const ok = await verify("//@ requires !Number.isNaN(x)\n" + search, "arr_inc_idx_ok")
    expect(ok.status).toBe("verified")
    expect(ok.receipt?.engine).toBe("bayleaf")
    const okFrom = await verify(
      `//@ ensures \\result == -1 || (0 <= \\result && \\result < xs.length)\nexport function idxFrom(xs: number[], x: number, from: number): number { return xs.indexOf(x, from) }`,
      "arr_idx_from_ok"
    )
    expect(okFrom.status).toBe("verified")
    expect(okFrom.dfySource).toContain("SpUtf16OrderTrunc(from)")
    const bad = await verify(`//@ ensures \\result >= 0\nexport function idxBad(xs: number[], x: number): number { return xs.indexOf(x) }`, "arr_idx_bad")
    expect(bad.status).toBe("sat")
  })

  it("verifies and refutes slice with negative index, concat, and array spread", async () => {
    if (!HAS_BAYLEAF) return
    expect((await verify(`//@ ensures \\result.length <= xs.length\nexport function tail(xs: number[]): number[] { return xs.slice(-2) }`, "arr_slice_neg_ok")).status).toBe(
      "verified"
    )
    expect(
      (await verify(`//@ ensures \\result.length == a.length + b.length\nexport function merge(a: number[], b: number[]): number[] { return a.concat(b) }`, "arr_concat_ok")).status
    ).toBe("verified")
    expect(
      (
        await verify(
          `//@ ensures \\result.length == a.length + b.length + 1\nexport function spread(a: number[], x: number, b: number[]): number[] { return [...a, x, ...b] }`,
          "arr_spread_ok"
        )
      ).status
    ).toBe("verified")
    expect(
      (await verify(`//@ ensures \\result.length == a.length\nexport function spreadBad(a: number[], b: number[]): number[] { return [...a, ...b] }`, "arr_spread_bad")).status
    ).toBe("sat")
  })

  it("verifies pure toReversed, copy.reverse, unaliased reverse stmt, and rejects aliased reverse", async () => {
    if (!HAS_BAYLEAF) return
    const reverse = `//@ ensures \\result.length == xs.length\n//@ ensures forall(i: nat, i < xs.length ==> \\result[i] == xs[xs.length - 1 - i])\nexport function revPure(xs: number[]): number[] { return xs.toReversed() }`
    const nan = await verify(reverse, "arr_rev_pure_nan")
    expect(nan.status).toBe("sat")
    expect(nan.counterexamples[0]).toMatchObject({ functionName: "revPure", replayed: true, bindings: expect.stringContaining("NaN") })
    const pureOk = await verify(reverse.replace("\\result[i] == xs[xs.length - 1 - i]", "Object.is(\\result[i], xs[xs.length - 1 - i])"), "arr_rev_pure_ok")
    expect(pureOk.status).toBe("verified")
    expect(
      (await verify(`//@ ensures \\result.length == xs.length\nexport function revCopy(xs: number[]): number[] { return xs.slice().reverse() }`, "arr_rev_copy_ok")).status
    ).toBe("verified")
    const stmtOk = await verify(
      `//@ requires xs.length == 2 && xs[0] == 1 && xs[1] == 2\n//@ ensures \\result == 2\nexport function revStmt(xs: number[]): number { const ys = [...xs]; ys.reverse(); return ys[0]! }`,
      "arr_rev_stmt_ok"
    )
    expect(stmtOk.status).toBe("verified")
    const aliasBad = await verify(
      `//@ requires xs.length == 2 && xs[0] == 1\n//@ ensures \\result == 1\nexport function revAlias(xs: number[]): number { const ys = xs; ys.reverse(); return xs[0]! }`,
      "arr_rev_alias_bad"
    )
    expect(aliasBad.status).not.toBe("verified")
  })

  it("verifies and refutes flatMap and join", async () => {
    if (!HAS_BAYLEAF) return
    const flat = `//@ ensures \\result == [1, 2, 2, 4]\nexport function dup(): number[] { const xs: number[] = [1, 2]; return xs.flatMap((x) => [x, x * 2]) }`
    const identity = await verify(flat, "arr_flatmap_identity")
    expect(identity.status).toBe("sat")
    expect(identity.counterexamples[0]).toMatchObject({ functionName: "dup", replayed: true, bindings: "result = [1, 2, 2, 4]" })
    expect([1, 2].flatMap((x) => [x, x * 2])).not.toBe([1, 2, 2, 4])
    const fmOk = await verify(
      flat.replace("\\result == [1, 2, 2, 4]", "\\result.length == 4 && \\result[0] == 1 && \\result[1] == 2 && \\result[2] == 2 && \\result[3] == 4"),
      "arr_flatmap_ok"
    )
    expect(fmOk.status).toBe("verified")
    expect(fmOk.verifiedCount).toBe(1)
    expect(fmOk.verifiedFunctions).toEqual(["dup"])
    expect(fmOk.receipt?.engine).toBe("bayleaf")
    expect(
      (await verify(`//@ ensures \\result.length == 0\nexport function dupBad(): number[] { const xs: number[] = [1, 2]; return xs.flatMap((x) => [x, x]) }`, "arr_flatmap_bad"))
        .status
    ).toBe("sat")
    expect(
      (await verify(`//@ ensures \\result == "a-b-c"\nexport function joinLit(): string { const parts: string[] = ["a", "b", "c"]; return parts.join("-") }`, "str_join_ok")).status
    ).toBe("verified")
  })
})

describe("L4 ts-dafny full lowering — Strings", () => {
  it("verifies slice, substring, startsWith, endsWith, includes, indexOf", async () => {
    if (!HAS_BAYLEAF) return
    expect((await verify(`//@ ensures \\result == "ell"\nexport function subSwapped(): string { return "hello".substring(4, 1) }`, "str_substring_ok")).status).toBe("verified")
    expect((await verify(`//@ ensures \\result == "hel"\nexport function subNegBad(): string { return "hello".substring(-2, 2) }`, "str_substring_bad")).status).toBe("sat")
    const checks = await verify(
      `//@ ensures \\result == true\nexport function strChecks(): boolean { const s: string = "screenproof"; return s.startsWith("screen") && s.endsWith("proof") && s.includes("een") && s.indexOf("proof") == 6 && s.slice(-5) == "proof" }`,
      "str_checks_ok"
    )
    expect(checks.status).toBe("verified")
  })

  it("verifies and refutes charAt, repeat, padStart, padEnd", async () => {
    if (!HAS_BAYLEAF) return
    expect((await verify(`//@ ensures \\result.length <= 1\nexport function firstChar(s: string, i: number): string { return s.charAt(i) }`, "str_charat_ok")).status).toBe(
      "verified"
    )
    const repeat = `//@ requires Number.isSafeInteger(n) && n >= 0 && n <= 100\n//@ ensures \\result.length == s.length * n\nexport function rep(s: string, n: number): string { return s.repeat(n) }`
    const oversized = await verify(repeat, "str_repeat_oversized")
    expect(oversized.status).toBe("unknown")
    expect(oversized.receipt).toBeUndefined()
    // floor((2^53 - 1) / 100) keeps every result in the ECMAScript string domain.
    const safe = await verify("//@ requires s.length <= 90071992547409\n" + repeat, "str_repeat_ok")
    expect(safe.status).toBe("verified")
    expect(safe.dfySource).toContain("|s| * n <= 9007199254740991")
    const negative = await verify(`//@ ensures \\result.length >= 0\nexport function repNeg(s: string, n: number): string { return s.repeat(n) }`, "str_repeat_neg")
    expect(negative.status).toBe("sat")
    expect(negative.findings[0]?.message).toContain("RangeError")
    expect(() => "a".repeat(-1)).toThrow(RangeError)
    expect(() => "ab".repeat(Number.MAX_SAFE_INTEGER)).toThrow(RangeError)
    expect(
      (await verify(`//@ ensures \\result.length == 5\nexport function pad(s: string): string { return s.length >= 5 ? s.slice(0, 5) : s.padStart(5, "0") }`, "str_pad_ok")).status
    ).toBe("verified")
    expect((await verify(`//@ ensures \\result == "hi..."\nexport function padE(): string { return "hi".padEnd(5, ".") }`, "str_padend_ok")).status).toBe("verified")
    expect((await verify(`//@ ensures \\result == "007"\nexport function padBad(): string { return "7".padEnd(3, "0") }`, "str_pad_bad")).status).toBe("sat")
  })

  it("verifies and refutes template literals and String(x) for string/int/bool", async () => {
    if (!HAS_BAYLEAF) return
    const ok = await verify(
      `//@ ensures \\result == "n=42,ok=true,s=hi"\nexport function fmt(): string { const n: number = 42; const ok: boolean = true; const s: string = "hi"; return \`n=\${n},ok=\${ok},s=\${s}\` }`,
      "str_tpl_ok"
    )
    expect(ok.status).toBe("verified")
    expect((await verify(`//@ ensures \\result == "-7"\nexport function intStr(): string { return String(-7) }`, "str_conv_ok")).status).toBe("verified")
    expect((await verify(`//@ ensures \\result == "false"\nexport function boolStrBad(): string { return String(true) }`, "str_conv_bad")).status).toBe("sat")
  })
})

describe("L4 ts-dafny full lowering — Math & Numeric", () => {
  it("verifies and refutes Math.sign, Math.pow, and ** operator", async () => {
    if (!HAS_BAYLEAF) return
    expect(
      (
        await verify(
          `//@ requires !Number.isNaN(x)\n//@ ensures \\result == -1 || \\result == 0 || \\result == 1\nexport function sgn(x: number): number { return Math.sign(x) }`,
          "math_sign_ok"
        )
      ).status
    ).toBe("verified")
    expect((await verify(`//@ ensures \\result >= 0\nexport function sgnBad(x: number): number { return Math.sign(x) }`, "math_sign_bad")).status).toBe("sat")
    expect((await verify(`//@ ensures \\result == 8\nexport function cubeTwo(): number { return Math.pow(2, 3) }`, "math_pow_ok")).status).toBe("verified")
    expect(
      (
        await verify(
          `//@ requires Number.isSafeInteger(x) && x >= -1000 && x <= 1000\n//@ ensures \\result == x * x\nexport function sq(x: number): number { return x ** 2 }`,
          "math_star_ok"
        )
      ).status
    ).toBe("verified")
    const unbounded = await verify(`//@ ensures \\result == x * x\nexport function sqUnbounded(x: number): number { return x ** 2 }`, "math_star_unbounded")
    expect(unbounded.status).toBe("sat")
    expect(unbounded.counterexamples[0]).toMatchObject({ functionName: "sqUnbounded", replayed: true, bindings: "x = NaN, result = NaN" })
    expect((await verify(`//@ ensures \\result == 0\nexport function sqBad(x: number): number { return x ** 2 }`, "math_star_bad")).status).toBe("sat")
  })

  it("verifies and refutes Number.isInteger, Number.isFinite, Number.isSafeInteger", async () => {
    if (!HAS_BAYLEAF) return
    expect(
      (
        await verify(
          `//@ requires x >= 0 && x <= 100\n//@ ensures \\result == true\nexport function safeRangeOnly(x: number): boolean { return Number.isSafeInteger(x) }`,
          "num_safe_range_only"
        )
      ).status
    ).toBe("sat")
    expect(
      (
        await verify(
          `//@ requires Number.isSafeInteger(x) && x >= 0 && x <= 100\n//@ ensures \\result == true\nexport function safeOk(x: number): boolean { return Number.isSafeInteger(x) }`,
          "num_safe_ok"
        )
      ).status
    ).toBe("verified")
    expect(
      (
        await verify(
          `//@ requires x >= 0 && x <= 100\n//@ ensures \\result == true\nexport function numChecks(x: number): boolean { return Number.isSafeInteger(x) && Number.isInteger(x) && Number.isFinite(x) }`,
          "num_checks_ok"
        )
      ).status
    ).toBe("sat")
    expect((await verify(`//@ ensures \\result == true\nexport function safeBad(x: number): boolean { return Number.isSafeInteger(x) }`, "num_safe_bad")).status).toBe("sat")
  })
})

describe("L4 ts-dafny full lowering — Maps, Sets, Records, Option, Control, Enums", () => {
  it("verifies and refutes Map get/has/set/delete/size/keys and Set has/add/delete/size", async () => {
    if (!HAS_BAYLEAF) return
    const mapOk = await verify(
      `//@ ensures \\result == 42\nexport function mapOps(): number { const m: Map<string, number> = new Map([["a", 1]]); m.set("b", 42); m.delete("a"); if (m.size == 1 && m.has("b") && Array.from(m.keys()).length == 1) return m.get("b") ?? 0; return -1 }`,
      "map_ops_ok"
    )
    expect(mapOk.status).toBe("verified")
    expect(
      (
        await verify(
          `//@ ensures \\result == 99\nexport function mapBad(): number { const m: Map<string, number> = new Map([["a", 1]]); m.delete("a"); return m.get("a") ?? 0 }`,
          "map_ops_bad"
        )
      ).status
    ).toBe("sat")
    expect(
      (
        await verify(
          `//@ ensures \\result == true\nexport function setOps(): boolean { const s: Set<number> = new Set([1, 2]); s.add(3); s.delete(1); return s.size == 2 && s.has(3) && !s.has(1) }`,
          "set_ops_ok"
        )
      ).status
    ).toBe("verified")
    expect(
      (await verify(`//@ ensures \\result == true\nexport function setBad(): boolean { const s: Set<number> = new Set([1, 2]); s.delete(1); return s.has(1) }`, "set_ops_bad"))
        .status
    ).toBe("sat")
  })

  it("verifies object spread, ?? and ?. on Option<T>", async () => {
    if (!HAS_BAYLEAF) return
    const source = `interface Point { x: number; y: number }\n//@ ensures \\result.x == nx && \\result.y == p.y\nexport function withX(p: Point, nx: number): Point { return { ...p, x: nx } }`
    const nan = await verify(source, "rec_spread_nan")
    expect(nan.status).toBe("sat")
    expect(nan.counterexamples[0]).toMatchObject({ functionName: "withX", replayed: true, bindings: expect.stringContaining("NaN") })
    const valid = await verify(source.replace("\\result.x == nx && \\result.y == p.y", "Object.is(\\result.x, nx) && Object.is(\\result.y, p.y)"), "rec_spread_ok")
    expect(valid.status).toBe("verified")
    expect(valid.verifiedFunctions).toEqual(["withX"])
    expect(
      (
        await verify(
          `interface Point { x: number; y: number }\n//@ ensures \\result.x == p.x\nexport function withXBad(p: Point): Point { return { ...p, x: p.x + 1 } }`,
          "rec_spread_bad"
        )
      ).status
    ).toBe("sat")
    expect(
      (
        await verify(
          `interface Box { n: number }\n//@ ensures \\result >= 0\nexport function readOpt(b: Box | undefined): number { const v = b?.n ?? 0; return v >= 0 ? v : 0 }`,
          "opt_chain_ok"
        )
      ).status
    ).toBe("verified")
    expect((await verify(`//@ ensures \\result >= 0\nexport function optLen(xs: number[] | undefined): number { return xs?.length ?? 0 }`, "opt_len_ok")).status).toBe("verified")
  })

  it("verifies do...while loops and safe try...finally (while rejecting unsafe try...finally)", async () => {
    if (!HAS_BAYLEAF) return
    const doOk = await verify(
      `//@ requires Number.isSafeInteger(n) && n >= 1\n//@ ensures \\result == n\nexport function countDo(n: number): number { let i = 0; do {\n  //@ invariant 0 <= i && i <= n\n  i += 1\n} while (i < n); return i }`,
      "do_while_ok"
    )
    expect(doOk.status).toBe("verified")
    const doBad = await verify(
      `//@ requires n >= 0\n//@ ensures \\result == 0\nexport function countDoBad(n: number): number { let i = 0; do {\n  //@ invariant i >= 0\n  i += 1\n} while (i < n); return i }`,
      "do_while_bad"
    )
    expect(doBad.status).not.toBe("verified")
    expect((await verify(`//@ ensures \\result == 1\nexport function safeFinally(): number { let x = 1; try { return x } finally { x = 999 } }`, "try_fin_ok")).status).toBe(
      "verified"
    )
    expect((await verify(`//@ ensures \\result == 1\nexport function badFinally(): number { try { return 1 } finally { return 999 } }`, "try_fin_bad")).status).not.toBe("verified")
  })

  it("verifies numeric and string enums", async () => {
    if (!HAS_BAYLEAF) return
    const enumOk = await verify(
      `enum Color { Red, Green, Blue }\n//@ ensures c == Color.Red ==> \\result == Color.Green\nexport function nextColor(c: Color): Color { switch (c) { case Color.Red: return Color.Green; case Color.Green: return Color.Blue; default: return Color.Red } }`,
      "enum_num_ok"
    )
    expect(enumOk.status).toBe("verified")
    expect(
      (await verify(`enum Role { Admin = "admin", User = "user" }\n//@ ensures \\result == Role.Admin\nexport function roleBad(r: Role): Role { return r }`, "enum_str_bad")).status
    ).toBe("sat")
  })
})

describe("L4 ts-dafny full lowering — Type Narrowing & Utility Types", () => {
  it("verifies typeof narrowing and Array.isArray", async () => {
    if (!HAS_BAYLEAF) return
    expect(
      (await verify(`//@ ensures \\result >= 0\nexport function strLenOpt(s: string | undefined): number { if (typeof s === "string") return s.length; return 0 }`, "typeof_ok"))
        .status
    ).toBe("verified")
    expect(
      (await verify(`//@ ensures \\result >= 0\nexport function arrLenOpt(xs: number[] | undefined): number { if (Array.isArray(xs)) return xs.length; return 0 }`, "is_array_ok"))
        .status
    ).toBe("verified")
    expect((await verify(`//@ ensures \\result == true\nexport function numIsStr(x: number): boolean { return typeof x === "string" }`, "typeof_bad")).status).toBe("sat")
  })

  it("verifies discriminated union narrowing and construction", async () => {
    if (!HAS_BAYLEAF) return
    const source = `type Msg = { kind: "inc"; n: number } | { kind: "reset" }\n//@ ensures \\result == 0 || (msg.kind == "inc" && \\result == msg.n)\nexport function evalMsg(msg: Msg): number { if (msg.kind === "inc") return msg.n; return 0 }`
    const nan = await verify(source, "du_narrow_nan")
    expect(nan.status).toBe("sat")
    expect(nan.counterexamples[0]).toMatchObject({ functionName: "evalMsg", replayed: true, bindings: expect.stringContaining("NaN") })
    const valid = await verify(source.replace("\\result == msg.n", "Object.is(\\result, msg.n)"), "du_narrow_ok")
    expect(valid.status).toBe("verified")
    expect(valid.verifiedFunctions).toEqual(["evalMsg"])
    expect(
      (
        await verify(
          `type Msg = { kind: "inc"; n: number } | { kind: "reset" }\n//@ ensures msg.kind == "reset" ==> \\result == 0\nexport function evalSwitch(msg: Msg): number { switch (msg.kind) { case "inc": return msg.n; case "reset": return 0 } }`,
          "du_switch_ok"
        )
      ).status
    ).toBe("verified")
    expect(
      (
        await verify(
          `type Msg = { kind: "inc"; n: number } | { kind: "reset" }\n//@ ensures \\result.kind == "inc"\nexport function makeInc(n: number): Msg { return { kind: "inc", n } }`,
          "du_ctor_ok"
        )
      ).status
    ).toBe("verified")
    expect(
      (
        await verify(
          `type Msg = { kind: "inc"; n: number } | { kind: "reset" }\n//@ ensures \\result.kind == "reset"\nexport function makeIncBad(n: number): Msg { return { kind: "inc", n } }`,
          "du_ctor_bad"
        )
      ).status
    ).toBe("sat")
  })

  it("verifies Record, Partial, Required, and Readonly utility types", async () => {
    if (!HAS_BAYLEAF) return
    expect(
      (
        await verify(
          `interface Cfg { host?: string; port: number }\n//@ ensures \\result >= 0\nexport function getPort(r: Readonly<Required<Cfg>>, p: Partial<Cfg>, m: Map<string, number>): number { const sum = r.port + (m.get("port") ?? 0) + (p.port ?? 0); return sum >= 0 ? sum : 0 }`,
          "util_types_ok"
        )
      ).status
    ).toBe("verified")
    expect(
      (await verify(`interface Cfg { port?: number }\n//@ ensures \\result == 0\nexport function reqBad(c: Required<Cfg>): number { return c.port }`, "util_types_bad")).status
    ).toBe("sat")
  })
})

import { describe, expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const verify = async (code: string, files?: ReadonlyMap<string, string>, timeoutMs = 20_000) =>
  verifyTsModuleWithBayleaf(code, { ts, filePath: "src/main.ts", ...(files ? { files } : { resolveImports: false }), timeoutMs })

describe("ts-dafny type annotation lowering (Task 2A)", () => {
  it("lowers primitive & {} intersections while still rejecting non-empty unbranded object intersections", async () => {
    const safe = await verify(String.raw`
      type Tag = "a" | "b" | (string & {})
      //@ declare-type Rec { tag: string | undefined }
      interface Rec { tag: Tag | undefined }
      //@ verify
      export function readTag(r: Rec): string | undefined {
        //@ ensures \result === r.tag
        return r.tag
      }
    `)
    expect(safe.findings).toEqual([])
    expect(safe.status).toBe("verified")

    const unbranded = await verify(String.raw`
      type Tagged = string & { extra: number }
      //@ verify
      export function id(x: Tagged): Tagged {
        //@ ensures \result === x
        return x
      }
    `)
    expect(unbranded.status).toBe("unknown")
    expect(unbranded.verifiedCount).toBe(0)
  }, 45_000)

  it("accepts optional properties matching T | undefined input view annotations while keeping real mismatches rejected", async () => {
    const safe = await verify(String.raw`
      type Tier = "low" | "high"
      //@ declare-type Opts { floor: Tier | undefined; capped: boolean | undefined }
      //@ verify
      export function choose(t: Tier, opts: { floor?: Tier; capped?: boolean }): Tier {
        //@ type opts Opts
        //@ ensures opts.capped === true ==> \result === "low"
        if (opts.capped) return "low"
        return opts.floor ?? t
      }
    `)
    expect(safe.findings.filter((f) => f.message.includes("conflicts with the TypeScript"))).toEqual([])
    expect(safe.status).toBe("verified")

    const wrongType = await verify(String.raw`
      //@ declare-type BadDate { at: string | null }
      //@ verify
      export function hasDate(x: { at: Date | null }): boolean {
        //@ type x BadDate
        //@ ensures \result <==> x.at !== null
        return x.at !== null
      }
    `)
    expect(wrongType.findings.some((f) => f.message.includes('conflicts with the TypeScript type of "x"'))).toBe(true)

    const missingVariant = await verify(String.raw`
      type Mode = "a" | "b" | "c"
      //@ declare-type Mode = "a" | "b"
      //@ verify
      export function keep(m: Mode): Mode {
        //@ ensures \result === m
        return m
      }
    `)
    expect(missingVariant.findings.some((f) => f.message.includes('conflicts with the TypeScript declaration of "Mode"'))).toBe(true)
  }, 45_000)

  it("expands same-file as-const array spreads for indexed access types", async () => {
    const safe = await verify(String.raw`
      const BASE = ["a", "b"] as const
      const ALL = ["start", ...BASE] as const
      type Kind = (typeof ALL)[number]
      //@ verify
      export function isStart(k: Kind): boolean {
        //@ ensures \result <==> k === "start"
        return k === "start"
      }
    `)
    expect(safe.findings).toEqual([])
    expect(safe.status).toBe("verified")
  }, 45_000)
})

describe("ts-dafny .filter() pure callee lowering (Task 2B)", () => {
  it("lowers .filter() calling a pure same-module helper with auto-generated requires and catches wrong ensures", async () => {
    const safe = await verify(
      String.raw`
      interface Row { id: string; status: "live" | "done"; flag: "a" | "b" | null }
      //@ verify
      //@ ensures \result <==> (row.status === "live" && row.flag === null && row.id === target)
      const isLive = (row: Row, target: string | null): boolean => row.status === "live" && row.flag === null && row.id === target

      //@ verify
      //@ requires base >= 0
      //@ ensures \result >= base && \result <= base + rows.length
      //@ ensures rows.length === 0 ==> \result === base
      export const liveCount = (base: number, rows: readonly Row[], target: string | null): number =>
        base + rows.filter((r) => isLive(r, target)).length
    `,
      undefined,
      30_000
    )
    expect(safe.dfySource).toContain("spFilter_")
    expect(safe.verifiedFunctions).toContain("isLive")
    expect(safe.findings.some((f) => f.message.includes('Method call ".filter(...)" cannot be soundly lowered'))).toBe(false)

    const buggy = await verify(String.raw`
      interface Row { status: "live" | "done" }
      //@ verify
      const isLive = (row: Row): boolean => row.status === "live"
      //@ verify
      //@ ensures \result === rows.length
      export const badCount = (rows: readonly Row[]): number => rows.filter((r) => isLive(r)).length
    `)
    expect(buggy.status).not.toBe("verified")
  }, 60_000)

  it("refuses impure/extern callees and helpers with user //@ requires inside .filter()", async () => {
    const ext = await verify(String.raw`
      //@ extern
      declare const extCheck: (x: number) => boolean
      //@ verify
      //@ ensures \result <= xs.length
      export const f = (xs: readonly number[]): number => xs.filter((x) => extCheck(x)).length
    `)
    expect(ext.status).not.toBe("verified")
    expect(ext.verifiedCount).toBe(0)

    const userReq = await verify(String.raw`
      //@ verify
      //@ requires x > 0
      const positive = (x: number): boolean => x > 1
      //@ verify
      //@ ensures \result <= xs.length
      export const f = (xs: readonly number[]): number => xs.filter((x) => positive(x)).length
    `)
    expect(userReq.status).not.toBe("verified")
  }, 45_000)
})

describe("ts-dafny private non-escaping const objects & tuple arrays (Task 2C)", () => {
  it("lowers private const records and frozen exported arrays while keeping non-frozen exported arrays conservative", async () => {
    const safeRec = await verify(String.raw`
      interface Day { year: number; month: number; day: number }
      const BASE_YEAR = 2026
      const START: Day = { year: BASE_YEAR, month: 12, day: 1 }
      const key = (d: Day): number => d.year * 10000 + d.month * 100 + d.day
      //@ verify
      //@ requires Number.isSafeInteger(d.year) && d.year >= 0 && d.year <= 9999
      //@ requires Number.isSafeInteger(d.month) && 1 <= d.month && d.month <= 12
      //@ requires Number.isSafeInteger(d.day) && 1 <= d.day && d.day <= 31
      //@ ensures \result <==> d.year * 10000 + d.month * 100 + d.day >= 20261201
      export const onOrAfterStart = (d: Day): boolean => key(d) >= key(START)
    `)
    expect(safeRec.status).toBe("verified")

    const buggyRec = await verify(String.raw`
      interface Day { year: number; month: number; day: number }
      const START: Day = { year: 2026, month: 12, day: 1 }
      const key = (d: Day): number => d.year * 10000 + d.month * 100 + d.day
      //@ verify
      //@ ensures \result === (key(d) >= 20261202)
      export const badStart = (d: Day): boolean => key(d) >= key(START)
    `)
    expect(buggyRec.status).toBe("sat")

    const frozen = await verify(String.raw`
      export const FROZEN_HOURS = Object.freeze([23, 0] as const)
      //@ verify
      //@ ensures \result <==> (h === 23 || h === 0)
      export const isHour = (h: number): boolean => h === FROZEN_HOURS[0] || h === FROZEN_HOURS[1]
    `)
    expect(frozen.status).toBe("verified")

    const mutableExport = await verify(String.raw`
      export const MUTABLE_HOURS = [23, 0] as const
      //@ verify
      //@ ensures \result <==> (h === 23 || h === 0)
      export const isHour = (h: number): boolean => h === MUTABLE_HOURS[0] || h === MUTABLE_HOURS[1]
    `)
    expect(mutableExport.status).not.toBe("verified")
    expect(mutableExport.verifiedCount).toBe(0)
  }, 60_000)

  it("lowers private non-escaping const arrays of primitive tuples", async () => {
    const safe = await verify(String.raw`
      const STEPS: ReadonlyArray<readonly [number, string]> = [
        [10, "X"],
        [5, "V"],
        [1, "I"],
      ]
      //@ verify
      //@ ensures \result === 10
      export const topStep = (): number => {
        const s = STEPS[0]
        if (s === undefined) return 0
        const [v] = s
        return v
      }
    `)
    expect(safe.status).toBe("verified")

    const exportedFrozenTuples = await verify(String.raw`
      export const FROZEN_TUPLES: ReadonlyArray<readonly [number, string]> = Object.freeze([
        [10, "X"],
        [5, "V"],
      ] as const)
      //@ verify
      //@ ensures \result === 10
      export const topTuple = (): number => {
        const s = FROZEN_TUPLES[0]
        if (s === undefined) return 0
        const [v] = s
        return v
      }
    `)
    expect(exportedFrozenTuples.status).not.toBe("verified")
    expect(exportedFrozenTuples.verifiedCount).toBe(0)

    const shadowedHelper = await verify(String.raw`
      interface Day { year: number; month: number; day: number }
      const START: Day = { year: 2026, month: 12, day: 1 }
      const key = (d: Day): number => d.year * 10000 + d.month * 100 + d.day
      //@ verify
      //@ ensures \result === 20261201
      export const readStart = (): number => {
        const key = (x: Day): number => {
          x.year = 0
          return x.year
        }
        return key(START)
      }
    `)
    expect(shadowedHelper.status).not.toBe("verified")
  }, 45_000)
})

describe("ts-dafny Float64 branch pruning, memoization & exact IEEE-754 bounds (Task 2D)", () => {
  it("proves exact IEEE-754 play-clock and catches missing Number.isFinite guard", async () => {
    const safe = await verify(
      String.raw`
      interface Clock { bankedMs: number; runningSince: number | null }
      //@ verify
      export const elapsedMs = (clock: Clock, now: number): number => {
        //@ requires clock.bankedMs >= 0
        //@ ensures \result >= clock.bankedMs
        //@ ensures clock.runningSince === null ==> \result === clock.bankedMs
        //@ ensures clock.runningSince !== null && now >= clock.runningSince && Number.isFinite(now - clock.runningSince) ==> \result === clock.bankedMs + (now - clock.runningSince)
        if (clock.runningSince === null) return clock.bankedMs
        const delta = now - clock.runningSince
        return Number.isFinite(delta) && delta > 0 ? clock.bankedMs + delta : clock.bankedMs
      }
    `,
      undefined,
      30_000
    )
    expect(safe.status).toBe("verified")

    const missingPos = await verify(
      String.raw`
      interface Clock { bankedMs: number; runningSince: number | null }
      //@ verify
      export const negElapsed = (clock: Clock, now: number): number => {
        //@ requires clock.bankedMs >= 0
        //@ ensures \result >= clock.bankedMs
        if (clock.runningSince === null) return clock.bankedMs
        return clock.bankedMs + (now - clock.runningSince)
      }
    `,
      undefined,
      20_000
    )
    expect(missingPos.status).toBe("sat")
  }, 60_000)

  it("proves memoized clamped addition under IEEE-754 Float64 and catches missing upper clamp", async () => {
    const baseFn = String.raw`
      //@ verify
      //@ requires lo <= hi
      //@ ensures lo <= \result && \result <= hi
      const clampBase = (raw: number | null, lo: number, hi: number): number =>
        Math.max(lo, Math.min(raw === null || Number.isNaN(raw) ? 0 : raw, hi))
    `
    const safe = await verify(
      baseFn +
        String.raw`
      //@ verify
      //@ requires lo <= hi && extraMax >= 0
      //@ requires Number.isFinite(lo) && Number.isFinite(hi) && Number.isFinite(cap) && Number.isFinite(extraMax)
      //@ ensures isPro ==> \result === cap
      //@ ensures !isPro ==> clampBase(raw, lo, hi) <= \result
      //@ ensures !isPro ==> \result <= clampBase(raw, lo, hi) + extraMax
      export const limitWith = (isPro: boolean, raw: number | null, extra: number | null, cap: number, lo: number, hi: number, extraMax: number): number => {
        if (isPro) return cap
        const bonus = extra === null || Number.isNaN(extra) ? 0 : extra
        return clampBase(raw, lo, hi) + Math.min(Math.max(0, bonus), extraMax)
      }
    `,
      undefined,
      30_000
    )
    expect(safe.status).toBe("verified")

    const buggy = await verify(
      baseFn +
        String.raw`
      //@ verify
      //@ requires lo <= hi && extraMax >= 0
      //@ requires Number.isFinite(lo) && Number.isFinite(hi) && Number.isFinite(extraMax)
      //@ ensures \result <= clampBase(raw, lo, hi) + extraMax
      export const badLimitWith = (raw: number | null, extra: number | null, lo: number, hi: number, extraMax: number): number => {
        const bonus = extra === null || Number.isNaN(extra) ? 0 : extra
        return clampBase(raw, lo, hi) + Math.max(0, bonus)
      }
    `,
      undefined,
      20_000
    )
    expect(buggy.status).toBe("sat")
  }, 60_000)

  it("refutes an IEEE-754 lerp rounding violation (does not assume mathematical [a, b] containment)", async () => {
    // Exact IEEE-754 rounding counterexample: 0.3 + (0.9 - 0.3) * 1.0 === 0.9000000000000001 > 0.9
    const adversarial = await verify(
      String.raw`
      const naiveLerp = (a: number, b: number, t: number): number => {
        //@ type a real
        //@ type b real
        //@ type t real
        //@ type \result real
        return a + (b - a) * t
      }
      //@ verify
      export const badBound = (t: number): number => {
        //@ type t real
        //@ type \result real
        //@ requires 0.0 <= t && t <= 1.0
        //@ ensures 0.3 <= \result && \result <= 0.9
        return naiveLerp(0.3, 0.9, t)
      }
    `,
      undefined,
      30_000
    )
    expect(0.3 + (0.9 - 0.3) * 1.0 > 0.9).toBe(true)
    expect(adversarial.status).toBe("sat")
  }, 45_000)
})

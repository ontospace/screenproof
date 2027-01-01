import { describe, expect, test } from "bun:test"
import { parseColor } from "../src/check/color/parse"
import { intervalDiv, pointInterval } from "../src/check/layout/interval"
import {
  canonicalizeDbm,
  cloneDbm,
  createInitialDbm,
  dbmKey,
  delayUpDbm,
  extrapolateDbm,
  getBound,
  intersectConstraint,
  isDbmEmpty,
  isDbmIncluded,
  resetClockDbm,
  setBound,
} from "../src/check/timing/dbm"

describe("DBM dimensions, clock coordinates and closure", () => {
  test("malformed dimensions cannot turn a finite algorithm into an infinite loop", () => {
    for (const n of [-2, -0.5, 0.1, NaN, Infinity, Number.MAX_SAFE_INTEGER]) expect(() => createInitialDbm(n)).toThrow(RangeError)
    const good = createInitialDbm(1)
    for (const dbm of [
      { ...good, size: Infinity },
      { ...good, size: 1.5 },
      { ...good, size: 0 },
      { ...good, values: new Float64Array(3) },
      { ...good, strict: new Uint8Array(1) },
    ]) {
      for (const visit of [canonicalizeDbm, delayUpDbm, dbmKey, isDbmEmpty, cloneDbm]) expect(() => visit(dbm)).toThrow(RangeError)
      expect(() => resetClockDbm(dbm, 1)).toThrow(RangeError)
      expect(() => extrapolateDbm(dbm, [0, 4])).toThrow(RangeError)
      expect(() => isDbmIncluded(dbm, good)).toThrow(RangeError)
    }
  })

  test("a column just beyond the row cannot read or overwrite the next row", () => {
    const dbm = createInitialDbm(2)
    const initial = cloneDbm(dbm)
    for (const n of [-1, 0.25, 3, Infinity, NaN]) {
      expect(() => getBound(dbm, 0, n)).toThrow(RangeError)
      expect(() => setBound(dbm, 0, n, { v: -4, strict: true })).toThrow(RangeError)
      expect(() => resetClockDbm(dbm, n)).toThrow(RangeError)
      expect(intersectConstraint(dbm, { clock: "x", value: -5, op: "<" }, new Map([["x", n]]))).toBe(false)
    }
    expect(dbm).toEqual(initial)
  })

  test("finite closure preserves the strict upper bound and detects inconsistent clocks", () => {
    const clocks = new Map([
      ["x", 1],
      ["y", 2],
    ])
    const dbm = createInitialDbm(2)
    delayUpDbm(dbm)
    const all = cloneDbm(dbm)
    expect(intersectConstraint(dbm, { clock: "x", value: 5, op: "<" }, clocks)).toBe(true)
    canonicalizeDbm(dbm)
    expect(getBound(dbm, 2, 0)).toEqual({ v: 5, strict: true })
    expect(isDbmIncluded(dbm, all)).toBe(true)
    expect(isDbmIncluded(all, dbm)).toBe(false)
    const copy = cloneDbm(dbm)
    expect(intersectConstraint(dbm, { clock: "y", value: 5, op: ">=" }, clocks)).toBe(true)
    canonicalizeDbm(dbm)
    expect(isDbmEmpty(dbm)).toBe(true)
    resetClockDbm(copy, 1)
    extrapolateDbm(copy, [0, 4, 6])
    expect(getBound(copy, 1, 0)).toEqual({ v: 0, strict: false })
    expect(isDbmEmpty(copy)).toBe(false)
    expect(isDbmEmpty(createInitialDbm(0))).toBe(false)
  })
})

test("invalid or indeterminate endpoints widen interval division without NaN", () => {
  for (const b of [{ lo: 0, hi: -1 }, { lo: NaN, hi: 0 }, { lo: -1, hi: 0 }, pointInterval(Infinity)])
    expect(intervalDiv(pointInterval(Infinity), b)).toEqual({ lo: -Infinity, hi: Infinity })
  const q = intervalDiv(pointInterval(1), pointInterval(3))
  expect(q.lo).toBeLessThan(1 / 3)
  expect(q.hi).toBeGreaterThan(1 / 3)
})

test("periodic hue bounds enclose finite angles even when a period index cannot be incremented", () => {
  for (const h of ["-360", "720", "360000000", "1e100turn", "-1e180grad", "1e308rad"]) {
    const color = parseColor("hsl(" + h + " 100% 50%)")
    if (!color.ok) throw new Error(h + " " + color.reason)
    expect(color.value.r.hi).toBe(1)
    expect(color.value.g.lo).toBe(0)
    expect(color.value.b.lo).toBe(0)
  }
})

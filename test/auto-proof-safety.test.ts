// Unit and integration tests with real Z3 for the zero-annotation automatic proof engine.
import { describe, expect, test } from "bun:test"
import { createVcCache } from "../src/verify/cache"
import { AUTO_PROOF_RULE_IDS, runAutoProofs } from "../src/verify/auto-proof/index"

const codesOf = (findings: readonly { readonly code: string }[]): string[] => findings.map((f) => f.code)

const expectCleanCounterexample = (ce: string | undefined): void => {
  if (ce === undefined) return
  expect(ce).not.toMatch(/\(define-fun|\(declare-|\(model|sp_|DafnyDt!|poly!|\$Heap|[∀∃⇒¬∧∨⊢λ]/)
}

describe("auto-proof: rule 1 ts/div-by-zero", () => {
  test("detects literal zero, weak guard (b >= 0), local zero summary, and caller passing 0", async () => {
    const res = await runAutoProofs([
      {
        path: "src/math.ts",
        code: `
export const litZero = (a: number) => a / 0
export const weakGuard = (a: number, b: number) => {
  if (b >= 0) return a / b
  return 0
}
const getZero = () => 0
export const viaSummary = (a: number) => a / getZero()
export const modZero = (a: number) => a % 0
const rawDiv = (a: number, b: number) => a / b
export const badCaller = () => rawDiv(10, 0)
export const reachableZero = (a: number, cond: boolean) => {
  let d = 0
  if (cond) d = 2
  return a / d
}
`,
      },
    ])
    const divFindings = res.findings.filter((f) => f.code === "ts/div-by-zero")
    expect(divFindings.length).toBeGreaterThanOrEqual(6)
    const weak = divFindings.find((f) => f.message.includes("`b` can be 0"))
    expect(weak).toBeDefined()
    expect(weak?.level).toBe("smt-proved")
    expect(weak?.counterexample).toContain("b = 0")
    expectCleanCounterexample(weak?.counterexample)
  })

  test("flags unguarded exported param divisors, and does NOT flag guarded divisions or regex literals", async () => {
    const res = await runAutoProofs([
      {
        path: "src/safe-math.ts",
        code: `
export const div = (a: number, b: number) => a / b
export const safeGt = (a: number, b: number) => {
  if (b > 0) return a / b
  return 0
}
export const safeNeq = (a: number, b: number) => {
  if (b !== 0) return a / b
  return 0
}
export const safeBoth = (a: number, b: number) => {
  if (b >= 0 && b !== 0) return a / b
  return 0
}
export const safeEarly = (a: number, b: number) => {
  if (b === 0) throw new Error("zero")
  return a / b
}
export const safeLen = (arr: number[]) => {
  if (arr.length === 0) return 0
  return 100 / arr.length
}
export const regexTest = (s: string) => /^foo\\/bar\\/0$/.test(s)
`,
      },
    ])
    const divFindings = res.findings.filter((f) => f.code === "ts/div-by-zero")
    expect(divFindings).toHaveLength(1)
    expect(divFindings[0]?.location).toBe("src/safe-math.ts:2")
    expect(divFindings[0]?.counterexample).toContain("b = 0")
    expect(res.proved.some((p) => p.property.startsWith("ts/div-by-zero:"))).toBe(true)
  })
})

describe("auto-proof: rule 2 ts/bounds-out-of-range", () => {
  test("detects off-by-one loop, negative index, arr[arr.length], empty fallthrough, empty literal, inverted slice, and caller passing []", async () => {
    const res = await runAutoProofs([
      {
        path: "src/bounds.ts",
        code: `
export const offByOne = (arr: number[]) => {
  let s = 0
  for (let i = 0; i <= arr.length; i++) {
    s += arr[i]!
  }
  return s
}
export const negIdx = (arr: number[]) => arr[-1]
export const eqLen = (arr: number[]) => arr[arr.length]
export const emptyFallthrough = (arr: number[]) => {
  if (arr.length === 0) {
    console.warn("empty")
  }
  return arr[0]
}
export const emptyLit = () => {
  const xs: number[] = []
  return xs[0]
}
export const smallLit = () => {
  const xs = [1, 2]
  return xs[2]
}
export const invertedSlice = (arr: number[]) => arr.slice(5, 2)
const head = (arr: number[]) => arr[0]
export const badEmptyCaller = () => head([])
`,
      },
    ])
    const bf = res.findings.filter((f) => f.code === "ts/bounds-out-of-range")
    expect(bf.length).toBeGreaterThanOrEqual(7)
    const offByOne = bf.find((f) => (f.message.includes("off-by-one") && f.message.includes("<= arr.length")) || f.message.includes("can reach `arr.length`"))
    expect(offByOne).toBeDefined()
    expect(offByOne?.level).toBe("smt-proved")
    expectCleanCounterexample(offByOne?.counterexample)
  })

  test("does NOT flag standard loops, guarded accesses, push-then-index, object indexing, .at(-1), or .slice(-1)", async () => {
    const res = await runAutoProofs([
      {
        path: "src/safe-bounds.ts",
        code: `
export const sum = (arr: number[]) => {
  let total = 0
  for (let i = 0; i < arr.length; i++) {
    total += arr[i]
  }
  return total
}
export const sumRev = (arr: number[]) => {
  let total = 0
  for (let i = arr.length - 1; i >= 0; i--) {
    total += arr[i]
  }
  return total
}
export const safeHead = (arr: number[]) => {
  if (arr.length === 0) return 0
  return arr[0]
}
export const safePush = () => {
  const xs: number[] = []
  xs.push(42)
  return xs[0]
}
export const safeLast = (arr: number[]) => arr.at(-1)
export const safeSlice = (arr: number[]) => arr.slice(-1)
export const objLookup = (rec: Record<string, number>, key: string) => rec[key]
`,
      },
    ])
    expect(res.findings.filter((f) => f.code === "ts/bounds-out-of-range")).toHaveLength(0)
    expect(res.proved.some((p) => p.property.startsWith("ts/bounds-out-of-range:"))).toBe(true)
  }, 20_000)
})

describe("auto-proof: rule 3 ts/unsafe-non-null-assertion", () => {
  test("flags unguarded map.get!, find!, pop!, arr[0]!, and partially-narrowed nullable params", async () => {
    const res = await runAutoProofs([
      {
        path: "src/non-null.ts",
        code: `
export const badMap = (m: Map<string, number>, k: string) => m.get(k)!
export const badFind = (xs: number[]) => xs.find((x) => x > 5)!
export const badPop = (xs: number[]) => xs.pop()!
export const badHead = (xs: number[]) => xs[0]!
export const badParam = (x: string | null) => x!.length
export const halfNarrow = (x: string | null | undefined) => {
  if (x !== undefined) return x!.length
  return 0
}
`,
      },
    ])
    const nf = res.findings.filter((f) => f.code === "ts/unsafe-non-null-assertion")
    expect(nf.length).toBeGreaterThanOrEqual(6)
  })

  test("does NOT flag map.has, map.set, while (length > 0) pop, if (length > 0) arr[0]!, or proper null checks", async () => {
    const res = await runAutoProofs([
      {
        path: "src/safe-non-null.ts",
        code: `
export const okMapHas = (m: Map<string, number>, k: string) => {
  if (m.has(k)) return m.get(k)!
  return 0
}
export const okMapSet = (m: Map<string, number>, k: string) => {
  m.set(k, 1)
  return m.get(k)!
}
export const okPopLoop = (stack: number[]) => {
  let last = 0
  while (stack.length > 0) last = stack.pop()!
  return last
}
export const okHead = (xs: number[]) => {
  if (xs.length > 0) return xs[0]!
  return 0
}
export const okLoop = (xs: number[]) => {
  let s = 0
  for (let i = 0; i < xs.length; i++) s += xs[i]!
  return s
}
export const okNull = (x: string | null | undefined) => {
  if (x != null) return x!.length
  return 0
}
export const okEarly = (x: string | null) => {
  if (x === null) return 0
  return x!.length
}
export const okNonNullParam = (x: string) => x!.length
`,
      },
    ])
    expect(res.findings.filter((f) => f.code === "ts/unsafe-non-null-assertion")).toHaveLength(0)
  }, 20_000)
})

describe("auto-proof: rule 4 ts/non-termination", () => {
  test("detects while(true) without exit, wrong-direction counter, missing update, non-shrinking while, and diverging recursion", async () => {
    const res = await runAutoProofs([
      {
        path: "src/loops.ts",
        code: `
export const infWhile = () => {
  let x = 0
  while (true) { x += 1 }
}
export const wrongDir = (n: number) => {
  let s = 0
  for (let i = 0; i < n; i--) s += i
  return s
}
export const missingUpdate = (n: number) => {
  let s = 0
  for (let i = 0; i < n; ) s += i
  return s
}
export const staleWhile = (s: string) => {
  while (s.length > 0) console.warn(s)
}
export const staleWhileNeq = (xs: number[]) => {
  while (xs.length !== 0) console.warn(xs.length)
}
export const infRecNoBase = (n: number): number => {
  return infRecNoBase(n)
}
export const infRecSameArg = (n: number): number => {
  if (n <= 0) return 0
  return infRecSameArg(n)
}
`,
      },
    ])
    const tf = res.findings.filter((f) => f.code === "ts/non-termination")
    expect(tf.length).toBeGreaterThanOrEqual(7)
  }, 20_000)

  test("proves termination for standard loops, two-pointer loops, shrinking slice loops, break/return while(true), and shrinking recursion", async () => {
    const res = await runAutoProofs([
      {
        path: "src/term.ts",
        code: `
export const okBreak = () => {
  let i = 0
  while (true) {
    i += 1
    if (i > 5) break
  }
  return i
}
export const okTwoPtr = (xs: number[]) => {
  let lo = 0
  let hi = xs.length - 1
  while (lo < hi) { lo += 1; hi -= 1 }
  return lo
}
export const okSlice = (s: string) => {
  let count = 0
  while (s.length > 0) {
    s = s.slice(1)
    count += 1
  }
  return count
}
export const okFact = (n: number): number => {
  if (!Number.isSafeInteger(n) || n <= 1) return 1
  return n * okFact(n - 1)
}
export const okRecSlice = (s: string): number => {
  if (s.length === 0) return 0
  return 1 + okRecSlice(s.slice(1))
}
`,
      },
    ])
    expect(res.findings.filter((f) => f.code === "ts/non-termination")).toHaveLength(0)
    expect(res.proved.filter((p) => p.property.startsWith("ts/non-termination:")).length).toBeGreaterThanOrEqual(4)
  }, 20_000)
})

describe("auto-proof: rule 5 ts/integer-overflow-nan", () => {
  test("detects MAX_SAFE_INTEGER overflow, negative new Array(n), 0/0, Number('abc'), and Math.sqrt(-1)", async () => {
    const res = await runAutoProofs([
      {
        path: "src/overflow.ts",
        code: `
export const over = () => 9007199254740991 + 1
export const overNamed = () => Number.MAX_SAFE_INTEGER + 10
export const negArr = () => new Array(-1)
export const pathNegArr = (n: number) => {
  if (n < 0) return new Array(n)
  return []
}
export const zeroZero = () => 0 / 0
export const badNum = () => Number("abc") + 1
export const badSqrt = () => Math.sqrt(-1)
`,
      },
    ])
    const of = res.findings.filter((f) => f.code === "ts/integer-overflow-nan")
    expect(of.length).toBeGreaterThanOrEqual(7)
    expect(of.some((f) => f.level === "smt-proved")).toBe(true)
  })

  test("does NOT flag safe BigInt, Number(''), Number('42'), valid new Array(n), or Math.sqrt(x)", async () => {
    const res = await runAutoProofs([
      {
        path: "src/safe-overflow.ts",
        code: `
export const okBig = () => 9007199254740992n + 1n
export const okNumStr = () => Number("42") + Number("")
export const okArr = (n: number) => {
  if (Number.isInteger(n) && n >= 0 && n <= 0xffffffff) return new Array(n)
  return []
}
export const okSqrt = (x: number) => {
  if (x >= 0) return Math.sqrt(x)
  return 0
}
export const okCompare = (x: number) => x > Number.MAX_SAFE_INTEGER
`,
      },
    ])
    expect(res.findings.filter((f) => f.code === "ts/integer-overflow-nan")).toHaveLength(0)
  })
})

describe("auto-proof: rule 6 ts/unreachable-or-assertion-fail", () => {
  test("detects contradictory branch (x > 5 && x < 3), subsumed else-if, assert(false), and contradicted assert", async () => {
    const res = await runAutoProofs([
      {
        path: "src/reach.ts",
        code: `
declare function assert(cond: boolean): void
export const contra = (x: number) => {
  if (x > 5 && x < 3) return 1
  return 0
}
export const subsumed = (x: number) => {
  if (x > 0) return 1
  else if (x > 5) return 2
  return 0
}
export const badAssert = () => {
  assert(false)
}
export const pathAssert = (x: number) => {
  if (x < 0) assert(x > 0)
}
`,
      },
    ])
    const rf = res.findings.filter((f) => f.code === "ts/unreachable-or-assertion-fail")
    expect(rf.length).toBeGreaterThanOrEqual(4)
    expect(rf.filter((f) => f.level === "smt-proved").length).toBeGreaterThanOrEqual(3)
  })

  test("does NOT flag feasible branches or opaque calls in else-if chains", async () => {
    const res = await runAutoProofs([
      {
        path: "src/safe-reach.ts",
        code: `
declare function getStatus(): string
export const feasible = (x: number) => {
  if (x > 5) return 2
  else if (x > 0) return 1
  return 0
}
export const opaqueCalls = () => {
  if (getStatus() === "a") return 1
  else if (getStatus() === "a") return 2
  return 0
}
`,
      },
    ])
    expect(res.findings.filter((f) => f.code === "ts/unreachable-or-assertion-fail")).toHaveLength(0)
  })
})

describe("auto-proof: synthesizer, caching, filtering, and result contract", () => {
  test("inducts over real loop backedges and inlines returns with Float64 semantics", async () => {
    const path = "src/synth-sample.ts"
    const code = `
export const getZero = () => 0
export const getLen = (xs: number[]) => xs.length
export const chainedZero = () => getZero()
export const loopDemo = (arr: number[]) => {
  for (let i = 0; i < arr.length; i++) arr[i]
  for (let j = arr.length - 1; j >= 0; j--) arr[j]
}
export const countDown = (n: number): number => {
  if (n <= 0) return 0
  return countDown(n - 1)
}

export function safe(n:number):number{
 if(!Number.isSafeInteger(n)||n<=0)return 0
 return safe(n-1)
}
export function assertContracts(arr:number[]){
 if(!Array.isArray(arr))return
 if(chainedZero()!==0)throw 1
 const len=getLen(arr)
 if(len<0 || len==null)throw 2
 return len
}
`
    const result = await runAutoProofs([{ path, code }], { explainBranches: true })
    const ranks = result.proved.filter((c) => c.ruleId === "ts/non-termination")
    expect(ranks.map((p) => [p.subject, p.level])).toEqual([6, 7, 14].map((n) => [path + ":" + n, "smt-proved"]))
    const indices = result.proved.filter((c) => c.ruleId === "ts/bounds-out-of-range")
    expect(indices.map((p) => p.subject)).toEqual([path + ":6", path + ":7"])
    expect(result.findings.filter((f) => f.code === "ts/bounds-out-of-range")).toEqual([])
    expect(ranks[0]?.property).toContain("i strictly increases")
    expect(ranks[1]?.property).toContain("j strictly decreases")
    expect(ranks[2]?.property).toContain("n strictly decreases")
    // The original unbounded countdown can stall even for a finite input.
    const issue = result.findings.find((f) => f.code === "ts/non-termination")
    expect(issue).toMatchObject({ location: path + ":9", severity: "error" })
    expect(issue?.counterexample).toMatch(/n = (?:-?[0-9.]+|NaN|Infinity)/)
    const witness = Number(issue?.counterexample?.split("n = ")[1])
    expect(!(witness <= 0) && Object.is(witness - 1, witness)).toBe(true)
    for (const line of [20, 22]) {
      expect(result.branches).toContainEqual(expect.objectContaining({ location: path + ":" + line, arm: "then", status: "unreachable" }))
      expect(result.branches).toContainEqual(expect.objectContaining({ location: path + ":" + line, arm: "else", status: "reachable" }))
    }
  })

  test("respects VcCache, onlyFiles, enabledRuleIds, skipSmt, and omits test files by default", async () => {
    const cache = createVcCache({ maxMemoryEntries: 64 })
    const files = [
      { path: "src/a.ts", code: "export const f = (x: number) => { if (x > 5 && x < 3) return 1; return x / 0 }" },
      { path: "src/a.test.ts", code: "export const t = () => 1 / 0" },
    ]
    const full = await runAutoProofs(files, { cache })
    expect(full.findings.every((f) => !f.location.startsWith("src/a.test.ts"))).toBe(true)
    expect(cache.size()).toBeGreaterThan(0)
    expect(codesOf(full.findings)).toContain("ts/div-by-zero")
    expect(codesOf(full.findings)).toContain("ts/unreachable-or-assertion-fail")

    const filtered = await runAutoProofs(files, { cache, enabledRuleIds: new Set(["ts/div-by-zero"]) })
    expect(filtered.findings.every((f) => f.code === "ts/div-by-zero")).toBe(true)

    const emptyOnly = await runAutoProofs(files, { onlyFiles: new Set(["src/other.ts"]) })
    expect(emptyOnly.findings).toHaveLength(0)

    const noSmt = await runAutoProofs(files, { skipSmt: true })
    expect(noSmt.findings.some((f) => f.code === "ts/div-by-zero")).toBe(true)
    expect(noSmt.findings.some((f) => f.code === "ts/unreachable-or-assertion-fail")).toBe(false)

    expect(AUTO_PROOF_RULE_IDS).toHaveLength(6)
  })
})

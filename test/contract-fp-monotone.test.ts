import { expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { encodeFloat64Smt as fp } from "../src/verify/ts-dafny/fp-numeric"
import { FpTerms, numberLiteral } from "../src/verify/ts-dafny/fp-terms"

const filePath = "src/bands.ts"
const check = (program: string, signal?: AbortSignal) =>
  verifyTsModuleWithBayleaf(program, {
    filePath,
    backend: "native",
    resolveImports: false,
    ...(signal ? { signal } : {}),
  })
const bands = String.raw`const capacity=8
const width=5
const top=(x:number):number=>Number.isNaN(x)?1:Math.min(capacity,Math.ceil(x/width))
//@ ensures n >= 1 ==> 1 <= \result && \result <= capacity
//@ ensures n > (capacity - 1) * width ==> \result === capacity
//@ ensures \result <= top(n+1)
export const band=(n:number):number=>top(n)
//@ ensures \result <= 15
//@ ensures 1 <= x ==> \result >= 9
//@ ensures \result <= score(x+1)
export const score=(x:number):number=>Number.isNaN(x)?8:Math.min(15,8+x)`
const replay = async (program: string, expression: string) => {
  const js = await ts.transpileModule(program.replaceAll("export const", "const"), filePath, {
    target: ts.ScriptTarget.ESNext,
  })
  const out: unknown = new Function(`${js}\nreturn ${expression}`)()
  return out
}

it("proves non-strict order through constant scaling, rounding, translated inputs and saturation", async () => {
  const proof = await check(bands)
  expect(proof.status, proof.reason).toBe("verified")
  expect(proof.verifiedFunctions?.toSorted()).toEqual(["band", "score"])
  expect(proof.receipt).toMatchObject({
    engine: "smt",
    ruleId: "ts-dafny/fp-probe",
    status: "verified",
  })
  expect(new Set(proof.trustBoundary.map((note) => note.kind + ":" + note.name))).toEqual(new Set(["float-semantics:top"]))
  expect(await replay(bands, "[band(35),band(35.00000000000001),band(Infinity),band(NaN),score(-Infinity)]")).toEqual([7, 8, 8, 1, -Infinity])
  const interrupted = await check(bands, AbortSignal.abort())
  expect(interrupted.status).toBe("timeout")
  expect(interrupted.receipt).toBeUndefined()
})

it("rejects a closed endpoint and reversed comparison at the exact affected function", async () => {
  for (const [code, name, witness, expression, expected, safe] of [
    [bands.replace("n > (capacity - 1) * width", "n >= 35"), "band", "n = 35, result = 7", "band(35)", 7, "score"],
    [bands.replace("score(x+1)", "score(x-1)"), "score", "x = 0, result = 8", "[score(0),score(-1)]", [8, 7], "band"],
  ] as const) {
    const failed = await check(code)
    expect(failed.status, failed.reason).toBe("sat")
    expect(failed.verifiedFunctions).toEqual([safe])
    expect(failed.receipt).toBeUndefined()
    expect(failed.findings[0]).toMatchObject({
      filePath,
      functionName: name,
      ruleId: "ts/contract-violation",
      level: "smt-proved",
    })
    expect(failed.counterexamples[0]).toMatchObject({
      functionName: name,
      replayed: true,
      confirmedObligation: true,
      bindings: witness,
    })
    expect(await replay(code, expression)).toEqual(expected)
  }
})

it("checks a new call's preconditions in a postcondition and still rejects unverified execution recursion", async () => {
  const bad = await check(String.raw`export function step(x:number):number {
    //@ requires x >= 0
    //@ ensures \result >= step(x-1)
    return x+1
  }`)
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]).toMatchObject({
    filePath,
    functionName: "step",
    ruleId: "ts/contract-violation",
    level: "smt-proved",
  })
  expect(bad.findings[0]!.message).toContain("precondition of step")
  expect(bad.counterexamples[0]).toMatchObject({
    replayed: true,
    confirmedObligation: true,
    bindings: "x = 0",
  })
  const recursive = await check(String.raw`export function spin(x:number):number {
    //@ ensures \result === x
    return spin(x+1)
  }`)
  expect(recursive.status, recursive.reason).toBe("unknown")
  expect(recursive.findings[0]).toMatchObject({
    filePath,
    functionName: "spin",
    severity: "inconclusive",
  })
  expect(recursive.receipt).toBeUndefined()
})

it("keeps signed zero and handles a strict positive input rounded all the way to zero", async () => {
  const source = String.raw`export function half(x:number):number {
    //@ ensures Object.is(x,-0) ==> Object.is(\result,-0)
    //@ ensures x===Infinity ==> \result === Infinity
    //@ ensures Number.isNaN(x) ==> Number.isNaN(\result)
    return Math.ceil(x / 2)
  }`
  const proof = await check(source)
  expect(proof.status, proof.reason).toBe("verified")
  expect(proof.receipt).toMatchObject({ engine: "smt", status: "verified" })
  const bad = await check(String.raw`export function half(x:number):number {
    //@ ensures x > 0 ==> \result >= 1
    return Math.ceil(x / 2)
  }`)
  expect(bad.status, bad.reason).toBe("sat")
  expect(bad.findings[0]).toMatchObject({
    filePath,
    functionName: "half",
    ruleId: "ts/contract-violation",
    level: "smt-proved",
  })
  expect(bad.counterexamples[0]).toMatchObject({
    replayed: true,
    confirmedObligation: true,
    bindings: "x = 5e-324, result = 0",
  })
  expect(Math.ceil(Number.MIN_VALUE / 2)).toBe(0)
})

it("links only live equal transformations, guards adjacent endpoints and keeps the exact IEEE query", () => {
  const terms = new FpTerms()
  const x = terms.placeholder("num"),
    y = terms.placeholder("num"),
    d = numberLiteral(5)
  const divide = (arg: typeof x) => terms.numericOperation(`(fp.div RNE ${arg.text} ${d.text})`, "/", arg, d)
  const dead = divide(terms.placeholder("num"))
  const a = divide(x),
    b = divide(y)
  terms.enclosures.monotone.compare(">", x, numberLiteral(35))
  terms.enclosures.monotone.compare("<", y, numberLiteral(-35))
  const goal = terms.bool(`(fp.gt ${a.text} ${b.text})`)
  const script = terms.script([goal], false, true)
  expect(script).not.toContain(dead.text)
  expect(script).toContain(`(=> (fp.leq ${x.text} ${y.text}) (fp.leq ${a.text} ${b.text}))`)
  const next = 35.00000000000001
  expect(script).toContain(`(=> (fp.geq ${x.text} ${fp(next)}) (fp.geq ${a.text} ${fp(next / 5)}))`)
  expect(script).toContain(`(=> (fp.leq ${y.text} ${fp(-next)}) (fp.leq ${b.text} ${fp(-next / 5)}))`)
  expect(terms.script([goal], false)).toContain("(fp.div RNE")
})

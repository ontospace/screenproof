import { expect, test } from "bun:test"
import { replayBranchInputs } from "../src/verify/auto-proof/float-replay"

const file = "src/pattern.ts"
const trace = async (code: string, inputs: string[]) =>
  replayBranchInputs(
    [{ path: file, code }],
    inputs.map((arg) => ({ file, exportName: "probe", args: [arg] }))
  )
const native = (code: string) => Function(new Bun.Transpiler({ loader: "ts" }).transformSync(code.replace("export ", "")) + ";return probe")() as (text: string) => boolean

test("raw pattern parts keep their escapes, interpolation and constructor flags", async () => {
  for (const token of ["token", "alternate"]) {
    const source = [
      "const suffix=String.raw`\\d`",
      "const " + token + "=new RegExp([String.raw`^a\\.`,String.raw`${suffix}$`].join(''), 'i')",
      "export function probe(text:string){",
      "  if (" + token + ".test(text)) return true",
      "  return false",
      "}",
    ].join("\r\n")
    const args = ["A.2", "aZ3"]
    const results = await trace(source, args)
    expect(args.map(native(source))).toEqual([true, false])
    for (const [i, arm] of ["then", "else"].entries()) {
      expect(results[i]?.completion).toBe("returned")
      expect(results[i]?.reached).toEqual([
        expect.objectContaining({ location: file + ":4", arm, status: "reachable", level: "static-ir-proved", condition: token + ".test(text)" }),
      ])
    }
  }
})

test("String.raw evaluates the second substitution before the first coercion, including abrupt completion", async () => {
  const source = [
    "export function probe(text:string){let n=0",
    'const first={toString(){ n*=4; return "a" }}',
    "try { const out=String.raw`${first}\n${++n}` } catch { return false }",
    "if(n===4) return true",
    "return false}",
  ].join("\n")
  for (const [expression, arm] of [
    ["n===4", "then"],
    ["n===3", "else"],
  ] as const) {
    const code = source.replace("n===4", expression)
    const [r] = await trace(code, [""])
    expect(native(code)("")).toBe(arm === "then")
    expect(r?.completion).toBe("returned")
    expect(r?.reached).toEqual([expect.objectContaining({ location: file + ":5", arm, level: "static-ir-proved" })])
  }
  const bad = source.replace('n*=4; return "a"', "throw 1").replace("catch { return false }", "catch {}").replace("n===4", "n===1")
  expect(native(bad)("")).toBeTrue()
  expect((await trace(bad, [""]))[0]?.reached).toEqual([expect.objectContaining({ location: file + ":5", arm: "then" })])
})

test("invalid patterns, duplicate flags and a Symbol conversion take the catch path", async () => {
  for (const expression of ["new RegExp('(')", "new RegExp('x','ii')", "String.raw`${Symbol('s')}`"]) {
    const code = "export function probe(text:string){ let n=0; try{ " + expression + "; n=1 }catch{n=2}\nif(n===2)return true;return false}"
    expect(native(code)("")).toBeTrue()
    const [r] = await trace(code, [""])
    expect(r?.completion).toBe("returned")
    expect(r?.reached).toEqual([expect.objectContaining({ location: file + ":2", arm: "then", level: "static-ir-proved" })])
  }
})

test("shadowed tags and constructors never acquire built-in behavior", async () => {
  for (const [index, code] of [
    "export function probe(text:string){const String={raw(){return 'other'}}; const s=String.raw`x`;\nif(s==='x')return true; return false}",
    "export function probe(text:string){const RegExp=class { test(){return false} }; const s=new RegExp('x');\nif(s.test(text))return true; return false}",
  ].entries()) {
    const [r] = await trace(code, ["x"])
    expect(native(code)("x")).toBeFalse()
    expect(r?.reached.some((b) => b.location === file + ":2" && b.arm === "then")).toBeFalse()
    if (index === 0) {
      expect(r?.completion).toBe("inconclusive")
      expect(r?.incomplete.some((b) => b.reason.includes("TaggedTemplateExpression"))).toBeTrue()
    } else {
      expect(r?.completion).toBe("returned")
      expect(r?.reached).toEqual([expect.objectContaining({ location: file + ":2", arm: "else", level: "static-ir-proved" })])
    }
  }
})

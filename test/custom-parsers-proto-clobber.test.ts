import { describe, expect, test } from "bun:test"
import { verifyProtoClobber } from "../src/verify/proto-clobber/index"

const DANGEROUS = ["__proto__", "constructor", "prototype"]

const check = async (body: string) =>
  verifyProtoClobber([{ path: "write.ts", code: `export const write = (obj: Record<string, unknown>, key: string, v: unknown) => {\n${body}\n}\n` }])

const expectGuard = async (body: string, safe: boolean, level: "smt-proved" | "static-ir-proved" = "smt-proved"): Promise<void> => {
  const report = await check(body)
  expect({ body, ok: report.ok, findings: report.findings.length }).toEqual({ body, ok: safe, findings: safe ? 0 : 1 })
  if (safe) expect(report.proofLevel).toBe(level)
}

describe("regular expression guards use the parsed pattern", () => {
  // Each pattern is replayed in the JavaScript engine, so the verdict and the runtime cannot disagree.
  const tests: readonly (readonly [string, RegExp])[] = [
    ["a class escape is not a letter", /^\D+$/],
    ["an anchor belongs to one alternative", /^x|e$/],
    ["an anchor belongs to each alternative", /^x$|^e$/],
    ["a negated class", /^[^_cp]+$/],
    ["a negated class that accepts a dangerous key", /^[^_]+$/],
    ["a bounded repeat", /^[a-z]{1,8}$/],
    ["a bounded repeat that reaches a dangerous key", /^[a-z]{1,9}$/],
    ["an escaped bracket in a class", /^[\]a-b]+$/],
    ["a case-insensitive class", /^user_[A-Z]+$/i],
    ["a case-insensitive class that accepts a dangerous key", /^[A-Z]+$/i],
    ["a dot", /^id.+$/],
    ["a Unicode pattern", /^[a-b]+$/u],
    ["nested groups", /^(?:id(?:-|_))[a-z]+$/],
    ["a named group", /^(?<kind>id)-[a-z]+$/],
  ]
  for (const [name, pattern] of tests)
    test(name, async () => {
      const safe = !DANGEROUS.some((key) => pattern.test(key))
      await expectGuard(`if (!${pattern}.test(key)) return\nobj[key] = v`, safe)
    })

  test("gives no credit to a construct without an exact lowering", async () => {
    for (const pattern of ["/^(?!x)id$/", "/^(id)\\1$/", "/^\\bid$/", "/^id$/m", "/^id$/y", "/^[^a]id$/u"])
      await expectGuard(`if (!${pattern}.test(key)) return\nobj[key] = v`, false)
  })

  test("a negated guard keeps the exact language", async () => {
    await expectGuard(`if (/^(?:__proto__|constructor|prototype)$/.test(key)) return\nobj[key] = v`, true)
    await expectGuard(`if (/^__proto__|^constructor$|type$/.test(key)) return\nobj[key] = v`, true)
    await expectGuard(`if (/^(?:__proto__|constructor)$/.test(key)) return\nobj[key] = v`, false)
  })
})

describe("replacement guards", () => {
  const replaced = (call: string, safe: boolean) => expectGuard(`const safe = key.${call}\nobj[safe] = v`, safe)

  test("removal of a parsed class", async () => {
    await replaced(`replace(/[^a-b]/g, "")`, true)
    await replaced(`replace(/[^a-b]+/g, "")`, true)
    await replaced(`replace(/[_cp]/g, "")`, true)
    await replaced(`replace(/[^\\]a-b]/g, "")`, true)
  })

  test("a sticky, single or lazy replacement does not remove every character", async () => {
    await replaced(`replace(/[^a-b]/gy, "")`, false)
    await replaced(`replace(/[^a-b]/, "")`, false)
    await replaced(`replace(/[^a-b]*?/g, "")`, false)
  })

  test("text around a removed string can join to the same string", async () => {
    expect("__pro__proto__to__".replaceAll("__proto__", "")).toBe("__proto__")
    const guards = `if (key.startsWith("c") || key.startsWith("p")) return\n`
    await expectGuard(`${guards}const safe = key.replaceAll("__proto__", "")\nif (safe === "constructor" || safe === "prototype") return\nobj[safe] = v`, false)
    await expectGuard(`const safe = key.replaceAll("_", "")\nif (safe === "constructor" || safe === "prototype") return\nobj[safe] = v`, true)
    await expectGuard(`const safe = key.replaceAll("__proto__", "-")\nif (safe === "constructor" || safe === "prototype") return\nobj[safe] = v`, true)
  })
})

describe("capture groups of exec", () => {
  const captured = (pattern: RegExp, group: number, safe: boolean) =>
    expectGuard(
      `const m = ${pattern}.exec(key)\nif (!m) return\nif (m[${group}] === "constructor" || m[${group}] === "prototype") return\nobj[m[${group}]] = v`,
      safe,
      "static-ir-proved"
    )

  test("every alternative of the group counts", async () => {
    expect(/^(a|__proto__)$/.exec("__proto__")?.[1]).toBe("__proto__")
    await captured(/^(a|__proto__)$/, 1, false)
    await captured(/^(a|b)$/, 1, true)
  })

  test("a lookahead is not a capture group", async () => {
    await captured(/^(?=.)([a-z]+)(.*)$/, 2, false)
    await captured(/^(?=.)([a-z]+)(.*)$/, 1, true)
  })
})

import { expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { exactIntegerText } from "../src/frameworks/web/js/exact-integer"
import { arithmetic, compare, constant, negate, printNumber } from "../src/frameworks/web/js/numeric"
import { endOffsets, parseGrammar } from "../src/frameworks/web/js/regex-grammar"

const numbers = [-Infinity, -Number.MAX_VALUE, -Number.MIN_VALUE, -1.5, -0, 0, Number.MIN_VALUE, 0.5, Number.MAX_SAFE_INTEGER, Number.MAX_VALUE, Infinity, NaN]

test("replays IEEE-754 arithmetic, guards and exact integer projections in the native engine", () => {
  for (const a of numbers)
    for (const b of numbers) {
      const x = constant<number>(a),
        y = constant<number>(b)
      const actual = [
        arithmetic("+", x, y).literal,
        arithmetic("-", x, y).literal,
        arithmetic("*", x, y).literal,
        arithmetic("/", x, y).literal,
        arithmetic("%", x, y).literal,
        negate(x).literal,
      ]
      expect(actual.map((v) => printNumber(v!))).toEqual([a + b, a - b, a * b, a / b, a % b, -a].map(printNumber))
      expect([compare("<", x, y).literal, compare("<=", x, y).literal, compare("==", x, y).literal]).toEqual([a < b, a <= b, a === b])
    }
  const samples = ["9007199254740993", "0x20000000000001", " 9007199254740993e+1 ", "9007199254740993.00", "-09007199254740993"]
  for (const text of samples) expect(Number(exactIntegerText(text, "Number"))).toBe(Number(text))
  expect(exactIntegerText("9007199254740993ms", "parseInt", 10)).toBe(9007199254740993n)
  expect(exactIntegerText("ffapprox", "parseInt", 16)).toBe(4090n)
})

test("agrees with sticky native match endpoints in UTF-16 and code-point modes", () => {
  const patterns = [
    ["(?:a|b)+?b", ""],
    ["(?:[^b]a?)*b", ""],
    ["^a+?", "m"],
    ["(?:[A-Z]|😀)+", "u"],
    ["(?:s|k)+", "iu"],
    ["\\p{Letter}+", "u"],
    ["\\bword\\b", ""],
  ] as const
  const texts = ["", "a", "ba", "abb", "aaaab", "a\nb", "A😀B", "Kſ", "word?", "αé"]
  for (const [pattern, flags] of patterns) {
    const grammar = parseGrammar(pattern, flags)
    if (typeof grammar === "string") throw new Error(grammar)
    const native = new RegExp(pattern, `${flags}y`)
    for (const text of texts) {
      const table = endOffsets(grammar, text)
      for (let i = 0; i <= text.length; i++) {
        native.lastIndex = i
        const match = native.exec(text)
        if (match !== null && match.index !== i && grammar.unicode) continue
        expect({ pattern, text, i, end: table[i] }).toEqual({ pattern, text, i, end: match === null ? -1 : native.lastIndex })
      }
    }
  }
})

test("native using unwinds LIFO and preserves each suppressed throw", async () => {
  const log: string[] = []
  const run = async (): Promise<void> => {
    using _first = {
      [Symbol.dispose]() {
        log.push("first")
        throw "first-error"
      },
    }
    await using _second = {
      async [Symbol.asyncDispose]() {
        await Promise.resolve()
        log.push("second")
        throw "second-error"
      },
    }
    throw "body-error"
  }
  let error: unknown
  try {
    await run()
  } catch (cause) {
    error = cause
  }
  expect(log).toEqual(["second", "first"])
  expect(error).toMatchObject({ name: "SuppressedError", error: "first-error", suppressed: { name: "SuppressedError", error: "second-error", suppressed: "body-error" } })
})

test("JavaScriptCore and V8 both parse a standard explicit offset", () => {
  const standard = "2026-11-04T10:30:00.000Z"
  const inputSet = [standard, "2026-11-04 10:30", "Jan 5 2020"]
  const tool = spawnSync("node", ["-e", `const values=${JSON.stringify(inputSet)};process.stdout.write(JSON.stringify(values.map(v=>String(Date.parse(v)))));`], {
    encoding: "utf8",
    env: { ...process.env, TZ: "UTC" },
    timeout: 2000,
  })
  expect(tool.status).toBe(0)
  expect(JSON.parse(tool.stdout)[0]).toBe(String(Date.parse(standard)))
  expect(Date.parse(standard)).toBe(Date.UTC(2026, 10, 4, 10, 30))
})

import { describe, expect, test } from "bun:test"
import { findCustomParsers } from "../scripts/check-custom-parsers"

const check = (code: string, allowed: Parameters<typeof findCustomParsers>[1] = []) => findCustomParsers([{ path: "src/a.ts", code }], allowed)
const places = async (code: string) => (await check(code)).findings.map(({ name, line }) => `${name}:${line}`)

const PARSERS: Readonly<Record<string, string>> = {
  "index loop": `export const scan = (text: string) => {\n  for (let i = 0; i < text.length; i += 1) {\n    if (text[i] === "(") return i\n  }\n}`,
  "character method": `export function scan(text: string) {\n  let i = 0\n  while (i < text.length) {\n    if (text.charCodeAt(i++) === 40) return i\n  }\n}`,
  "derived string": `export const scan = (input: string) => {\n  const text = input.trim().slice(1)\n  let i = 0\n  do { if (text[i] === ")") break } while (i++ < 9)\n}`,
  "cursor helper": `export const step = (text: string, at: number) => {\n  return text[at] === "\\\\" ? at + 2 : at + 1\n}`,
  "character iteration": `export const depth = (text: string) => {\n  let n = 0\n  for (const ch of text) if (ch === "{") n += 1\n  return n\n}`,
  "delimiter search": `export const tags = (text: string) => {\n  let at = 0\n  while (at >= 0) at = text.indexOf("<", at + 1)\n}`,
  "shrinking text": `export const parts = (text: string) => {\n  let rest = text\n  while (rest) rest = rest.slice(rest.indexOf(",") + 1)\n}`,
  "expression in a loop condition": `export const read = (text: string) => {\n  const token = /\\w+/g\n  let match\n  while ((match = token.exec(text)) !== null) console.log(match)\n}`,
  "expression in a loop body": `export const read = (text: string) => {\n  const token = /\\w+/y\n  let match = token.exec(text)\n  while (match) { match = token.exec(text) }\n}`,
  "global match": `export const read = (text: string) => {\n  return [...text.matchAll(/(\\w+)=(\\w+)/g)]\n}`,
}

describe("custom parser check", () => {
  for (const [name, code] of Object.entries(PARSERS))
    test(`finds: ${name}`, async () => {
      const { findings } = await check(code)
      expect(findings).toHaveLength(1)
      expect(findings[0]).toMatchObject({ file: "src/a.ts", name: /(?:const|function) (\w+)/.exec(code)![1]! })
      expect(findings[0]!.line).toBeGreaterThan(1)
    })

  test("accepts arrays, one test and a split", async () => {
    expect(
      await places(`
export const sum = (items: readonly string[]) => { let all = ""; for (let i = 0; i < items.length; i += 1) all += items[i]; return all }
export const visit = (items: readonly string[]) => { for (const item of items) if (item === "x") return true }
export const rows = (text: string) => text.split(",").map((part) => part.trim())
export const isName = (text: string) => /^[a-z]+$/.test(text)
export const first = (text: string) => text[0] === "-" || text.charAt(1) === "-"
export const many = (items: readonly string[]) => { for (const item of items) { const match = /^a(.)$/.exec(item); if (match) return match[1] } }
export const at = (items: readonly string[]) => { let i = 0; while (i < 9) i = items.indexOf("x", i + 1) }
`)
    ).toEqual([])
  })

  test("an allow-list entry covers its declaration only, and an old entry is an error", async () => {
    const code = `${PARSERS["index loop"]}\n${PARSERS["global match"]}`
    const entry = { file: "src/a.ts", name: "scan", reason: "test" }
    const old = { file: "src/a.ts", name: "gone", reason: "test" }
    const { findings, stale } = await check(code, [entry, old])
    expect(findings.map(({ name }) => name)).toEqual(["read"])
    expect(stale).toEqual([old])
  })
})

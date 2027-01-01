import { describe, expect, test } from "bun:test"
import { buildNextjsBatchModule } from "../src/frameworks/nextjs/compose"
import { extractNextjsObligations } from "../src/frameworks/nextjs/extract"
import { nextjsFrameworkPlugin } from "../src/frameworks/nextjs/plugin"
import * as ts from "../src/lang/ts"

const SIGNAL = "nextjs/redirect-swallowed"
const file = "app/toy.ts"
const source = [
  'import { redirect as go, unstable_rethrow as forward } from "next/navigation"',
  'import * as navigation from "next/navigation"',
  'function localRedirect() { return "ordinary" }',
  'export function ignored() { try { localRedirect() } catch { return "fallback" } }',
  'export function empty() { try { go("/toy") } catch {} }',
  'export function nested() { try { try { go("/toy") } catch (signal) { throw signal } } catch { return "fallback" } }',
  'export function replacement() { try { go("/toy") } catch { throw new Error("replacement") } }',
  'export function overriding() { try { go("/toy") } finally { return "fallback" } }',
  'export function clean(flag: boolean) { try { if (flag) go("/toy") } catch (signal) { const keep = signal; if (!flag) return "never"; throw keep } }',
  "export function rethrow() { try { navigation.notFound() } catch (signal) { forward(signal) } finally {} }",
  'export function deferred() { queueMicrotask(() => { go("/toy") }) }',
  'export function callback() { try { [1].forEach(() => { go("/toy") }) } catch { return "fallback" } }',
  'function helper() { go("/toy") }',
  'export function inherited() { try { helper() } catch { return "fallback" } }',
].join("\n")

describe("Next.js signal delivery", () => {
  test("keeps exception identity, obeys finally, and checks the registered continuation", async () => {
    const out = await nextjsFrameworkPlugin.verify({
      codeFiles: [{ path: file, code: source }],
      tsxFiles: [],
      allProjectPaths: [file],
      bayleafBackend: "native",
      timeoutMs: 15_000,
    })
    const findings = out.findings.filter((f) => f.code === SIGNAL)
    expect(findings.filter((f) => f.severity === "error").map((f) => f.location)).toEqual([5, 6, 7, 8, 12, 13].map((line) => `${file}:${line}`))
    expect(findings.filter((f) => f.severity === "error").every((f) => f.level === "smt-proved" && f.counterexample?.includes("raises its exception"))).toBe(true)
    expect(findings.filter((f) => f.severity === "inconclusive").map((f) => f.location)).toEqual([`${file}:11`])
    expect(out.proved.filter((p) => p.ruleId === SIGNAL).map((p) => [p.subject, p.line, p.level])).toEqual([
      ["redirect", 9, "smt-proved"],
      ["notFound", 10, "smt-proved"],
    ])
    const dafny = buildNextjsBatchModule("SourceSignals", await extractNextjsObligations(ts, undefined, file, source))
    expect(dafny).toContain("StepSourceSignal(sig, RaisedSourceSignal")
    expect(dafny).toContain("assert SourceSignalPreserved")
    expect(dafny).toContain("FinishSourceThrow")
    expect(dafny).toContain("FinishSourceNormally")

    const token = new Error("toy redirect")
    const throwNext = (): never => {
      throw token
    }
    const propagate = (error: unknown): void => {
      if (error === token) throw error
    }
    const body = source.split("\n").slice(2).join("\n").replaceAll("export function", "function").replace("flag: boolean", "flag")
    const load = new Function("go", "forward", "navigation", `${body}\nreturn { empty, nested, overriding, clean, rethrow, callback }`)
    const toy = load(throwNext, propagate, { notFound: throwNext }) as {
      empty(): unknown
      nested(): unknown
      overriding(): unknown
      clean(flag: boolean): void
      rethrow(): void
      callback(): unknown
    }
    expect([toy.empty(), toy.nested(), toy.overriding(), toy.callback()]).toEqual([undefined, "fallback", "fallback", "fallback"])
    expect(() => toy.clean(true)).toThrow(token)
    expect(() => toy.rethrow()).toThrow(token)
  }, 25_000)

  test("reports an interrupted engine as incomplete without a proof", async () => {
    const code = 'import { redirect } from "next/navigation"\nexport function deliver() { redirect("/toy") }'
    const result = await nextjsFrameworkPlugin.verify({
      codeFiles: [{ path: file, code }],
      tsxFiles: [],
      allProjectPaths: [file],
      bayleafBackend: "native",
      signal: AbortSignal.abort("cancel verification"),
    })
    expect(result.proved).toEqual([])
    expect(result.findings.map((f) => [f.code, f.severity, f.level])).toEqual([[SIGNAL, "inconclusive", undefined]])
  }, 15_000)
  test("follows a re-export and an awaited promise callback to the route boundary", async () => {
    const barrel = "app/nav.ts"
    const code = [
      'import { detour } from "./nav"',
      'export async function suppressed() { try { await Promise.resolve(1).then(() => detour("/toy")) } catch { return "fallback" } }',
      'export async function propagated() { return Promise.resolve(1).then(() => detour("/toy")) }',
    ].join("\n")
    const result = await nextjsFrameworkPlugin.verify({
      codeFiles: [
        { path: barrel, code: 'export { redirect as detour } from "next/navigation"' },
        { path: file, code },
      ],
      tsxFiles: [],
      allProjectPaths: [barrel, file],
      onlyFiles: new Set([file]),
      bayleafBackend: "native",
      timeoutMs: 15_000,
    })
    expect(result.findings.map((f) => [f.code, f.location, f.level])).toEqual([[SIGNAL, `${file}:2`, "smt-proved"]])
    expect(result.proved.map((p) => [p.ruleId, p.line, p.level])).toEqual([[SIGNAL, 3, "smt-proved"]])
  }, 25_000)
})

import { afterAll, afterEach, describe, expect, test } from "bun:test"
import { mkdtempSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { runPlugin } from "../src/authoring"
import { verifyHeaderPolicies, type HeaderFinding } from "../src/check/headers"
import { metaPolicy } from "../src/check/headers/csp"
import { verifyI18nCatalogs } from "../src/check/i18n"
import { compileSharedDfas, dfaAccepts } from "../src/check/postmessage/dfa"
import { makeNfaBuilder, parseRegexInto } from "../src/check/postmessage/regex-nfa"
import { formatRoute, parseRoute, verifyRouteTable } from "../src/check/routing"
import { extractFileSystemRoutes } from "../src/extract/routes"
import { verifyExpoNavigationWithBayleaf } from "../src/frameworks/expo/compose"
import { expoFrameworkPlugin } from "../src/frameworks/expo/plugin"
import { navigationRule } from "../src/frameworks/expo/proof"
import { parseCsp } from "../src/frameworks/web/policy/csp"
import { securityStrictPlugin } from "../src/plugins/security-strict"
import { decodeReplayToken, encodeReplayToken } from "../src/testing/replay-token"
import { auditBuiltBundle } from "../src/verify/bundle"
import { createVcCache } from "../src/verify/cache"
import { lowerPattern } from "../src/verify/deep/systems/schema-pattern"
import { checkCspTrustedTypes } from "../src/verify/sanitizer/csp"

describe("origin guard patterns", () => {
  const reason = (pattern: string): string | undefined => {
    const parsed = parseRegexInto(makeNfaBuilder(), pattern)
    return parsed.ok ? undefined : parsed.reason
  }

  test("accepted patterns agree with RegExp", () => {
    const inputs = ["", "a", "ab", "aab", "aaaa", "b", "x1", "-", "a-b", "{", "abab"]
    for (const pattern of ["^a{2,}$", "^(?<host>a|b)+$", "^[a-]$", "a|^b$", "^(?:ab){0,2}$", "^a{$|^{$", "[^]", "^[]$", "^\\w-\\w$", ""]) {
      const compiled = compileSharedDfas([{ kind: "regex", pattern }])
      if (!compiled.ok) throw new Error(compiled.reason)
      for (const input of inputs) expect([pattern, input, dfaAccepts(compiled.dfas[0]!, input)]).toEqual([pattern, input, new RegExp(pattern).test(input)])
    }
  })

  test("names the construct that has no regular lowering", () => {
    expect(reason("^(?=a)a$")).toContain("lookahead assertion (?=a)")
    expect(reason("^(a)\\1$")).toContain("Backreference \\1")
    expect(reason("\\bword")).toContain("word assertion \\b")
    expect(reason("^(?:^a)$")).toContain("mid-pattern anchor ^")
    expect(reason("^a{1,90}$")).toContain("large quantifier a{1,90}")
    expect(reason("^\\q$")).toContain("escape \\q")
    expect(reason("^(a$")).toContain("Unterminated group")
    expect(reason("^((((a{12}){12}){12}){12}){12}$")).toContain("states")
  })
})

describe("HTML pattern attribute", () => {
  test("lowers valid patterns and names unsupported ones", () => {
    expect(lowerPattern("^[a-z]+$")).toEqual(lowerPattern("[a-z]+"))
    expect(lowerPattern("^a|b$")).toEqual(lowerPattern("a|b"))
    expect(lowerPattern("a{2,}")).toHaveProperty("regex")
    expect(lowerPattern("(?=a)b")).toEqual({ unsupported: "Assertion (?=a)" })
    expect(lowerPattern("\\p{L}")).toEqual({ unsupported: "character set \\p{L}" })
  })

  test("a pattern that browsers ignore gives no constraint", () => {
    // `v` flag syntax: a literal hyphen in a class needs an escape.
    expect(lowerPattern("[\\w.-]+")).toMatchObject({ unsupported: expect.stringContaining("Invalid") })
    expect(lowerPattern("[\\w.\\-]+")).toHaveProperty("regex")
  })
})

describe("ICU catalog messages", () => {
  const check = (en: string, de: string) => verifyI18nCatalogs({ sourceLocale: "en", catalogs: { en: { m: en }, de: { m: de } } })
  const only = (message: string) => verifyI18nCatalogs({ sourceLocale: "en", catalogs: { en: { m: message } } }).findings[0]

  test("compares exact plural keys, offset and nested selectors", () => {
    const source = "{n, plural, offset:1 =0 {none} =1 {{who}} one {{who} and # other} other {{g, select, a {{who}} other {{who}}} and # others}}"
    expect(check(source, source.replace("none", "keiner")).findings).toEqual([])
    expect(check(source, source.replace("=1 {{who}}", "=1 {jemand}")).findings[0]).toMatchObject({ code: "placeholder-mismatch" })
    expect(check(source, source.replace("offset:1", "offset:2")).findings[0]).toMatchObject({ code: "placeholder-mismatch" })
    expect(only("{n, plural, =1 {a} =01 {b} one {c} other {d}}")).toMatchObject({ code: "invalid-message", message: expect.stringContaining('Duplicate "=1" branch') })
    expect(only("{g, select, a {x}}")).toMatchObject({ code: "invalid-message", message: expect.stringContaining('Missing "other" branch') })
  })

  test("apostrophes quote syntax, and an open quotation is inconclusive", () => {
    expect(check("It''s '{name}' {name}", "{name} ist '{name}' ''").findings).toEqual([])
    expect(check("'{name}'", "{name}").findings[0]).toMatchObject({ code: "placeholder-mismatch" })
    expect(only("don't {name}")).toBeUndefined()
    expect(only("don'{name}")).toMatchObject({ code: "incomplete-i18n", severity: "inconclusive" })
  })

  test("reports the UTF-16 offset of a syntax error", () => {
    const message = "é\n😀 {n, plural, one }"
    expect(only(message)).toMatchObject({ code: "invalid-message", severity: "error", message: expect.stringContaining(`at UTF-16 offset ${message.indexOf("one }")}`) })
  })

  test("keeps i18next and dotted names beside ICU branches", () => {
    expect(check("{{user.name}} {{- raw}} {{n, number}}", "{{- raw}} {{n, number}} {{user.name}}").findings).toEqual([])
    expect(check("{{user.name}}", "{{user.mail}}").findings[0]).toMatchObject({ code: "placeholder-mismatch" })
    expect(check("{user.name}", "{user.mail}").findings[0]).toMatchObject({ code: "placeholder-mismatch" })
    expect(check("{{x}} {n, plural, one {{a}} other {{a}}}", "{n, plural, one {{a}} other {{a}}} {{x}}").findings).toEqual([])
    expect(check("{{x}} {n, plural, one {{a}} other {{a}}}", "{{x}} {n, plural, one {{a}} other {a}}").findings[0]).toMatchObject({ code: "placeholder-mismatch" })
    expect(only("{{name}")).toMatchObject({ code: "invalid-message" })
  })

  test("valid ICU outside the model is inconclusive, not an error", () => {
    for (const message of [
      "{n, plural, offset:-1 one {a} other {b}}",
      "{n, plural, =1.5 {x} one {a} other {b}}",
      "{x, custom}",
      "{a, select, other {".repeat(70) + "}}".repeat(70),
    ])
      expect(only(message)).toMatchObject({ code: "incomplete-i18n", severity: "inconclusive" })
  })
})

describe("CSP policies", () => {
  test("the first duplicate directive wins and a comma separates policies", () => {
    const [first, second, ...rest] = parseCsp(["Script-Src 'unsafe-eval'; script-src 'self', trusted-types a b; sandbox\tallow-scripts"], true)
    expect(rest).toEqual([])
    expect(first).toMatchObject({ denyEval: false, trustedNames: undefined })
    expect([...second!.trustedNames!]).toEqual(["a", "b"])
    expect(second!.sandbox).toEqual(["allow-scripts"])
    expect(parseCsp(["script-src 'self', trusted-types a"], true, true)).toEqual([expect.objectContaining({ trustedNames: undefined })])
    expect([...metaPolicy("trusted-types  a\n b ; TRUSTED-TYPES c; sandbox")]).toEqual([
      ["trusted-types", ["a", "b"]],
      ["sandbox", []],
    ])
  })

  test("the bundle audit uses the first duplicate and every policy", () => {
    const messages = (asset: { readonly content: string; readonly headers?: Record<string, string> }) =>
      auditBuiltBundle([{ path: "index.html", ...asset }])
        .issues.filter(({ code }) => code === "weak-csp")
        .map(({ message }) => message)
    const header = (csp: string) => messages({ content: "<p>x</p>", headers: { "Content-Security-Policy": csp } })
    const meta = (csp: string) => messages({ content: `<meta http-equiv="Content-Security-Policy" content="${csp}">` })
    const evalIssue = "CSP script-src permits 'unsafe-eval'."
    const objectIssue = "CSP should set object-src 'none'."
    for (const audit of [header, meta]) {
      expect(audit("script-src 'unsafe-eval'; script-src 'self'")).toContain(evalIssue)
      expect(audit("script-src 'self'; script-src 'unsafe-eval'")).not.toContain(evalIssue)
    }
    expect(header("script-src 'unsafe-eval', script-src 'self'")).not.toContain(evalIssue)
    expect(header("script-src 'unsafe-eval', object-src 'none'")).toContain(evalIssue)
    // A meta element holds one policy, so a comma does not start a second one.
    expect(header("script-src 'self', object-src 'none'")).not.toContain(objectIssue)
    expect(meta("script-src 'self', object-src 'none'")).toContain(objectIssue)
  })

  test("every comma-separated policy restricts Trusted Types names", () => {
    const header = (names: string) => [`require-trusted-types-for 'script'; trusted-types app, trusted-types ${names}`]
    expect(checkCspTrustedTypes(header("app"), ["app"])).toEqual([])
    expect(checkCspTrustedTypes(header("other"), ["app"])).toEqual([expect.objectContaining({ code: "csp-trusted-types-mismatch" })])
  })
})

describe("frame policy of a response", () => {
  const frame = (csp: string, xfo?: string) => {
    const report = verifyHeaderPolicies([
      {
        route: "/me",
        sensitive: true,
        contentType: "json",
        headers: {
          "Content-Security-Policy": csp,
          "X-Frame-Options": xfo,
          "X-Content-Type-Options": "nosniff",
          "Cross-Origin-Resource-Policy": "same-origin",
          "Cross-Origin-Opener-Policy": "same-origin",
        },
      },
    ])
    return { blocked: report.blockedOracles["/me"]!.includes("iframe"), codes: report.findings.map(({ code }) => code) }
  }
  const safe = { blocked: true, codes: [] as HeaderFinding["code"][] }
  const exposed: typeof safe = { blocked: false, codes: ["oracle-iframe-exposed"] }
  const wildcard: typeof safe = { blocked: false, codes: ["csp-unsafe-frame-ancestors", "oracle-iframe-exposed"] }

  test("every comma-separated policy restricts the frame ancestors", () => {
    expect(frame("default-src 'self'; frame-ancestors 'none'")).toEqual(safe)
    expect(frame("default-src 'self', frame-ancestors 'none'")).toEqual(safe)
    expect(frame("frame-ancestors *, Frame-Ancestors 'SELF'")).toEqual(safe)
    expect(frame("frame-ancestors *, default-src 'none'")).toEqual(wildcard)
    expect(frame("frame-ancestors *, frame-ancestors https://partner.example")).toEqual(exposed)
    expect(frame("frame-ancestors *; frame-ancestors 'none'")).toEqual(wildcard)
  })

  test("frame-ancestors overrides X-Frame-Options", () => {
    expect(frame("default-src 'self'", "DENY")).toEqual(safe)
    expect(frame("frame-ancestors https://partner.example", "DENY")).toEqual(exposed)
  })
})

describe("Trusted Types in HTML documents", () => {
  test("a comma in a meta element does not start a second policy", async () => {
    const code = "security/trusted-types"
    const run = async (...contents: string[]) =>
      runPlugin(
        securityStrictPlugin,
        { "index.html": `<html><head>${contents.map((content) => `<meta http-equiv="Content-Security-Policy" content="${content}">`).join("")}</head><body></body></html>` },
        { config: { extends: [], rules: { [code]: "error" } } }
      )
    const required = "require-trusted-types-for 'script'"
    for (const safe of [await run(`default-src 'self'; ${required}`), await run("default-src 'self'", required)]) {
      expect(safe.findings).toEqual([])
      expect(safe.proved).toEqual([expect.objectContaining({ ruleId: code, subject: "index.html", level: "static-ir-proved" })])
    }
    const ignored = await run(`default-src 'self', ${required}`)
    expect(ignored.proved).toEqual([])
    expect(ignored.findings).toEqual([expect.objectContaining({ code, location: "index.html:1", level: "static-ir-proved" })])
  })
})

describe("Expo route catalogue", () => {
  const cacheDir = mkdtempSync(join(tmpdir(), "screenproof-formats-"))
  const cache = createVcCache({ diskDir: cacheDir })
  afterAll(() => rmSync(cacheDir, { recursive: true, force: true }))

  test("an optional segment keeps the path after it", async () => {
    const push = async (route: string) => {
      const result = await verifyExpoNavigationWithBayleaf(
        { name: "optional", knownRoutes: ["/docs/:lang?/guide"], actions: [{ kind: "push", route }] },
        { backend: "native", cache }
      )
      return [result.result.status, result.witness === undefined ? undefined : JSON.parse(result.witness).route]
    }
    expect(await push("/docs/en/guide")).toEqual(["proved", undefined])
    expect(await push("/docs/guide")).toEqual(["proved", undefined])
    expect(await push("/docs/en")).toEqual(["refuted", "/docs/en"])
  }, 60_000)

  test("file names keep their text, and a catch-all needs a segment", async () => {
    const push = async (route: string) => {
      const files: Record<string, string> = {
        "app/_layout.tsx": 'import { Stack } from "expo-router"; export default () => <Stack />',
        "app/c#.tsx": "export default () => null",
        "app/files/[...path].tsx": "export default () => null",
        "src/go.ts": `import { router } from "expo-router"; export const go = () => router.push(${JSON.stringify(route)})`,
      }
      return expoFrameworkPlugin.verify({
        codeFiles: Object.entries(files).map(([path, code]) => ({ path, code })),
        tsxFiles: [],
        allProjectPaths: Object.keys(files),
        project: { rootDir: cacheDir, files: Object.keys(files), readFile: (path) => files[path] },
        enabledRuleIds: new Set([navigationRule]),
        bayleafBackend: "native",
        cache,
      })
    }
    for (const route of ["/c%23", "/files/a/b"]) {
      const safe = await push(route)
      expect([route, safe.findings]).toEqual([route, []])
      expect(safe.proved).toEqual([expect.objectContaining({ ruleId: navigationRule })])
    }
    for (const route of ["/c", "/files"]) {
      const broken = await push(route)
      expect([route, broken.proved]).toEqual([route, []])
      expect(broken.findings).toEqual([expect.objectContaining({ code: navigationRule, severity: "error" })])
    }
  }, 120_000)
})

describe("replay tokens", () => {
  const native = Object.getOwnPropertyDescriptor(Uint8Array, "fromBase64")
  const encode = Object.getOwnPropertyDescriptor(Uint8Array.prototype, "toBase64")
  afterEach(() => {
    if (native) Object.defineProperty(Uint8Array, "fromBase64", native)
    if (encode) Object.defineProperty(Uint8Array.prototype, "toBase64", encode)
  })
  // Written by the v2 encoder.
  const old: readonly (readonly [string, string])[] = [
    ["abc", "sp1_eyJ2IjoxLCJraW5kIjoiZnV6eiIsInNlZWQiOjcsIm1lc3NhZ2VzIjpbImFiYyJdfQ"],
    ["é", "sp1_eyJ2IjoxLCJraW5kIjoiZnV6eiIsInNlZWQiOjcsIm1lc3NhZ2VzIjpbIsOpIl19"],
    ["日本", "sp1_eyJ2IjoxLCJraW5kIjoiZnV6eiIsInNlZWQiOjcsIm1lc3NhZ2VzIjpbIuaXpeacrCJdfQ"],
    ["😀", "sp1_eyJ2IjoxLCJraW5kIjoiZnV6eiIsInNlZWQiOjcsIm1lc3NhZ2VzIjpbIvCfmIAiXX0"],
    ["a>?~ÿ", "sp1_eyJ2IjoxLCJraW5kIjoiZnV6eiIsInNlZWQiOjcsIm1lc3NhZ2VzIjpbImE-P37DvyJdfQ"],
  ]

  for (const fallback of [false, true])
    test(`v2 tokens decode and encode unchanged${fallback ? " with atob and btoa" : ""}`, () => {
      if (fallback) {
        Object.defineProperty(Uint8Array, "fromBase64", { value: undefined, configurable: true })
        Object.defineProperty(Uint8Array.prototype, "toBase64", { value: undefined, configurable: true })
      }
      for (const [text, token] of old) {
        const payload = { v: 1, kind: "fuzz", seed: 7, messages: [text] } as const
        expect(encodeReplayToken(payload)).toBe(token)
        expect(decodeReplayToken(token)).toEqual(payload)
      }
      const large = { v: 1, kind: "race", seed: 1, trace: ["é".repeat(200_000)] } as const
      expect(decodeReplayToken(encodeReplayToken(large))).toEqual(large)
      const body = old[0]![1]
      for (const [bad, message] of [
        [`${body}==`, 'Invalid character "="'],
        [body.replace("J", "+"), 'Invalid character "+"'],
        ["sp1_abcde", "base64url length"],
        [`${body} `, 'Invalid character " "'],
        ["sp1__w", "Invalid UTF-8"],
      ] as const)
        expect(() => decodeReplayToken(bad)).toThrow(message)
    })
})

describe("route segments", () => {
  test("extracted routes carry the segments of their pattern", () => {
    const { routeTable } = extractFileSystemRoutes(["app/(shop)/items/[id]/page.tsx", "app/docs/[...slug]/page.tsx", "app/@modal/about/page.tsx"])
    expect(routeTable.routes.map(({ pattern, segments }) => [pattern, segments])).toEqual([
      ["/about", [{ kind: "static", value: "about", optional: false, sensitive: true }]],
      [
        "/items/:id",
        [
          { kind: "static", value: "items", optional: false, sensitive: true },
          { kind: "param", name: "id", optional: false },
        ],
      ],
      [
        "/docs/*+",
        [
          { kind: "static", value: "docs", optional: false, sensitive: true },
          { kind: "wildcard", required: true },
        ],
      ],
    ])
  })

  test("supplied segments decide the match, and a pattern string still works", () => {
    const literal = { routes: [{ id: "x", pattern: "/:id", segments: [{ kind: "static", value: ":id", optional: false, sensitive: false }] }] } as const
    expect(parseRoute(literal, "/42")).toBeUndefined()
    expect(parseRoute({ routes: [{ id: "x", pattern: "/:id" }] }, "/42")?.params).toEqual({ id: "42" })
  })

  test("an optional segment is present or absent, and the path after it is kept", () => {
    const table = { routes: [{ id: "page", pattern: "/:lang?/docs" }] }
    expect(parseRoute(table, "/en/docs")?.params).toEqual({ lang: "en" })
    expect(parseRoute(table, "/docs")?.params).toEqual({})
    expect(parseRoute(table, "/en")).toBeUndefined()
    expect(formatRoute("/:lang?/docs", {})).toBe("/docs")
    const codes = (...patterns: string[]) => verifyRouteTable({ routes: patterns.map((pattern) => ({ id: pattern, pattern })) }).findings.map(({ code }) => code)
    expect(codes("/:lang?/docs", "/docs")).toEqual(["route-shadowed"])
    expect(codes("/:lang?/docs", "/:lang?/blog")).toEqual([])
    expect(codes("/docs", "/:lang?/docs")).toEqual(["route-ambiguous"])
  })
})

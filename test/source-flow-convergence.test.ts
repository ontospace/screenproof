import { expect, test } from "bun:test"
import { verifyTaintHygiene } from "../src/verify/taint"
import { verifySanitizerDominance } from "../src/verify/sanitizer"
import { checkCspTrustedTypes } from "../src/verify/sanitizer/csp"
import { runPlugin, standardPlugin } from "../src/authoring"
import { corePlugin, securityStrictPlugin } from "../src/plugins"

test("recursive function summaries reach a fixed point after over six visits", async () => {
  const params = Array.from({ length: 15 }, (_, i) => "v" + i)
  const code = `function rotate(${params.join(",")}) {
    if (choose()) return v0;
    return rotate(${[...params.slice(1), params[0]].join(",")})
  }`
  const result = await verifyTaintHygiene([{ path: "rotate.ts", code }])
  expect(result.functionSummaries.find((fn) => fn.name === "rotate")!.paramToReturn.toSorted((a, b) => a - b)).toEqual(params.map((_, i) => i))
  expect(result.obligations).toBe(0)
})

test("source declarations resolve transitively across reverse-ordered modules and unrelated names", async () => {
  const chain = Array.from({ length: 18 }, (_, i) => ({ path: "m" + i + ".ts", code: `import {label as emitted} from "./m${i + 1}";export function label(){return emitted()}` }))
  const page = { path: "page.ts", code: 'import {label} from "./m0"; panel.innerHTML=label()' }
  const other = { path: "other.ts", code: "export function label(){return externalText}" }
  const leaf = { path: "m18.ts", code: 'export function label(){return "News"}' }
  const result = await verifySanitizerDominance([page, ...chain, other, leaf])
  expect(result.obligations).toBe(1)
  expect(result.findings).toEqual([])
  const reversed = await verifySanitizerDominance([leaf, other, ...chain.toReversed(), page])
  expect(reversed.findings).toEqual([])
  const noReturn = await verifySanitizerDominance([{ path: "view.ts", code: "function label(){return label()} panel.innerHTML=label()" }])
  expect(noReturn.findings).toMatchObject([{ severity: "inconclusive", code: "unresolved-return" }])
})

test("the browser plugin and standard plugin lower the same DOM source", async () => {
  const code = "core/sanitizer-safety"
  const config = { extends: [], rules: { [code]: "error" } } as const
  const page = { "page.ts": 'const caption = "Today";label.innerHTML=caption' }
  for (const plugin of [corePlugin, standardPlugin("core")]) {
    const r = await runPlugin(plugin, page, { config })
    expect(r.findings).toEqual([])
    expect(r.proved).toContainEqual(expect.objectContaining({ ruleId: code }))
    const noCandidates = await runPlugin(plugin, { "page.ts": 'const caption = "label.innerHTML=caption"' }, { config })
    expect(noCandidates.proved).toEqual([])
    expect(noCandidates.findings).toEqual([])
  }
})

test("an HTML document policy uses the intersection of the enforced name sets", async () => {
  const req = "require-trusted-types-for 'script'"
  expect(checkCspTrustedTypes([req + "; trusted-types app ui", "trusted-types ui"], ["ui"])).toHaveLength(0)
  expect(checkCspTrustedTypes([req + "; trusted-types app ui", "trusted-types ui"], ["app"])).toMatchObject([{ code: "csp-trusted-types-mismatch" }])
  const code = "security/trusted-types"
  const config = { extends: [], rules: { [code]: "error" } } as const
  const meta = (content: string) => '<meta http-equiv="Content-Security-Policy" content="' + content + '">'
  for (const plugin of [securityStrictPlugin, standardPlugin("security-strict")]) {
    const invoke = async (head: string) => runPlugin(plugin, { "index.html": "<html><head>" + head + "</head><body></body></html>" }, { config })
    const ok = await invoke(meta(req))
    expect(ok.findings).toEqual([])
    expect(ok.proved).toContainEqual(expect.objectContaining({ ruleId: code }))
    const inert = await invoke("<!-- " + meta("default-src 'self'") + " -->")
    expect(inert.findings).toEqual([])
    expect(inert.proved).toEqual([])
  }
})

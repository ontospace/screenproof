// Security verification tests: hydration, sanitizer dominance, oCap confinement, and AgentUIProof (P28, P24, P25, P27).
import { describe, expect, test } from "bun:test"
import { verifyAgentUiSource } from "../src/verify/agent-ui/index"
import { verifyHydration } from "../src/verify/hydration/index"
import { verifyOcapConfinement } from "../src/verify/ocap/index"
import { verifyProtoClobber } from "../src/verify/proto-clobber/index"
import { verifySanitizerDominance } from "../src/verify/sanitizer/index"

describe("P28 hydration Z3 self-composition", () => {
  test("executes Z3 query on SSR-drifting component and proves equality with shared SSR inputs", async () => {
    const bad = await verifyHydration(`
      "use client"
      export const Clock = () => <span>{Date.now()}</span>
    `)
    expect(bad.ok).toBe(false)
    expect(bad.proofLevel).toBe("smt-proved")
    expect(bad.smtQuery).toContain("(set-logic ALL)")
    expect(bad.findings.some((f) => f.code === "hydration-clock-mismatch" && /SSR .+, CSR .+/.test(f.counterexample ?? ""))).toBe(true)

    const pure = await verifyHydration(`
      "use client"
      export const Pure = ({ name }: { name: string }) => <span>{name}</span>
    `)
    expect(pure.ok).toBe(true)
    expect(pure.inconclusive).toEqual([])
    expect(pure.queries.some((q) => q.result === "unsat")).toBe(true)
    expect(pure.proved).toMatchObject([{ subject: "component.tsx:Pure", level: "smt-proved" }])
  })
})

describe("P24a/b sanitizer dominance, anti-mXSS & Trusted Types CSP alignment", () => {
  test("catches DOMPurify.sanitize(x) + extra concat and pass-through Trusted Types policy", async () => {
    const rep = await verifySanitizerDominance(
      [
        {
          path: "render.tsx",
          code: `
            const policy = trustedTypes.createPolicy("bad-html", {
              createHTML: (s: string) => s,
            })
            export const View = ({ x, extra }: { x: string; extra: string }) => {
              const html = DOMPurify.sanitize(x) + extra
              return <div dangerouslySetInnerHTML={{ __html: html }} />
            }
          `,
        },
      ],
      { cspHeaders: ["trusted-types safe-only"] }
    )
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.code === "post-sanitize-concat")).toBe(true)
    expect(rep.findings.some((f) => f.code === "passthrough-trusted-types-policy")).toBe(true)
    expect(rep.findings.some((f) => f.code === "missing-require-trusted-types")).toBe(true)
    expect(rep.findings.some((f) => f.code === "csp-trusted-types-mismatch")).toBe(true)
  })

  test("passes sanitized helper flow, verified custom escaper, and aligned Trusted Types CSP", async () => {
    const rep = await verifySanitizerDominance(
      [
        {
          path: "safe.ts",
          code: `
            const policy = trustedTypes.createPolicy("app-html", {
              createHTML: (s: string) => DOMPurify.sanitize(s),
            })
            const clean = (raw: string) => escapeHtml(raw)
            export const mount = (el: HTMLElement, raw: string) => {
              const html = clean(raw)
              el.innerHTML = html
            }
          `,
        },
      ],
      {
        cspHeaders: ["require-trusted-types-for 'script'; trusted-types app-html"],
        customSanitizers: [
          {
            name: "escapeHtml",
            kind: "escaper",
            rules: [
              { from: "&", to: "&amp;" },
              { from: "<", to: "&lt;" },
              { from: ">", to: "&gt;" },
              { from: '"', to: "&quot;" },
              { from: "'", to: "&#39;" },
            ],
            forbiddenOutputChars: ["<", ">", '"', "'"],
          },
        ],
      }
    )
    expect(rep.ok).toBe(true)
  })
})

describe("P25 transitive whole-module-graph oCap capability confinement", () => {
  test("catches globalThis['fetch'], Reflect.get, barrel re-export, and forbidden imports", async () => {
    const rep = await verifyOcapConfinement(
      [
        { path: "entry.ts", code: `import { run } from "./barrel"; export const main = () => run()` },
        { path: "barrel.ts", code: `export * from "./escape"` },
        {
          path: "escape.ts",
          code: `
            import fs from "node:fs"
            export const run = () => {
              const f = globalThis["fetch"]
              const g = globalThis["f" + "etch"]
              const r = Reflect.get(globalThis, "localStorage")
              return [f, g, r, fs]
            }
          `,
        },
      ],
      "entry.ts",
      { allowed: [] }
    )
    expect(rep.ok).toBe(false)
    expect(rep.reachableModules).toContain("escape.ts")
    expect(rep.findings.some((f) => f.authority === 'globalThis["fetch"]')).toBe(true)
    expect(rep.findings.some((f) => f.authority === 'Reflect.get(globalThis, "localStorage")')).toBe(true)
    expect(rep.findings.some((f) => f.code === "forbidden-module-import" && f.authority === "node:fs")).toBe(true)
    const fetchFinding = rep.findings.find((f) => f.authority === 'globalThis["fetch"]')
    expect(fetchFinding?.importChain).toEqual(["entry.ts", "barrel.ts", "escape.ts"])
  })

  test("passes confined pure module matching capability manifest", async () => {
    const rep = await verifyOcapConfinement(
      [
        { path: "entry.ts", code: `import { add } from "./math"; export const main = () => add(1, 2)` },
        { path: "math.ts", code: `export const add = (a: number, b: number) => a + b` },
      ],
      "entry.ts",
      { allowed: [] }
    )
    expect(rep.ok).toBe(true)
    expect(rep.inconclusive).toBe(false)
  })
})

describe("P27 AgentUIProof extractor", () => {
  test("catches HITL TOCTOU arg mutation, untrusted LLM flow to runShell, and privilege escalation", async () => {
    const rep = await verifyAgentUiSource(
      [
        {
          path: "agent.ts",
          code: `
            export const handle = () => {
              const plan = callLlm("summarize")
              runShell(plan)
              const args = { to: "alice@example.com", amount: 10 }
              requestApproval("transferFunds", args, "n-1")
              args.amount = 9999
              executeTool("transferFunds", args, "n-1")
              escalatePrivilege("admin")
            }
          `,
        },
      ],
      { initialPrivilege: "read-only" }
    )
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.code === "integrity-violation")).toBe(true)
    expect(rep.findings.some((f) => f.code === "mutable-args-escape")).toBe(true)
    expect(rep.findings.some((f) => f.code === "hitl-arg-digest-mismatch")).toBe(true)
    expect(rep.findings.some((f) => f.code === "privilege-escalation")).toBe(true)
  })

  test("passes frozen-args HITL flow with valid citation and explicit userGrantId", async () => {
    const rep = await verifyAgentUiSource(
      [
        {
          path: "agent-safe.ts",
          code: `
            export const handle = () => {
              escalatePrivilege("scoped-write", "grant-42")
              const args = Object.freeze({ to: "alice@example.com", amount: 10 })
              requestApproval("transferFunds", args, "nonce-42")
              executeTool("transferFunds", args, "nonce-42")
            }
          `,
        },
      ],
      {
        initialPrivilege: "read-only",
        sources: [{ id: "policy", content: "Transfers up to $50 are allowed with approval." }],
        claims: [{ claimId: "c1", text: "Allowed limit", citations: [{ sourceId: "policy", quote: "up to $50" }] }],
      }
    )
    expect(rep.ok).toBe(true)
    expect(rep.proofLevel).toBe("model-checked")
  })

  test("regression: proto-clobber allows positive safe-literal equality, >= 0 / ?? -1 indices, and document.pictureInPictureEnabled", async () => {
    const rep = await verifyProtoClobber(
      [
        {
          path: "safe.ts",
          code: `
            export function f(obj: Record<string, string>, part: string, out: string[], at: () => number | undefined) {
              if (part === "dayPeriod") obj[part] = "AM"
              const i = at() ?? -1
              if (i >= 0) out[i] = "ok"
              return document.pictureInPictureEnabled
            }
          `,
        },
      ],
      { skipSmt: true }
    )
    expect(rep.findings).toHaveLength(0)
  })
})

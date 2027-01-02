// Domain checker tests: signals, streaming, edit lenses, and agent HITL.
import { describe, expect, test } from "bun:test"
import { verifySignalGraph } from "../src/check/signals"
import { verifyMonotonicPrefixFrames, verifyPartialSchemaSafety, verifySseAbortFsm } from "../src/check/stream"
import { verifyEditLens, verifyMutationCommutativity } from "../src/check/lenses"
import { computeCanonicalArgsDigest, verifyAgentTrace } from "../src/check/agent"

describe("P29 reactive signal graph checker", () => {
  test("detects diamond glitch witness under push-naive scheduler", async () => {
    const report = await verifySignalGraph({
      scheduler: "push-naive",
      nodes: [
        { id: "x", kind: "source", initialValue: 1 },
        { id: "a", kind: "computed", deps: ["x"], compute: async (v) => Number(v.x) * 2 },
        { id: "b", kind: "computed", deps: ["x"], compute: async (v) => Number(v.x) + 1 },
        { id: "sum", kind: "computed", deps: ["a", "b"], compute: async (v) => Number(v.a) + Number(v.b) },
      ],
      updates: [{ name: "setX", batched: true, writes: [{ signalId: "x", value: 2 }] }],
    })
    expect(report.ok).toBe(false)
    expect(report.diamonds.length).toBe(1)
    const codes = report.findings.map((f) => f.code)
    expect(codes).toContain("diamond-glitch-risk")
    expect(codes).toContain("diamond-glitch-witness")
  })

  test("detects static & dynamic cycles and unbatched cross-invariant violation", async () => {
    const cyc = await verifySignalGraph({
      scheduler: "push-pull-epoch",
      nodes: [
        { id: "a", kind: "computed", deps: ["b"] },
        { id: "b", kind: "computed", deps: ["a"] },
        { id: "c", kind: "computed", deps: [], dynamicDeps: ["d"] },
        { id: "d", kind: "computed", deps: ["c"] },
      ],
    })
    expect(cyc.ok).toBe(false)
    expect(cyc.findings.map((f) => f.code)).toContain("signal-cycle")
    expect(cyc.findings.map((f) => f.code)).toContain("dynamic-signal-cycle")

    const unbatched = await verifySignalGraph({
      scheduler: "push-pull-epoch",
      nodes: [
        { id: "min", kind: "source", initialValue: 0 },
        { id: "max", kind: "source", initialValue: 10 },
      ],
      invariants: [{ id: "range", signals: ["min", "max"], predicate: (v) => Number(v.min) <= Number(v.max) }],
      updates: [
        {
          name: "shiftUp",
          batched: false,
          writes: [
            { signalId: "min", value: 20 },
            { signalId: "max", value: 30 },
          ],
        },
      ],
    })
    expect(unbatched.ok).toBe(false)
    expect(unbatched.findings[0]?.code).toBe("unbatched-invariant-violation")
  })
})

describe("P30a/b streaming UI verifier", () => {
  test("verifies Partial<Schema> crash freedom", () => {
    const schema = {
      kind: "object" as const,
      fields: {
        user: { kind: "object" as const, fields: { name: { kind: "string" as const } } },
        items: { kind: "array" as const, items: { kind: "string" as const } },
      },
    }
    const bad = verifyPartialSchemaSafety(schema, [
      { path: "user.name", operation: "call-method" },
      { path: "items", operation: "iterate" },
    ])
    expect(bad.ok).toBe(false)

    const good = verifyPartialSchemaSafety(schema, [
      { path: "user.name", operation: "call-method", guards: ["user", "user.name"] },
      { path: "items", operation: "iterate", guards: ["items"] },
    ])
    expect(good.ok).toBe(true)
  })

  test("checks SSE AbortSignal recovery FSM and monotonic zero-flicker frames", () => {
    const goodFsm = verifySseAbortFsm({
      initial: "idle",
      maxReconnectAttempts: 5,
      transitions: [
        { from: "idle", to: "connecting", event: "connect" },
        { from: "connecting", to: "open", event: "open" },
        { from: "connecting", to: "aborted", event: "abort", cancelsReader: true },
        { from: "open", to: "streaming", event: "chunk", checksEpoch: true },
        { from: "open", to: "aborted", event: "abort", cancelsReader: true },
        { from: "streaming", to: "streaming", event: "chunk", checksEpoch: true },
        { from: "streaming", to: "aborted", event: "abort", cancelsReader: true },
        { from: "streaming", to: "error", event: "error" },
        { from: "error", to: "reconnecting", event: "reconnect" },
        { from: "reconnecting", to: "aborted", event: "abort", cancelsReader: true, clearsTimer: true },
      ],
    })
    expect(goodFsm.ok).toBe(true)

    const badFsm = verifySseAbortFsm({
      initial: "idle",
      maxReconnectAttempts: 99,
      transitions: [
        { from: "idle", to: "streaming", event: "connect" },
        { from: "aborted", to: "streaming", event: "chunk", checksEpoch: false },
      ],
    })
    expect(badFsm.ok).toBe(false)

    expect(
      verifyMonotonicPrefixFrames([
        { text: "Hel", keys: ["a"] },
        { text: "Hello", keys: ["a", "b"] },
      ]).ok
    ).toBe(true)
    expect(
      verifyMonotonicPrefixFrames([
        { text: "Hello world", keys: ["a", "b"] },
        { text: "Hello there", keys: ["b", "a"] },
      ]).ok
    ).toBe(false)
  })
})

describe("P31 bidirectional edit-lens & offline mutation checker", () => {
  test("passes lawful projection lens and catches broken GetPut/PutGet", () => {
    const good = verifyEditLens(
      {
        name: "userTheme",
        get: (s: { name: string; theme: string }) => s.theme,
        put: (s: { name: string; theme: string }, theme: string) => ({ ...s, theme }),
      },
      [{ name: "Ada", theme: "light" }],
      ["light", "dark"],
      { checkPutPut: true }
    )
    expect(good.ok).toBe(true)

    const broken = verifyEditLens(
      {
        name: "lossyTheme",
        get: (s: { name: string; theme: string }) => s.theme.toUpperCase(),
        put: (s: { name: string; theme: string }, theme: string) => ({ ...s, theme: theme.trim() }),
      },
      [{ name: "Ada", theme: "light" }],
      ["dark"]
    )
    expect(broken.ok).toBe(false)
    const codes = broken.findings.map((f) => f.code)
    expect(codes).toContain("get-put-violation")
    expect(codes).toContain("put-get-violation")
  })

  test("checks offline mutation queue commutativity", () => {
    const ok = verifyMutationCommutativity(
      [
        { id: "incA", apply: (s: { a: number; b: number }) => ({ ...s, a: s.a + 1 }) },
        { id: "incB", apply: (s: { a: number; b: number }) => ({ ...s, b: s.b + 1 }) },
      ],
      [{ a: 0, b: 0 }]
    )
    expect(ok.ok).toBe(true)

    const bad = verifyMutationCommutativity(
      [
        { id: "double", apply: (s: { n: number }) => ({ n: s.n * 2 }) },
        { id: "inc", apply: (s: { n: number }) => ({ n: s.n + 1 }) },
      ],
      [{ n: 3 }]
    )
    expect(bad.ok).toBe(false)
    expect(bad.findings[0]?.code).toBe("non-commutative-mutations")
  })
})

describe("P27 AgentUIProof dual-lattice IFC & HITL checker", () => {
  test("passes valid endorsed, HITL-approved, grounded agent trace", () => {
    const digest = computeCanonicalArgsDigest({ to: "ops@example.com", amount: 50 })
    const sameDigestDiffOrder = computeCanonicalArgsDigest({ amount: 50, to: "ops@example.com" })
    expect(digest).toBe(sameDigestDiffOrder)

    const report = verifyAgentTrace({
      initialPrivilege: "read-only",
      artifacts: [
        { id: "doc1", source: "rag", label: { integrity: "untrusted", confidentiality: "internal" } },
        { id: "userPrompt", source: "user", label: { integrity: "user-approved", confidentiality: "internal" } },
      ],
      flows: [
        {
          fromId: "doc1",
          sinkKind: "dom-html",
          sinkId: "preview",
          requiredIntegrity: "sanitized",
          maxConfidentiality: "internal",
          endorsed: { policy: "html-escape", validator: "escapeHtml" },
        },
        {
          fromId: "userPrompt",
          sinkKind: "exec",
          sinkId: "transferTool",
          requiredIntegrity: "user-approved",
          maxConfidentiality: "confidential",
        },
      ],
      events: [
        { kind: "privilege-change", step: 1, nextPrivilege: "scoped-write", userGrantId: "grant-1" },
        { kind: "hitl-approve", step: 2, actionId: "transfer", canonicalArgsDigest: digest, singleUseNonce: "n-1" },
        { kind: "action-exec", step: 3, actionId: "transfer", canonicalArgsDigest: digest, singleUseNonce: "n-1", privileged: true },
      ],
      sources: [{ id: "src-1", content: "Quarterly revenue reached $4.2M in Q4." }],
      claims: [{ claimId: "c1", text: "Revenue was $4.2M.", citations: [{ sourceId: "src-1", quote: "revenue reached $4.2M" }] }],
    })
    expect(report.ok).toBe(true)
    expect(report.findings).toEqual([])
  })

  test("catches untrusted sink flow, secret leak, HITL TOCTOU mismatch, nonce replay, escalation, and bad citation", () => {
    const approvedDigest = computeCanonicalArgsDigest({ amount: 50 })
    const tamperedDigest = computeCanonicalArgsDigest({ amount: 50000 })

    const report = verifyAgentTrace({
      initialPrivilege: "read-only",
      artifacts: [
        { id: "llmOut", source: "llm", label: { integrity: "untrusted", confidentiality: "public" } },
        { id: "apiKey", source: "system", label: { integrity: "trusted-system", confidentiality: "secret" } },
      ],
      flows: [
        { fromId: "llmOut", sinkKind: "exec", sinkId: "shell", requiredIntegrity: "user-approved", maxConfidentiality: "public" },
        { fromId: "apiKey", sinkKind: "network-egress", sinkId: "webhook", requiredIntegrity: "trusted-system", maxConfidentiality: "public" },
      ],
      events: [
        { kind: "privilege-change", step: 1, nextPrivilege: "admin" },
        { kind: "hitl-approve", step: 2, actionId: "pay", canonicalArgsDigest: approvedDigest, singleUseNonce: "nonce-a" },
        { kind: "action-exec", step: 3, actionId: "pay", canonicalArgsDigest: tamperedDigest, singleUseNonce: "nonce-a", privileged: true },
        { kind: "hitl-approve", step: 4, actionId: "del", canonicalArgsDigest: approvedDigest, singleUseNonce: "nonce-b" },
        { kind: "action-exec", step: 5, actionId: "del", canonicalArgsDigest: approvedDigest, singleUseNonce: "nonce-b", privileged: true },
        { kind: "action-exec", step: 6, actionId: "del", canonicalArgsDigest: approvedDigest, singleUseNonce: "nonce-b", privileged: true },
      ],
      sources: [{ id: "src-1", content: "Actual fact." }],
      claims: [{ claimId: "c1", text: "Hallucinated.", citations: [{ sourceId: "src-1", quote: "fabricated quote" }, { sourceId: "missing" }] }],
    })
    expect(report.ok).toBe(false)
    const codes = report.findings.map((f) => f.code)
    expect(codes).toContain("integrity-violation")
    expect(codes).toContain("confidentiality-violation")
    expect(codes).toContain("privilege-escalation")
    expect(codes).toContain("hitl-arg-digest-mismatch")
    expect(codes).toContain("hitl-nonce-replay")
    expect(codes).toContain("citation-quote-mismatch")
    expect(codes).toContain("citation-unknown-source")
  })
})

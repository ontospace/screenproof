// lemmascript-exempt(test-harness): Vacuity, native Bayleaf verification, and mutation refutation tests for Expo, Effect, and Exact Dafny contract kernels.
import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { resolve } from "node:path"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

interface KernelSpec {
  readonly id: string
  readonly relPath: string
  readonly mutantName: string
  readonly target: string
  readonly replacement: string
}

const SPECS: readonly KernelSpec[] = [
  {
    id: "expo/NavigationLifecycle",
    relPath: "specs/frameworks/expo/NavigationLifecycle.dfy",
    mutantName: "pop-empties-root-stack",
    target: "if |tab.stack| > 1 then",
    replacement: "if |tab.stack| >= 1 then",
  },
  {
    id: "expo/OfflineSync",
    relPath: "specs/frameworks/expo/OfflineSync.dfy",
    mutantName: "retry-rotates-idempotency-key",
    target: "var retried := Mutation(h.id, h.idempotencyKey, h.entityKey, h.value, h.attempts + 1);",
    replacement: "var retried := Mutation(h.id, h.idempotencyKey + 1, h.entityKey, h.value, h.attempts + 1);",
  },
  {
    id: "effect/CommandConcurrency",
    relPath: "specs/frameworks/effect/CommandConcurrency.dfy",
    mutantName: "switch-skips-canceling-prior-flight",
    target: "var canceled := s.canceledIds + FlightIds(s.active);",
    replacement: "var canceled := s.canceledIds;",
  },
  {
    id: "effect/StreamAndQuery",
    relPath: "specs/frameworks/effect/StreamAndQuery.dfy",
    mutantName: "revoked-reconnects-to-connecting",
    target: "case Revoked => s",
    replacement: "case Revoked => if e.Reconnect? then StreamState(Connecting, s.lastSeq, s.chunksReceived) else s",
  },
  {
    id: "exact/UiMachineKernel",
    relPath: "specs/frameworks/exact/UiMachineKernel.dfy",
    mutantName: "stale-succeed-bypasses-reqid-guard",
    target: "if s.phase == Loading && reqId == s.pendingReq && value >= 0 then",
    replacement: "if s.phase == Loading && value >= 0 then",
  },
]

const REPO_ROOT = resolve(import.meta.dir, "..")

const loadSpecSource = (relPath: string): string => readFileSync(resolve(REPO_ROOT, relPath), "utf8")

const applyMutant = (source: string, target: string, replacement: string): string => {
  const occurrences = source.split(target).length - 1
  expect(occurrences).toBe(1)
  return source.replace(target, replacement)
}

describe("Multi-framework Dafny contract kernels (Expo, Effect, Exact)", () => {
  for (const spec of SPECS) {
    test(`${spec.id} passes static Dafny vacuity guard`, () => {
      const source = loadSpecSource(spec.relPath)
      const vacuity = checkDafnyVacuity(source)
      expect(vacuity.vacuous).toBe(false)
      expect(vacuity.reasons).toEqual([])
      expect(vacuity.assertionCount).toBeGreaterThan(0)
    })
  }

  const nativeBayleaf = findBayleafBinary()
  const describeNative = nativeBayleaf !== undefined ? describe : describe.skip

  describeNative("native Bayleaf proofs and negative mutants", () => {
    for (const spec of SPECS) {
      test(`${spec.id} verifies with 0 errors in native Bayleaf`, async () => {
        const source = loadSpecSource(spec.relPath)
        const res = await proveDafnyWithBayleaf(source, {
          fileName: `${spec.id.replaceAll("/", "_")}.dfy`,
          ruleId: `screenproof/framework-spec/${spec.id}`,
          backend: "native",
          bayleafPath: nativeBayleaf,
          timeoutMs: 30_000,
        })
        expect(res.status).toBe("verified")
        expect(res.backendUsed).toBe("native")
        expect(res.assertionCount).toBeGreaterThan(0)
        expect(res.receipt).toBeDefined()
      }, 45_000)

      test(`${spec.id} refutes mutant ${spec.mutantName}`, async () => {
        const source = loadSpecSource(spec.relPath)
        const mutated = applyMutant(source, spec.target, spec.replacement)
        const res = await proveDafnyWithBayleaf(mutated, {
          fileName: `${spec.id.replaceAll("/", "_")}_${spec.mutantName}.dfy`,
          ruleId: `screenproof/framework-spec/${spec.id}/mutant/${spec.mutantName}`,
          backend: "native",
          bayleafPath: nativeBayleaf,
          timeoutMs: 30_000,
        })
        expect(res.status).toBe("sat")
        expect(res.backendUsed).toBe("native")
        expect(res.receipt).toBeUndefined()
      }, 45_000)
    }
  })
})

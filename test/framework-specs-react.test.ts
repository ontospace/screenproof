import { describe, expect, test } from "bun:test"
import { readFileSync } from "node:fs"
import { join } from "node:path"
import { findBayleafBinary, proveDafnyWithBayleaf } from "../src/verify/bayleaf"
import { checkDafnyVacuity } from "../src/verify/vacuity"

const SPEC_DIR = join(import.meta.dir, "..", "specs", "frameworks", "react")

interface SpecCase {
  readonly file: string
  readonly ruleId: string
  readonly mutantName: string
  readonly mutate: (src: string) => string
}

const replaceOnce = (src: string, target: string, replacement: string): string => {
  expect(src.includes(target)).toBe(true)
  return src.replace(target, replacement)
}

const SPECS: readonly SpecCase[] = [
  {
    file: "UpdateQueue.dfy",
    ruleId: "react/update-queue",
    mutantName: "uses JS === instead of Object.is for bailout (conflating +0 and -0)",
    mutate: (src) =>
      replaceOnce(
        src,
        "predicate ShouldBailout(prev: Value, next: Value)\n  {\n    ObjectIs(prev, next)\n  }",
        "predicate ShouldBailout(prev: Value, next: Value)\n  {\n    JsStrictEq(prev, next)\n  }"
      ),
  },
  {
    file: "RenderCommit.dfy",
    ruleId: "react/render-commit",
    mutantName: "runs LayoutSetup before LayoutCleanup",
    mutate: (src) =>
      replaceOnce(
        src,
        "    + MakeEntries(cid, LayoutCleanup, layoutClean, if gen > 0 then gen - 1 else 0)\n    + MakeEntries(cid, LayoutSetup, layoutSetup, gen)",
        "    + MakeEntries(cid, LayoutSetup, layoutSetup, gen)\n    + MakeEntries(cid, LayoutCleanup, layoutClean, if gen > 0 then gen - 1 else 0)"
      ),
  },
  {
    file: "ExternalStore.dfy",
    ruleId: "react/external-store",
    mutantName: "commits external store reads without tear consistency check",
    mutate: (src) => replaceOnce(src, "if ReadsCoherent(rs, s) then Committed(rs)", "if true then Committed(rs)"),
  },
  {
    file: "TransitionsSuspense.dfy",
    ruleId: "react/transitions-suspense",
    mutantName: "reveals Suspense boundary without checking all children ready",
    mutate: (src) => replaceOnce(src, "if AllReadyAt(children, targetGen) then Revealed(targetGen)", "if true then Revealed(targetGen)"),
  },
  {
    file: "ReconcileHydration.dfy",
    ruleId: "react/reconcile-hydration",
    mutantName: "marks functions serializable across the RSC Flight wire boundary",
    mutate: (src) => replaceOnce(src, "case WFunction(_) => false", "case WFunction(_) => true"),
  },
]

const hasNativeBayleaf = findBayleafBinary() !== undefined

describe("React 18/19 Bayleaf Dafny kernel specs", () => {
  for (const spec of SPECS) {
    test(`${spec.file} passes static vacuity checks with real obligations`, () => {
      const src = readFileSync(join(SPEC_DIR, spec.file), "utf8")
      const report = checkDafnyVacuity(src)
      expect(report.reasons).toEqual([])
      expect(report.vacuous).toBe(false)
      expect(report.assertionCount).toBeGreaterThan(0)
      expect(src).not.toMatch(/\bassume\b/)
      expect(src).not.toMatch(/\{\s*:axiom\b/)
    })
  }

  describe.skipIf(!hasNativeBayleaf)("native bayleaf proofs and negative mutants", () => {
    for (const spec of SPECS) {
      test(`${spec.file} verifies cleanly with native bayleaf`, async () => {
        const src = readFileSync(join(SPEC_DIR, spec.file), "utf8")
        const res = await proveDafnyWithBayleaf(src, {
          fileName: spec.file,
          ruleId: spec.ruleId,
          backend: "native",
          timeoutMs: 15_000,
        })
        expect(res.backendUsed).toBe("native")
        expect(res.status).toBe("verified")
        expect(res.assertionCount).toBeGreaterThan(0)
        expect(res.receipt).toBeDefined()
        expect(res.receipt?.engine).toBe("bayleaf")
      }, 30_000)

      test(`${spec.file} negative mutant is refuted (${spec.mutantName})`, async () => {
        const src = readFileSync(join(SPEC_DIR, spec.file), "utf8")
        const mutated = spec.mutate(src)
        expect(mutated).not.toBe(src)
        const vacuity = checkDafnyVacuity(mutated)
        expect(vacuity.vacuous).toBe(false)
        const res = await proveDafnyWithBayleaf(mutated, {
          fileName: `mutant-${spec.file}`,
          ruleId: `${spec.ruleId}-mutant`,
          backend: "native",
          timeoutMs: 15_000,
        })
        expect(res.backendUsed).toBe("native")
        expect(res.status).toBe("sat")
      }, 30_000)
    }
  })
})

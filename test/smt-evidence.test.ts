import { describe, expect, it } from "bun:test"
import { copyFileSync, mkdtempSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { verifyEngineReceipt } from "../src/receipt"
import { createVcCache } from "../src/verify/cache"
import { runZ3Smt2 } from "../src/verify/smt"
import { buildSmtPreconditionProbe, checkSmtPreconditionsSatisfiable, checkSmtVacuity } from "../src/verify/vacuity"

const decl = "(set-logic QF_LIA)\n(declare-const x Int)\n"
const negative = decl + "(assert (not (>= x 0)))\n"
const bounded = negative + "(assert (>= x 0))\n(check-sat)"
const concrete = negative + "(assert (= x (- 7)))\n(check-sat)\n(get-model)"

describe("evidence for one SMT verification condition", () => {
  it("distinguishes assumption timeouts, unknowns and unavailable engines from proved feasibility", async () => {
    for (const result of ["timeout", "unknown", "unavailable"] as const) {
      const check = await checkSmtPreconditionsSatisfiable(bounded, async (probe) => {
        expect(probe).toContain("(assert (not (>= x 0)))")
        expect(probe).not.toContain("(assert (>= x 0))")
        return result
      })
      expect(check.inconclusive).toBe(result)
      expect(check.vacuous).toBe(false)
    }
  })

  it("retains negated preconditions and probes an explicitly marked goal out of order", async () => {
    const contradiction = negative + "(assert (> x 0))\n(assert (<= x 5))\n(check-sat)"
    const result = await runZ3Smt2(contradiction)
    expect(result.status).toBe("unknown")
    expect(result.reason).toContain("contradictory preconditions")
    expect(result.receipt).toBeUndefined()
    const explicit = decl + "; @goal\n(assert (>= x 0))\n(assert (not (>= x 0)))\n(check-sat)"
    expect(buildSmtPreconditionProbe(explicit)).toContain("(assert (not (>= x 0)))")
    expect((await runZ3Smt2(explicit)).status).toBe("unsat")
  })

  it("uses actual command spans, including quoted identifiers, escaped quotes and comments", async () => {
    const key = "|rate;(x)|"
    const query = "(set-logic QF_LIA)\n(declare-const " + key + " Int)\n ( assert (> " + key + " 0)) ; (check-sat)\n"
    const solved = await runZ3Smt2(query)
    expect(solved.status).toBe("sat")
    expect(solved.assertionCount).toBe(1)
    const text = '(set-logic QF_S)\n(declare-const s String)\n(assert (= s "x""; (assert false) (check-sat)"))'
    expect(checkSmtVacuity(text)).toEqual({ vacuous: false, assertionCount: 1, reasons: [] })
    expect((await runZ3Smt2(text)).status).toBe("sat")
    for (const suffix of ["\n(check-sat)", "\n(assert (= x 0))", "\n(reset)", "\n; ok\n(get-model)\n(assert (> x 999))"]) {
      const invalid = await runZ3Smt2(bounded + suffix)
      expect(invalid.status).toBe("unknown")
      expect(invalid.receipt).toBeUndefined()
    }
  })

  it("binds SAT evidence to each caller, including in-flight joins and cache hits", async () => {
    const cache = createVcCache()
    const jobs = await Promise.all(["first", "second"].map((ruleId) => runZ3Smt2(concrete, { cache, ruleId })))
    jobs.push(await runZ3Smt2(concrete, { cache, ruleId: "third" }))
    for (const [i, r] of jobs.entries()) {
      expect(r.status).toBe("sat")
      expect(r.receipt?.status).toBe("sat")
      expect(r.model).toContain("7")
      expect(verifyEngineReceipt(r.receipt, ["first", "second", "third"][i]!, ["smt"]).ok).toBe(true)
    }
    expect(jobs[2]?.cached).toBe(true)
    expect(jobs[0]?.receipt).not.toBe(jobs[1]?.receipt)
    const c = new AbortController()
    c.abort()
    const canceled = await runZ3Smt2(concrete, { cache, signal: c.signal })
    expect(canceled.status).toBe("timeout")
    expect(canceled.receipt).toBeUndefined()
    const raw = await runZ3Smt2(bounded, { skipVacuityCheck: true })
    expect(raw.status).toBe("unsat")
    expect(raw.receipt).toBeUndefined()
  })

  it("does not reuse inconclusive, mutable or misfiled disk entries", () => {
    const diskDir = mkdtempSync(join(tmpdir(), "screenproof-status-"))
    try {
      const cache = createVcCache({ diskDir })
      const a = { solverVersionTag: "engine-a", logic: "QF_LIA", timeoutMs: 1000, seed: 2, queryDigest: "vc-a" }
      const b = { ...a, queryDigest: "vc-b" }
      cache.set(a, { status: "unknown" })
      expect(cache.get(a)).toBeUndefined()
      const original = cache.set(a, { status: "unsat", assertionCount: 3 })
      expect(Object.isFrozen(original)).toBe(true)
      copyFileSync(join(diskDir, cache.keyHash(a) + ".json"), join(diskDir, cache.keyHash(b) + ".json"))
      cache.clearMemory()
      expect(cache.get(b)).toBeUndefined()
      expect(cache.get(a)).toEqual(original)
    } finally {
      rmSync(diskDir, { recursive: true, force: true })
    }
  })
})

// lemmascript-exempt(io-adapter): Memoized RuleContext runner with capability-token proof enforcement on both findings and passing claims.
import {
  computeDigest,
  createReceipt,
  mintEngineReceipt,
  verifyEngineReceipt,
  type EngineKind,
  type EngineReceipt,
  type ReceiptClaim,
  type ReceiptFinding,
  type TrustBoundaryItem,
  type VerificationReceipt,
} from "../receipt"
import { stripDafnyComments, stripSmtCommentsAndStrings } from "../verify/vacuity"
import { resolveConfigRules, validateRuleOptions } from "./define"
import { requiresSolverReceipt, shouldExecuteRule } from "./options-rules"
import type { EngineCheckResult, ProjectSnapshot, RuleContext, RuleDiagnostic, ScreenproofConfig, ScreenproofPlugin, ScreenproofRule, SmtCheckOptions } from "./types"

export interface EngineProviders {
  readonly ast?: (relPath: string, source: string) => unknown
  readonly hir?: (relPath: string, source: string) => unknown
  readonly viewIr?: (relPath: string, source: string) => unknown
  readonly smtCheck?: (smt2: string, opts: Required<SmtCheckOptions>) => Promise<Omit<EngineCheckResult, "receipt">>
  readonly bayleafProve?: (dfySource: string, opts: { readonly timeoutMs: number }) => Promise<Omit<EngineCheckResult, "receipt">>
  readonly browser?: RuleContext["browser"]
  readonly solverVersionTag?: string
}

const freezeDeep = <T>(val: T): T => {
  if (typeof val !== "object" || val === null) return val
  if (Object.isFrozen(val)) return val
  return Object.freeze(val)
}

const severityCode = (s: "off" | "warn" | "error"): number => (s === "off" ? 0 : s === "warn" ? 1 : 2)
const proofCode = (level: string): number => (level === "smt-proved" ? 1 : 0)

const allowedEnginesForLevel = (level: string): readonly EngineKind[] => {
  if (level === "smt-proved") return ["bayleaf", "smt"]
  if (level === "interval-proved") return ["interval"]
  if (level === "model-checked") return ["model-checker", "dfa"]
  return ["bayleaf", "smt", "interval", "model-checker", "dfa", "browser"]
}

const enforceProofReceipt = (rule: ScreenproofRule, diag: RuleDiagnostic, trustBoundary: TrustBoundaryItem[]): ReceiptFinding => {
  if (requiresSolverReceipt(proofCode(diag.proofLevel))) {
    const check = verifyEngineReceipt(diag.receipt, rule.id, allowedEnginesForLevel(diag.proofLevel))
    if (!check.ok) {
      trustBoundary.push({
        surface: `${rule.id} (${diag.location})`,
        reason: `Downgraded smt-proved claim: ${check.reason}.`,
        mitigation: "Attach an EngineReceipt minted by ctx.bayleaf or ctx.smt with assertionCount >= 1.",
      })
      return {
        severity: diag.severity === "off" ? "warning" : diag.severity === "warn" ? "warning" : diag.severity,
        code: rule.id,
        location: diag.location,
        message: `${diag.message} [downgraded from smt-proved: ${check.reason}]`,
        level: "static-ir-proved",
        ...(diag.counterexample !== undefined ? { counterexample: diag.counterexample } : {}),
        ...(diag.replayToken !== undefined ? { replayToken: diag.replayToken } : {}),
      }
    }
  }
  return {
    severity: diag.severity === "off" ? "warning" : diag.severity === "warn" ? "warning" : diag.severity,
    code: rule.id,
    location: diag.location,
    message: diag.message,
    level: diag.proofLevel,
    ...(diag.counterexample !== undefined ? { counterexample: diag.counterexample } : {}),
    ...(diag.replayToken !== undefined ? { replayToken: diag.replayToken } : {}),
  }
}

const createContextCache = (project: ProjectSnapshot, providers: EngineProviders, defaultTimeoutMs: number) => {
  const astCache = new Map<string, unknown>()
  const hirCache = new Map<string, unknown>()
  const viewCache = new Map<string, unknown>()
  const memoCache = new Map<string, unknown>()
  const smtCache = new Map<string, Promise<Omit<EngineCheckResult, "receipt">>>()
  const versionTag = providers.solverVersionTag ?? "v1"
  const readCached = (cache: Map<string, unknown>, rel: string, fn: EngineProviders["ast"]): unknown => {
    if (cache.has(rel)) return cache.get(rel)
    const src = project.readFile(rel) ?? ""
    const parsed = freezeDeep(fn ? fn(rel, src) : { file: rel, source: src })
    cache.set(rel, parsed)
    return parsed
  }
  const runSmt = (smt2: string, opts?: SmtCheckOptions): Promise<Omit<EngineCheckResult, "receipt">> => {
    const full: Required<SmtCheckOptions> = {
      logic: opts?.logic ?? "QF_LRA",
      timeoutMs: opts?.timeoutMs ?? defaultTimeoutMs,
      seed: opts?.seed ?? 0,
      solverVersionTag: opts?.solverVersionTag ?? versionTag,
    }
    const key = computeDigest(`${full.logic}|${full.timeoutMs}|${full.seed}|${full.solverVersionTag}|${smt2}`)
    const existing = smtCache.get(key)
    if (existing !== undefined) return existing
    const next = providers.smtCheck ? providers.smtCheck(smt2, full) : Promise.resolve({ status: "unavailable" as const, reason: "solver-unavailable" })
    smtCache.set(key, next)
    return next
  }
  const memo = <T>(key: string, compute: () => T): T => {
    if (memoCache.has(key)) return memoCache.get(key) as T
    const value = compute()
    memoCache.set(key, value)
    return value
  }
  return {
    ast: (r: string) => readCached(astCache, r, providers.ast),
    hir: (r: string) => readCached(hirCache, r, providers.hir),
    viewIr: (r: string) => readCached(viewCache, r, providers.viewIr),
    runSmt,
    memo,
  }
}

interface RuleTracker {
  checkedCount: number
  mintedReceipts: EngineReceipt[]
  solverUnavailable: boolean
}

const buildRuleContext = (
  rule: ScreenproofRule,
  project: ProjectSnapshot,
  config: ScreenproofConfig,
  providers: EngineProviders,
  cache: ReturnType<typeof createContextCache>,
  tracker: RuleTracker
): RuleContext => {
  const timeoutMs = config.engines?.smtTimeoutMs ?? 5000
  const maxStates = config.engines?.maxStates ?? 50_000
  const maxZones = config.engines?.maxZones ?? 10_000
  const browserEngine = config.engines?.browserEngine ?? "off"
  const needSet = new Set(rule.needs)
  const checkNeed = (need: string): void => {
    if (!needSet.has(need as never)) throw new Error(`Rule ${rule.id} used undeclared engine "${need}"`)
  }
  return {
    ruleId: rule.id,
    project,
    engines: { smtTimeoutMs: timeoutMs, maxStates, maxZones, browserEngine },
    ast: (rel) => {
      checkNeed("ast")
      tracker.checkedCount += 1
      return cache.ast(rel)
    },
    hir: (rel) => {
      checkNeed("hir")
      tracker.checkedCount += 1
      return cache.hir(rel)
    },
    viewIr: (rel) => {
      checkNeed("view-ir")
      tracker.checkedCount += 1
      return cache.viewIr(rel)
    },
    smt: {
      check: async (smt2, opts) => {
        checkNeed("smt")
        const res = await cache.runSmt(smt2, opts)
        if (res.status === "unavailable" || res.status === "timeout" || res.status === "unknown") {
          tracker.solverUnavailable = true
        }
        if (res.status === "unsat") {
          const assertionCount = (stripSmtCommentsAndStrings(smt2).match(/\(assert\b/g) ?? []).length
          const receipt = mintEngineReceipt({ ruleId: rule.id, engine: "smt", status: "unsat", queryDigest: computeDigest(smt2), assertionCount })
          tracker.mintedReceipts.push(receipt)
          tracker.checkedCount += 1
          return { ...res, receipt }
        }
        return res
      },
    },
    bayleaf: {
      prove: async (dfy, opts) => {
        checkNeed("bayleaf")
        if (!providers.bayleafProve) {
          tracker.solverUnavailable = true
          return { status: "unavailable", reason: "bayleaf-unavailable" }
        }
        const res = await providers.bayleafProve(dfy, { timeoutMs: opts?.timeoutMs ?? timeoutMs })
        if (res.status === "unavailable" || res.status === "timeout" || res.status === "unknown") {
          tracker.solverUnavailable = true
        }
        if (res.status === "verified" || res.status === "proved") {
          const assertionCount = (stripDafnyComments(dfy).match(/\b(ensures|assert)\b/g) ?? []).length
          const receipt = mintEngineReceipt({ ruleId: rule.id, engine: "bayleaf", status: res.status, queryDigest: computeDigest(dfy), assertionCount })
          tracker.mintedReceipts.push(receipt)
          tracker.checkedCount += 1
          return { ...res, receipt }
        }
        return res
      },
    },
    interval: {
      verify: (label, ok, assertionCount) => {
        checkNeed("interval")
        const receipt = mintEngineReceipt({ ruleId: rule.id, engine: "interval", status: ok ? "verified" : "inconclusive", queryDigest: computeDigest(label), assertionCount })
        tracker.mintedReceipts.push(receipt)
        tracker.checkedCount += 1
        return receipt
      },
    },
    modelChecker: {
      record: (label, assertionCount, status = "verified") => {
        checkNeed("model-checker")
        const receipt = mintEngineReceipt({ ruleId: rule.id, engine: "model-checker", status, queryDigest: computeDigest(label), assertionCount })
        tracker.mintedReceipts.push(receipt)
        tracker.checkedCount += 1
        return receipt
      },
    },
    dfa: {
      record: (label, assertionCount) => {
        checkNeed("dfa")
        const receipt = mintEngineReceipt({ ruleId: rule.id, engine: "dfa", status: "verified", queryDigest: computeDigest(label), assertionCount })
        tracker.mintedReceipts.push(receipt)
        tracker.checkedCount += 1
        return receipt
      },
    },
    memo: cache.memo,
    markChecked: (count = 1) => {
      if (count > 0) tracker.checkedCount += count
    },
    ...(providers.browser !== undefined
      ? {
          browser: {
            engine: providers.browser.engine,
            snapshot: async (url: string) => {
              checkNeed("browser")
              tracker.checkedCount += 1
              return providers.browser!.snapshot(url)
            },
          },
        }
      : {}),
  }
}

const hasValidReceiptForRule = (rule: ScreenproofRule, tracker: RuleTracker): boolean => {
  const allowed = allowedEnginesForLevel(rule.proofLevel)
  return tracker.mintedReceipts.some((r) => verifyEngineReceipt(r, rule.id, allowed).ok)
}

/** Run all active rules in `config` against `project` and return a `VerificationReceipt`. */
export const runRules = async (input: {
  readonly target: string
  readonly project: ProjectSnapshot
  readonly config: ScreenproofConfig
  readonly builtInPlugins: readonly ScreenproofPlugin[]
  readonly providers?: EngineProviders
}): Promise<VerificationReceipt> => {
  const providers = input.providers ?? {}
  const cache = createContextCache(input.project, providers, input.config.engines?.smtTimeoutMs ?? 5000)
  const plans = resolveConfigRules(input.config, input.builtInPlugins)
  const findings: ReceiptFinding[] = []
  const proved: ReceiptClaim[] = []
  const trustBoundary: TrustBoundaryItem[] = []
  for (const plan of plans) {
    if (!shouldExecuteRule(severityCode(plan.severity), plan.rule.appliesTo(input.project))) continue
    const optErrors = validateRuleOptions(plan.rule.optionsSchema, plan.options)
    if (optErrors.length > 0) {
      findings.push({ severity: "error", code: `${plan.rule.id}/invalid-options`, location: "screenproof.config", message: optErrors.join("; ") })
      continue
    }
    const tracker: RuleTracker = { checkedCount: 0, mintedReceipts: [], solverUnavailable: false }
    const ctx = buildRuleContext(plan.rule, input.project, input.config, providers, cache, tracker)
    const diags = await plan.rule.run(ctx, plan.options)
    if (diags.length === 0) {
      const needsSolver = requiresSolverReceipt(proofCode(plan.rule.proofLevel))
      const needsEngineReceipt = needsSolver || plan.rule.proofLevel === "interval-proved" || plan.rule.proofLevel === "model-checked"
      const hasReceipt = hasValidReceiptForRule(plan.rule, tracker)
      if (needsEngineReceipt && !hasReceipt) {
        trustBoundary.push({
          surface: plan.rule.id,
          reason: tracker.solverUnavailable ? "Solver unavailable or inconclusive; not recorded as proved." : `No verified receipt minted for ${plan.rule.proofLevel} rule.`,
          mitigation: "Provide a matching input model or install z3 / @ontoapp/bayleaf so the engine checks at least one assertion.",
        })
      } else if (tracker.mintedReceipts.length > 0 && !hasReceipt) {
        trustBoundary.push({
          surface: plan.rule.id,
          reason: "Engine ran without a passing receipt (inconclusive or assertionCount < 1).",
          mitigation: "Inspect the rule input model or solver availability.",
        })
      } else if (tracker.checkedCount === 0) {
        trustBoundary.push({
          surface: plan.rule.id,
          reason: "Rule inspected 0 targets; not recorded as proved.",
          mitigation: "Provide matching source files/specs or call ctx.markChecked() once targets are inspected.",
        })
      } else {
        const level = plan.rule.proofLevel === "smt-proved" && !hasReceipt ? "static-ir-proved" : plan.rule.proofLevel
        proved.push({ subject: plan.rule.id, property: plan.rule.title, level, detail: plan.rule.trustBoundary })
      }
    } else {
      for (const d of diags) findings.push(enforceProofReceipt(plan.rule, { ...d, severity: d.severity === "error" ? plan.severity : d.severity }, trustBoundary))
    }
  }
  if (input.project.capabilities?.lintPreset !== undefined) {
    trustBoundary.push({
      surface: "Companion lint preset (@ontoapp/screenproof/eslint)",
      reason: input.project.capabilities.lintPreset ? "Configured in repository (not executed inside screenproof check)." : "Not detected in repository.",
      mitigation: "Screenproof works best when paired with @ontoapp/screenproof/eslint in ESLint or Oxlint.",
    })
  }
  return createReceipt({ target: input.target, proved, trustBoundary, findings })
}

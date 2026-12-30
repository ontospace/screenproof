// lemmascript-exempt(io-adapter): Memoized RuleContext runner with capability-token proof enforcement and honest Trust Boundary downgrades.
import {
  computeDigest,
  createReceipt,
  mintEngineReceipt,
  verifyEngineReceipt,
  type EngineKind,
  type ReceiptClaim,
  type ReceiptFinding,
  type TrustBoundaryItem,
  type VerificationReceipt,
} from "../receipt"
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
  if (level === "model-checker" || level === "model-checked") return ["model-checker", "dfa"]
  return ["bayleaf", "smt", "interval", "model-checker", "dfa", "browser"]
}

const enforceProofReceipt = (rule: ScreenproofRule, diag: RuleDiagnostic, trustBoundary: TrustBoundaryItem[]): ReceiptFinding => {
  if (requiresSolverReceipt(proofCode(diag.proofLevel))) {
    const check = verifyEngineReceipt(diag.receipt, rule.id, allowedEnginesForLevel(diag.proofLevel))
    if (!check.ok) {
      trustBoundary.push({
        surface: `${rule.id} (${diag.location})`,
        reason: `Downgraded smt-proved claim: ${check.reason}.`,
        mitigation: "Attach an unforgeable EngineReceipt from ctx.bayleaf or ctx.smt with assertionCount >= 1.",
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
  return {
    ast: (r: string) => readCached(astCache, r, providers.ast),
    hir: (r: string) => readCached(hirCache, r, providers.hir),
    viewIr: (r: string) => readCached(viewCache, r, providers.viewIr),
    runSmt,
  }
}

const buildRuleContext = (
  rule: ScreenproofRule,
  project: ProjectSnapshot,
  config: ScreenproofConfig,
  providers: EngineProviders,
  cache: ReturnType<typeof createContextCache>
): RuleContext => {
  const timeoutMs = config.engines?.z3TimeoutMs ?? 5000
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
    engines: { z3TimeoutMs: timeoutMs, maxStates, maxZones, browserEngine },
    ast: (rel) => {
      checkNeed("ast")
      return cache.ast(rel)
    },
    hir: (rel) => {
      checkNeed("hir")
      return cache.hir(rel)
    },
    viewIr: (rel) => {
      checkNeed("view-ir")
      return cache.viewIr(rel)
    },
    smt: {
      check: async (smt2, opts) => {
        checkNeed("smt")
        const res = await cache.runSmt(smt2, opts)
        if (res.status === "unsat") {
          const assertionCount = (smt2.match(/\(assert\b/g) ?? []).length
          return { ...res, receipt: mintEngineReceipt({ ruleId: rule.id, engine: "smt", status: "unsat", queryDigest: computeDigest(smt2), assertionCount }) }
        }
        return res
      },
    },
    bayleaf: {
      prove: async (dfy, opts) => {
        checkNeed("bayleaf")
        if (!providers.bayleafProve) return { status: "unavailable", reason: "bayleaf-unavailable" }
        const res = await providers.bayleafProve(dfy, { timeoutMs: opts?.timeoutMs ?? timeoutMs })
        if (res.status === "verified" || res.status === "proved") {
          const assertionCount = (dfy.match(/\b(ensures|assert)\b/g) ?? []).length
          return { ...res, receipt: mintEngineReceipt({ ruleId: rule.id, engine: "bayleaf", status: res.status, queryDigest: computeDigest(dfy), assertionCount }) }
        }
        return res
      },
    },
    interval: {
      verify: (label, ok, assertionCount) =>
        mintEngineReceipt({ ruleId: rule.id, engine: "interval", status: ok ? "verified" : "inconclusive", queryDigest: computeDigest(label), assertionCount }),
    },
    modelChecker: {
      record: (label, assertionCount, status = "verified") =>
        mintEngineReceipt({ ruleId: rule.id, engine: "model-checker", status, queryDigest: computeDigest(label), assertionCount }),
    },
    dfa: {
      record: (label, assertionCount) => mintEngineReceipt({ ruleId: rule.id, engine: "dfa", status: "verified", queryDigest: computeDigest(label), assertionCount }),
    },
    ...(providers.browser !== undefined ? { browser: providers.browser } : {}),
  }
}

/** Run all active rules in `config` against `project` and return an honest `VerificationReceipt`. */
export const runRules = async (input: {
  readonly target: string
  readonly project: ProjectSnapshot
  readonly config: ScreenproofConfig
  readonly builtInPlugins: readonly ScreenproofPlugin[]
  readonly providers?: EngineProviders
}): Promise<VerificationReceipt> => {
  const providers = input.providers ?? {}
  const cache = createContextCache(input.project, providers, input.config.engines?.z3TimeoutMs ?? 5000)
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
    const ctx = buildRuleContext(plan.rule, input.project, input.config, providers, cache)
    const diags = await plan.rule.run(ctx, plan.options)
    if (diags.length === 0) {
      proved.push({ subject: plan.rule.id, property: plan.rule.title, level: plan.rule.proofLevel, detail: plan.rule.trustBoundary })
    } else {
      for (const d of diags) findings.push(enforceProofReceipt(plan.rule, { ...d, severity: d.severity === "error" ? plan.severity : d.severity }, trustBoundary))
    }
  }
  if (input.project.hasLintPreset !== undefined) {
    trustBoundary.push({
      surface: "Companion lint preset (@ontoapp/screenproof/eslint)",
      reason: input.project.hasLintPreset ? "Configured in repository (not executed inside screenproof check)." : "Not detected in repository.",
      mitigation: "Run eslint or oxlint with @ontoapp/screenproof/eslint alongside screenproof check.",
    })
  }
  return createReceipt({ target: input.target, proved, trustBoundary, findings })
}

// Memoized RuleContext runner with capability-token proof enforcement on both findings and passing claims.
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
import type { SourceReader } from "../lang/sources"
import { createPluginAstSync, type PluginAstFile } from "../plugins/ast"
import { createAstCache, loadTypeScript, type SharedAstCache, type TsModule } from "../verify/ast-utils"
import { checkDafnyVacuity, checkSmtVacuity } from "../verify/vacuity"
import { allowedEnginesForLevel } from "./analysis-evidence"
import { resolveFindingSeverities } from "./severity"
import { runPlannedAnalyses } from "./analysis-plan"
import type { AnalysisInput } from "./analysis"
import { createOperations } from "./operations"
import { cachePromise, createSourceAccess, filesIn, ruleApplies, trackSources, unreportedGaps, type ReadSource } from "./project-sources"
import { resolveConfigRules, validateRuleOptions } from "./define"
import { requiresSolverReceipt, shouldExecuteRule } from "./options-rules"
import type { EngineCheckResult, ProjectSnapshot, RuleContext, RuleDiagnostic, ScreenproofConfig, ScreenproofPlugin, ScreenproofRule, SmtCheckOptions } from "./types"

export interface EngineProviders {
  readonly signal?: AbortSignal
  readonly ast?: (relPath: string, source: string) => unknown
  readonly parseAst?: (relPath: string, source: string) => Promise<PluginAstFile | undefined>
  /** Parser table behind `ctx.source`. Browsers have none. */
  readonly source?: SourceReader
  readonly ts?: TsModule
  readonly astCache?: SharedAstCache
  readonly hir?: (relPath: string, source: string) => unknown
  readonly viewIr?: (relPath: string, source: string) => unknown
  readonly smtCheck?: (smt2: string, opts: Omit<Required<SmtCheckOptions>, "timeoutMs"> & { readonly timeoutMs?: number }) => Promise<Omit<EngineCheckResult, "receipt">>
  readonly bayleafProve?: (dfySource: string, opts: { readonly timeoutMs?: number }) => Promise<Omit<EngineCheckResult, "receipt">>
  readonly browser?: RuleContext["browser"]
  readonly solverVersionTag?: string
}

const DEFAULT_MAX_STATES = 50_000
const DEFAULT_MAX_ZONES = 10_000

const freezeShallow = <T>(val: T): T => {
  if (typeof val !== "object" || val === null) return val
  if (Object.isFrozen(val)) return val
  return Object.freeze(val)
}

const isSolverUnavailable = (status: EngineCheckResult["status"]): boolean => status === "unavailable" || status === "timeout" || status === "unknown"

const severityCode = (s: "off" | "warn" | "error"): number => (s === "off" ? 0 : s === "warn" ? 1 : 2)
const formalEvidenceRequired = (level: string): boolean => requiresSolverReceipt(level === "smt-proved" ? 1 : 0) || (level !== "ast-pattern" && level !== "unverified")

const buildReceiptFinding = (rule: ScreenproofRule, diag: RuleDiagnostic, message: string, level: RuleDiagnostic["proofLevel"]): ReceiptFinding => ({
  severity: diag.severity === "off" || diag.severity === "warn" ? "warning" : diag.severity,
  code: rule.id,
  location: diag.location,
  message,
  level,
  ...(diag.receipt !== undefined && verifyEngineReceipt(diag.receipt, rule.id, allowedEnginesForLevel(level)).ok && level !== "unverified" ? { receipt: diag.receipt } : {}),
  ...(diag.counterexample !== undefined ? { counterexample: diag.counterexample } : {}),
  ...(diag.replayToken !== undefined ? { replayToken: diag.replayToken } : {}),
})

const enforceProofReceipt = (rule: ScreenproofRule, diag: RuleDiagnostic, trustBoundary: TrustBoundaryItem[], issued: readonly EngineReceipt[]): ReceiptFinding => {
  if (diag.severity === "inconclusive") return buildReceiptFinding(rule, diag, diag.message, "unverified")
  if (formalEvidenceRequired(diag.proofLevel)) {
    const check = verifyEngineReceipt(diag.receipt, rule.id, allowedEnginesForLevel(diag.proofLevel))
    if (check.ok && (!diag.receipt || !issued.includes(diag.receipt) || check.meta.status !== "sat")) {
      trustBoundary.push({
        surface: rule.id,
        reason: "The diagnostic lacks a refutation issued for this rule invocation.",
        mitigation: "Attach the failing obligation's SAT receipt.",
      })
      return buildReceiptFinding(rule, diag, diag.message, "unverified")
    }
    if (!check.ok) {
      trustBoundary.push({
        surface: `${rule.id} (${diag.location})`,
        reason: `Downgraded ${diag.proofLevel} claim: ${check.reason}.`,
        mitigation: "Attach the refutation from ctx.check, ctx.bayleaf or ctx.smt for this site.",
      })
      return buildReceiptFinding(rule, diag, `${diag.message} [downgraded from ${diag.proofLevel}: ${check.reason}]`, "unverified")
    }
  }
  return buildReceiptFinding(rule, diag, diag.message, diag.proofLevel)
}

const createContextCache = (project: ProjectSnapshot, providers: EngineProviders, defaultTimeoutMs: number | undefined, preloadedTs: TsModule | undefined) => {
  const astCache = new Map<string, unknown>()
  const parsedAstCache = new Map<string, { readonly code: string; readonly file: Promise<PluginAstFile | undefined> }>()
  const sharedTsAstCache = providers.astCache ?? (preloadedTs !== undefined ? createAstCache(preloadedTs) : undefined)
  const hirCache = new Map<string, unknown>()
  const viewCache = new Map<string, unknown>()
  const memoCache = new Map<string, unknown>()
  const smtCache = new Map<string, Promise<Omit<EngineCheckResult, "receipt">>>()
  const versionTag = providers.solverVersionTag ?? "v1"
  const readCached = (cache: Map<string, unknown>, rel: string, fn: EngineProviders["ast"]): unknown => {
    if (cache.has(rel)) return cache.get(rel)
    const src = project.readFile(rel) ?? ""
    const parsed = freezeShallow(fn ? fn(rel, src) : { file: rel, source: src })
    cache.set(rel, parsed)
    return parsed
  }
  const parseAst = async (rel: string): Promise<PluginAstFile | undefined> => {
    const src = project.readFile(rel)
    if (src === undefined) return undefined
    const hit = parsedAstCache.get(rel)
    if (hit !== undefined && hit.code === src) return await hit.file
    const parsed = providers.parseAst
      ? providers.parseAst(rel, src)
      : preloadedTs !== undefined
        ? createPluginAstSync(preloadedTs, rel, src, undefined, sharedTsAstCache)
        : undefined
    if (parsed !== undefined) cachePromise(parsedAstCache, rel, { code: src, file: parsed }, parsed)
    return await parsed
  }
  const runSmt = (smt2: string, opts?: SmtCheckOptions): Promise<Omit<EngineCheckResult, "receipt">> => {
    const resolvedTimeout = opts?.timeoutMs ?? defaultTimeoutMs
    const full = {
      logic: opts?.logic ?? "QF_LRA",
      ...(resolvedTimeout !== undefined ? { timeoutMs: resolvedTimeout } : {}),
      seed: opts?.seed ?? 0,
      solverVersionTag: opts?.solverVersionTag ?? versionTag,
    }
    const key = computeDigest(`${full.logic}|${full.timeoutMs ?? "default"}|${full.seed}|${full.solverVersionTag}|${smt2}`)
    const existing = smtCache.get(key)
    if (existing !== undefined) return existing
    const next = providers.smtCheck ? providers.smtCheck(smt2, full) : Promise.resolve({ status: "unavailable" as const, reason: "solver-unavailable" })
    cachePromise(smtCache, key, next, next)
    return next
  }
  const memo = <T>(key: string, compute: () => T): T => {
    if (memoCache.has(key)) return memoCache.get(key) as T
    const value = compute()
    if (value instanceof Promise) cachePromise<string, unknown>(memoCache, key, value, value)
    else memoCache.set(key, value)
    return value
  }
  const hasParseAst = providers.parseAst !== undefined || preloadedTs !== undefined
  return {
    source: createSourceAccess(project, {
      ...(providers.source ? { read: providers.source } : {}),
      ...(hasParseAst ? { parseAst } : {}),
      ...(providers.signal ? { signal: providers.signal } : {}),
    }),
    ast: (r: string) => readCached(astCache, r, providers.ast),
    parseAst,
    hasParseAst,
    hir: (r: string) => readCached(hirCache, r, providers.hir),
    viewIr: (r: string) => readCached(viewCache, r, providers.viewIr),
    runSmt,
    memo,
  }
}

type ObligationFailure = "timeout" | "unknown" | "sat" | "unavailable" | "inconclusive" | "failed"

interface RuleTracker {
  checkedCount: number
  mintedReceipts: EngineReceipt[]
  solverUnavailable: boolean
  obligations: {
    total: number
    verified: number
    incomplete: number
    reasons: Set<ObligationFailure>
  }
}

const buildRuleContext = (
  rule: ScreenproofRule,
  project: ProjectSnapshot,
  config: ScreenproofConfig,
  providers: EngineProviders,
  cache: ReturnType<typeof createContextCache>,
  tracker: RuleTracker,
  source: ReadSource
): RuleContext => {
  const timeoutMs = config.engines?.smtTimeoutMs
  const maxStates = config.engines?.maxStates ?? DEFAULT_MAX_STATES
  const maxZones = config.engines?.maxZones ?? DEFAULT_MAX_ZONES
  const browserEngine = config.engines?.browserEngine ?? "off"
  const browser = providers.browser
  const needSet = new Set(rule.needs)
  const checkNeed = (need: string): void => {
    if (!needSet.has(need as never)) throw new Error(`Rule ${rule.id} used undeclared engine "${need}"`)
  }
  const readIr = (need: "ast" | "hir" | "view-ir", rel: string, reader: (r: string) => unknown): unknown => {
    checkNeed(need)
    return reader(rel)
  }
  const recordEngineReceipt = (engine: EngineKind, status: EngineReceipt["status"], digestSource: string, assertionCount: number): EngineReceipt => {
    const receipt = mintEngineReceipt({ ruleId: rule.id, engine, status, queryDigest: computeDigest(digestSource), assertionCount })
    tracker.mintedReceipts.push(receipt)
    tracker.checkedCount += 1
    return receipt
  }
  const recordObligationReceipt = (receipt: EngineReceipt, passed: boolean, failureReason: ObligationFailure = "inconclusive"): EngineReceipt => {
    tracker.obligations.total += 1
    // Mixed-engine rules must discharge every obligation with its own engine. A passing
    // claim still needs evidence at the declared level (hasValidReceiptForRule).
    if (passed && verifyEngineReceipt(receipt, rule.id, [receipt.engine]).ok) {
      tracker.obligations.verified += 1
    } else {
      tracker.obligations.incomplete += 1
      tracker.obligations.reasons.add(failureReason)
    }
    return receipt
  }
  // Legacy self-reports carry no evidence. Neither a caller-supplied count
  // nor a caller-supplied verdict can authorize a proof or a refutation.
  const unsupportedRecord = (engine: EngineKind, label: string): EngineReceipt => {
    checkNeed(engine)
    return recordObligationReceipt(recordEngineReceipt(engine, "inconclusive", label, 0), false)
  }
  const recordIncompleteObligation = (reason: ObligationFailure): void => {
    tracker.obligations.total += 1
    tracker.obligations.incomplete += 1
    tracker.obligations.reasons.add(reason)
  }
  return {
    ruleId: rule.id,
    project,
    engines: { ...(timeoutMs !== undefined ? { smtTimeoutMs: timeoutMs } : {}), maxStates, maxZones, browserEngine },
    ...(providers.signal ? { signal: providers.signal } : {}),
    check: createOperations(
      (engine, status, input, count) => {
        checkNeed(engine)
        const receipt = recordEngineReceipt(engine, status === "refuted" ? "sat" : status, JSON.stringify(input), count)
        return recordObligationReceipt(receipt, status === "verified", status === "refuted" ? "failed" : "inconclusive")
      },
      maxStates,
      maxZones,
      providers.signal
    ),
    ast: (rel) => readIr("ast", rel, cache.ast),
    ...(cache.hasParseAst
      ? {
          parseAst: async (rel: string) => {
            checkNeed("ast")
            return await cache.parseAst(rel)
          },
        }
      : {}),
    source,
    files: (query) => filesIn(project.files, query?.languages ?? rule.languages),
    hir: (rel) => readIr("hir", rel, cache.hir),
    viewIr: (rel) => readIr("view-ir", rel, cache.viewIr),
    smt: {
      check: async (smt2, opts) => {
        checkNeed("smt")
        const res = await cache.runSmt(smt2, opts)
        if (isSolverUnavailable(res.status)) tracker.solverUnavailable = true
        if (res.status === "unsat" || res.status === "sat") {
          const report = checkSmtVacuity(smt2)
          if (report.vacuous) {
            recordIncompleteObligation("inconclusive")
            return { status: "unknown", reason: report.reasons.join(". ") }
          }
          const assertionCount = report.assertionCount
          const receipt = recordEngineReceipt("smt", res.status, smt2, assertionCount)
          recordObligationReceipt(receipt, res.status === "unsat", res.status === "sat" ? "sat" : "inconclusive")
          return { ...res, receipt }
        }
        recordIncompleteObligation(res.status === "timeout" || res.status === "unknown" || res.status === "unavailable" ? res.status : "inconclusive")
        return res
      },
    },
    bayleaf: {
      prove: async (dfy, opts) => {
        checkNeed("bayleaf")
        if (!providers.bayleafProve) {
          tracker.solverUnavailable = true
          recordIncompleteObligation("unavailable")
          return { status: "unavailable", reason: "bayleaf-unavailable" }
        }
        const resolvedTimeout = opts?.timeoutMs ?? timeoutMs
        const res = await providers.bayleafProve(dfy, resolvedTimeout !== undefined ? { timeoutMs: resolvedTimeout } : {})
        if (isSolverUnavailable(res.status)) tracker.solverUnavailable = true
        if (res.status === "verified" || res.status === "proved" || res.status === "sat") {
          const report = checkDafnyVacuity(dfy)
          if (report.vacuous) {
            recordIncompleteObligation("inconclusive")
            return { status: "unknown", reason: report.reasons.join(". ") }
          }
          const assertionCount = report.assertionCount
          const receipt = recordEngineReceipt("bayleaf", res.status, dfy, assertionCount)
          recordObligationReceipt(receipt, res.status !== "sat", res.status === "sat" ? "sat" : "inconclusive")
          return { ...res, receipt }
        }
        recordIncompleteObligation(res.status === "timeout" || res.status === "unknown" || res.status === "unavailable" ? res.status : "inconclusive")
        return res
      },
    },
    interval: { verify: (label) => unsupportedRecord("interval", label) },
    modelChecker: { record: (label) => unsupportedRecord("model-checker", label) },
    dfa: { record: (label) => unsupportedRecord("dfa", label) },
    memo: cache.memo,
    markChecked: (count = 1) => {
      if (count > 0) tracker.checkedCount += count
    },
    ...(browser !== undefined
      ? {
          browser: {
            engine: browser.engine,
            snapshot: async (url: string) => {
              checkNeed("browser")
              tracker.checkedCount += 1
              return browser.snapshot(url)
            },
          },
        }
      : {}),
  }
}

const hasValidReceiptForRule = (rule: ScreenproofRule, tracker: RuleTracker): boolean => {
  const allowed = allowedEnginesForLevel(rule.proofLevel)
  return tracker.mintedReceipts.some((r) => r.status !== "sat" && verifyEngineReceipt(r, rule.id, allowed).ok)
}

const recordPassingRuleClaim = (rule: ScreenproofRule, tracker: RuleTracker, trustBoundary: TrustBoundaryItem[], proved: ReceiptClaim[]): void => {
  const needsEngineReceipt = formalEvidenceRequired(rule.proofLevel)
  const { total, verified, incomplete, reasons } = tracker.obligations
  if (incomplete > 0) {
    const reasonList = [...reasons].sort().join("/")
    trustBoundary.push({
      surface: rule.id,
      reason: `${verified}/${total} obligations verified; ${incomplete} incomplete (${reasonList}); not recorded as proved.`,
      mitigation: "Resolve incomplete, timed-out, unavailable, or refuted obligations before claiming full proof.",
    })
    return
  }
  const solvedWithSmt =
    rule.proofLevel === "interval-proved" &&
    rule.needs.includes("smt") &&
    tracker.mintedReceipts.some((receipt) => receipt.status === "unsat" && verifyEngineReceipt(receipt, rule.id, ["smt"]).ok)
  const hasReceipt = hasValidReceiptForRule(rule, tracker) || solvedWithSmt
  if (needsEngineReceipt && !hasReceipt) {
    trustBoundary.push({
      surface: rule.id,
      reason: tracker.solverUnavailable ? "Solver unavailable or inconclusive; not recorded as proved." : `No verified receipt minted for ${rule.proofLevel} rule.`,
      mitigation: "Provide a matching input model and ensure bundled @ontoapp/bayleaf (auto-download or BAYLEAF_MODE=wasm; optional Z3_PATH) runs at least one assertion.",
    })
    return
  }
  if (tracker.mintedReceipts.length > 0 && !hasReceipt) {
    trustBoundary.push({
      surface: rule.id,
      reason: "Engine ran without a passing receipt (inconclusive, sat, or assertionCount < 1).",
      mitigation: "Inspect the rule input model or solver availability.",
    })
    return
  }
  if (tracker.checkedCount === 0 || !needsEngineReceipt) {
    trustBoundary.push({
      surface: rule.id,
      reason: tracker.checkedCount === 0 ? "Rule inspected 0 targets; not recorded as proved." : "An inspection alone cannot establish a proof.",
      mitigation: "Provide a matching input and check its obligations with a declared engine.",
    })
    return
  }
  const onlySmt = solvedWithSmt && tracker.mintedReceipts.every((r) => r.engine === "smt")
  const evidence = tracker.mintedReceipts.length === 1 ? { receipt: tracker.mintedReceipts[0] } : { receipts: tracker.mintedReceipts }
  proved.push({ ruleId: rule.id, subject: rule.id, property: rule.title, level: onlySmt ? "smt-proved" : rule.proofLevel, detail: rule.trustBoundary, ...evidence })
}

/** Run all active rules in `config` against `project` and return a `VerificationReceipt`. */
export const runRules = async (input: {
  readonly target: string
  readonly project: ProjectSnapshot
  readonly config: ScreenproofConfig
  readonly builtInPlugins: readonly ScreenproofPlugin[]
  readonly providers?: EngineProviders
  /** Source analysis cannot discharge a separately authored model in the same project. */
  readonly analysis?: Partial<AnalysisInput>
  readonly coveredSourceRuleIds?: ReadonlySet<string>
}): Promise<VerificationReceipt> => {
  const providers = input.providers ?? {}
  const plans = resolveConfigRules(input.config, input.builtInPlugins)
  const grouped = await runPlannedAnalyses(plans, input.project, input.config, {
    ...input.analysis,
    ...(providers.astCache ? { astCache: providers.astCache } : {}),
    ...(providers.signal ? { signal: providers.signal } : {}),
  })
  const models: ProjectSnapshot = { ...input.project, files: input.project.files.filter((path) => /\.json$/i.test(path)), frameworks: [], capabilities: {} }
  const projectFor = (id: string) => (input.coveredSourceRuleIds?.has(id) || grouped.coveredRuleIds.has(id) ? models : input.project)
  const needsTs =
    providers.parseAst === undefined && plans.some((p) => shouldExecuteRule(severityCode(p.severity), ruleApplies(p.rule, projectFor(p.rule.id))) && p.rule.needs.includes("ast"))
  const preloadedTs = needsTs ? await loadTypeScript(providers.ts) : providers.ts
  const cache = createContextCache(input.project, providers, input.config.engines?.smtTimeoutMs, preloadedTs)
  const findings: ReceiptFinding[] = [...grouped.findings]
  const proved: ReceiptClaim[] = [...grouped.proved]
  const trustBoundary: TrustBoundaryItem[] = [...grouped.trustBoundary]
  for (const plan of plans) {
    const project = plan.rule.explicitModels ? models : projectFor(plan.rule.id)
    if (!shouldExecuteRule(severityCode(plan.severity), ruleApplies(plan.rule, project))) continue
    const optErrors = validateRuleOptions(plan.rule.optionsSchema, plan.options)
    if (optErrors.length > 0) {
      findings.push({ severity: "error", code: `${plan.rule.id}/invalid-options`, location: "screenproof.config", message: optErrors.join("; ") })
      continue
    }
    if (plan.rule.analysis && !plan.rule.explicitModels) continue
    const tracker: RuleTracker = { checkedCount: 0, mintedReceipts: [], solverUnavailable: false, obligations: { total: 0, verified: 0, incomplete: 0, reasons: new Set() } }
    const tracked = trackSources(cache.source, plan.options)
    const ctx = buildRuleContext(plan.rule, project, input.config, providers, cache, tracker, tracked.source)
    const diags = await plan.rule.run(ctx, plan.options)
    for (const item of tracked.boundaries.values()) if (!trustBoundary.some(({ surface }) => surface === item.surface)) trustBoundary.push(item)
    const gaps = unreportedGaps(tracked.gaps.values(), diags)
    for (const { location, message } of gaps) findings.push({ code: plan.rule.id, location, message, severity: "inconclusive", level: "unverified" })
    if (diags.length === 0 && gaps.length === 0) {
      recordPassingRuleClaim(plan.rule, tracker, trustBoundary, proved)
    } else {
      for (const d of diags) findings.push(enforceProofReceipt(plan.rule, d, trustBoundary, tracker.mintedReceipts))
    }
    const { reasons } = tracker.obligations
    const disputed = diags.filter((d) => d.severity === "inconclusive").map((d) => d.receipt)
    const unreportedRefutation = tracker.mintedReceipts.some((r) => r.status === "sat" && !disputed.includes(r))
    if ((reasons.has("failed") || unreportedRefutation) && !diags.some((d) => d.severity === "error" || d.severity === "warn")) {
      findings.push({
        code: plan.rule.id,
        location: input.target,
        severity: plan.severity === "warn" ? "warning" : "error",
        level: plan.rule.proofLevel,
        message: "An engine refuted an obligation without a rule diagnostic.",
      })
    }
    const unresolved = [...reasons].filter((reason) => reason !== "failed" && reason !== "sat")
    if (unresolved.length > 0 && !diags.some((d) => d.severity === "inconclusive")) {
      findings.push({
        code: plan.rule.id,
        location: input.target,
        severity: "inconclusive",
        level: "unverified",
        message: "Incomplete proof obligations (" + unresolved.join(", ") + ").",
      })
    }
  }
  if (input.project.capabilities?.lintPreset !== undefined) {
    trustBoundary.push({
      surface: "Companion lint preset (@ontoapp/screenproof/eslint)",
      reason: input.project.capabilities.lintPreset ? "Configured in repository (not executed inside screenproof check)." : "Not detected in repository.",
      mitigation: "Screenproof works best when paired with @ontoapp/screenproof/eslint in ESLint or Oxlint.",
    })
  }
  const severities = new Map(plans.map((plan) => [plan.rule.id, plan.severity]))
  const active = resolveFindingSeverities(findings, input.config, input.builtInPlugins, severities)
  return createReceipt({ target: input.target, proved, trustBoundary, findings: active })
}

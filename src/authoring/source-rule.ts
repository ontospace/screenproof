import type * as ts from "../lang/ts"
import { defineRule } from "../kernel/define"
import type { ProofOperations } from "../kernel/operations"
import type { EngineCheckResult, RuleContext, RuleDiagnostic, ScreenproofRule, SmtCheckOptions } from "../kernel/types"
import type { EngineReceipt, ProofLevel } from "../receipt"
import { runZ3Smt2 } from "../verify/smt"
import { replayObligation } from "./replay"
import { createSourceProject, isSourcePath, type SourceCall, type SourceProject } from "./source"
import { compileObligation, type Obligation, type Predicate } from "./terms"

export type Site = string | ts.Node | SourceCall
export type SourceEngine = "z3" | "bayleaf" | "interval" | "model-checker"
interface SourceBase extends SourceProject {
  readonly context: RuleContext
  readonly unsupported: (at: Site, reason: string) => void
}

interface SolverChecks {
  /** Queue a typed verification condition. The runner awaits every queued check. */
  readonly prove: (at: Site, property: Predicate | Obligation, message?: string) => void
}
interface ModelChecks {
  readonly check: ProofOperations
  readonly expect: (at: Site, evidence: { readonly receipt: EngineReceipt }, message?: string, witness?: string) => void
}
export type SourceContext<E extends SourceEngine> = SourceBase &
  (E extends "z3"
    ? SolverChecks & { readonly smt2: (at: Site, query: string, message?: string, options?: SmtCheckOptions) => void }
    : E extends "bayleaf"
      ? SolverChecks & { readonly dafny: (at: Site, program: string, message?: string) => void }
      : ModelChecks)
export interface SourceRuleInput<E extends SourceEngine, Options>
  extends
    Pick<ScreenproofRule, "id" | "title" | "trustBoundary" | "optionsSchema">,
    Partial<Pick<ScreenproofRule, "category" | "preset" | "defaultSeverity" | "languages" | "appliesTo">> {
  readonly engine: E
  readonly check: (source: SourceContext<E>, options: Options) => Promise<void | Promise<void>>
}

const levels: Readonly<Record<SourceEngine, ProofLevel>> = { z3: "smt-proved", bayleaf: "smt-proved", interval: "interval-proved", "model-checker": "model-checked" }

const solve = async (ctx: RuleContext, engine: "z3" | "bayleaf", goal: Obligation): Promise<EngineCheckResult> => {
  const query = compileObligation(goal)
  if (!query.ok) return { status: "unknown", reason: query.reason }
  // A proof of an implication over an empty domain is not evidence. Z3 checks
  // feasibility of the assumptions independently of the final negated goal.
  const corroborate = () =>
    runZ3Smt2(query.smt2, {
      logic: query.logic,
      ...(ctx.engines.smtTimeoutMs !== undefined ? { timeoutMs: ctx.engines.smtTimeoutMs } : {}),
      ...(ctx.signal ? { signal: ctx.signal } : {}),
    })
  let adjudicated: Awaited<ReturnType<typeof corroborate>> | undefined
  if (engine === "bayleaf" && goal.assume?.length) {
    adjudicated = await corroborate()
    if (adjudicated.status !== "sat" && adjudicated.status !== "unsat")
      return { status: adjudicated.status, reason: adjudicated.reason ?? "Could not validate the assumption domain." }
  }
  const answer = engine === "z3" ? await ctx.smt.check(query.smt2, { logic: query.logic }) : await ctx.bayleaf.prove(query.dafny)
  if (adjudicated && ((answer.status === "sat" && adjudicated.status === "unsat") || (answer.status === "verified" && adjudicated.status === "sat"))) {
    return { ...answer, status: "unknown", reason: "Disagreement between the integer backends." }
  }
  if (answer.status !== "sat") return answer
  const model = engine === "z3" ? answer.model : (adjudicated ?? (await corroborate())).model
  const witness = replayObligation(goal, query, model)
  return witness !== undefined ? { ...answer, model: witness } : { ...answer, status: "unknown", reason: "Could not replay the solver model against the lowered expression." }
}

const checkSource = async <E extends SourceEngine, Options>(ctx: RuleContext, rule: SourceRuleInput<E, Options>, options: Options): Promise<readonly RuleDiagnostic[]> => {
  const output: RuleDiagnostic[] = []
  const tasks: (() => Promise<void>)[] = []
  const initialize = async () => createSourceProject(ctx.project)
  const source = await (ctx.memo?.("screenproof:typed-source", initialize) ?? initialize())
  const at = (site: Site) => (typeof site === "string" ? site : "location" in site ? site.location : source.location(site))
  const unsupported = (site: Site, message: string) => {
    output.push({ ruleId: rule.id, severity: "inconclusive", location: at(site), message, proofLevel: "unverified" })
  }
  for (const issue of source.issues) unsupported(issue.path, issue.reason)
  const expect = (site: Site, { receipt }: { readonly receipt: EngineReceipt }, message = rule.title, witness?: string) => {
    if (receipt.status === "inconclusive") unsupported(site, message + " The engine could not decide this obligation.")
    if (receipt.status === "sat") {
      output.push({ ruleId: rule.id, severity: "error", location: at(site), message, proofLevel: levels[rule.engine], receipt, ...(witness ? { counterexample: witness } : {}) })
    }
  }
  const queue = (site: Site, run: () => Promise<EngineCheckResult>, message?: string) => {
    tasks.push(async () => {
      const res = await run()
      if (res.status === "unknown" && res.receipt)
        output.push({
          ruleId: rule.id,
          severity: "inconclusive",
          location: at(site),
          message: res.reason ?? "Unable to establish a counterexample.",
          proofLevel: "unverified",
          receipt: res.receipt,
        })
      else if (!res.receipt) unsupported(site, res.reason ?? "No solver evidence (" + res.status + ").")
      else expect(site, { receipt: res.receipt }, message, res.model)
    })
  }
  const context = {
    ...source,
    context: ctx,
    unsupported,
    check: ctx.check,
    expect,
    prove: (site: Site, property: Predicate | Obligation, message?: string) => {
      if (rule.engine !== "z3" && rule.engine !== "bayleaf") throw new Error("Declare a solver for typed obligations.")
      const engine = rule.engine === "z3" ? ("z3" as const) : ("bayleaf" as const)
      queue(site, () => solve(ctx, engine, "ensure" in property ? property : { ensure: property }), message)
    },
    smt2: (site: Site, query: string, message?: string, opts?: SmtCheckOptions) => queue(site, () => ctx.smt.check(query, opts), message),
    dafny: (site: Site, program: string, message?: string) => queue(site, () => ctx.bayleaf.prove(program), message),
  }
  await rule.check(context as unknown as SourceContext<E>, options)
  for (const task of tasks) {
    if (ctx.signal?.aborted) {
      unsupported(ctx.project.rootDir, "Source verification was cancelled.")
      break
    }
    await task()
  }
  return output
}

/** Define a compiler-backed rule, suitable for definePlugin and the CLI. */
export const defineSourceRule = <E extends SourceEngine, Options = Readonly<Record<string, unknown>>>(input: SourceRuleInput<E, Options>): ScreenproofRule =>
  defineRule<Options>({
    id: input.id,
    title: input.title,
    trustBoundary: input.trustBoundary,
    proofLevel: levels[input.engine],
    category: input.category ?? "correctness",
    preset: input.preset ?? "recommended",
    defaultSeverity: input.defaultSeverity ?? "error",
    needs: ["ast", input.engine === "z3" ? "smt" : input.engine],
    ...(input.optionsSchema ? { optionsSchema: input.optionsSchema } : {}),
    ...(input.languages ? { languages: input.languages } : {}),
    appliesTo: input.appliesTo ?? ((project) => project.files.some(isSourcePath)),
    run: async (context, options) => checkSource(context, input, options),
  })

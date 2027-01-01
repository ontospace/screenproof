import { isRunPath } from "./extract-helpers"
import type { EffectGuard, EffectPipeline, EffectStep } from "./ir"
import { visitEffectSteps } from "./ir"

export interface LoweredPipeline {
  readonly source: string
  readonly moduleName: string
  readonly checks: readonly string[]
}

const SUPPORTED = new Set<EffectStep["kind"]>(["effectValue", "gen", "return", "scoped", "selfInterrupt", "fail", "serviceRequire", "provide", "recover", "branch", "all"])
const MAX_OPERATORS = 150

export const unsupportedSequentialOperations = (pipeline: EffectPipeline): readonly string[] => {
  const problems = new Set<string>()
  let nodes = 0
  visitEffectSteps(pipeline.steps, (step) => {
    nodes += 1
    if (
      !SUPPORTED.has(step.kind) ||
      (step.kind === "all" && step.concurrency !== undefined && step.concurrency !== "sequential" && step.concurrency !== 1) ||
      (step.kind === "branch" && step.guard === undefined) ||
      (step.kind === "gen" && step.op === "Effect.runFork")
    )
      problems.add(step.op)
  })
  if (nodes > MAX_OPERATORS) problems.add(`more than ${MAX_OPERATORS} sequential operators`)
  return [...problems]
}

interface EmitContext {
  readonly functions: string[]
  readonly tags: Map<string, number>
  readonly guards: Map<string, string>
  next: number
}
const atom = (ids: Map<string, number>, name: string): number => {
  const id = ids.get(name)
  if (id !== undefined) return id
  const value = ids.size + 1
  ids.set(name, value)
  return value
}
const params = (ctx: EmitContext): string => ["env: set<int>", ...[...ctx.guards.values()].map((x) => `${x}: bool`)].join(", ")
const args = (ctx: EmitContext, env = "env"): string => [env, ...ctx.guards.values()].join(", ")

const emitGuard = (guard: EffectGuard, map: Map<string, string>): string => {
  switch (guard.kind) {
    case "literal":
      return String(guard.value)
    case "input": {
      const value = map.get(guard.name) ?? `b${map.size}`
      map.set(guard.name, value)
      return value
    }
    case "not":
      return `!(${emitGuard(guard.operand, map)})`
    case "and":
      return `(${emitGuard(guard.left, map)} && ${emitGuard(guard.right, map)})`
    case "or":
      return `(${emitGuard(guard.left, map)} || ${emitGuard(guard.right, map)})`
  }
}

const compile = (ctx: EmitContext, steps: readonly EffectStep[], env = "env"): string => {
  let next = "Continue"
  for (let index = steps.length - 1; index >= 0; index -= 1) {
    const step = steps[index]!
    const name = `Op${ctx.next++}`
    const expression = emit(ctx, step, "env")
    const result = name + "Result"
    ctx.functions.push(`  function ${name}(${params(ctx)}): EffectExit\n  {\n    var ${result} := ${expression};\n    if ${result} == Continue then ${next} else ${result}\n  }`)
    next = `${name}(${args(ctx)})`
  }
  return env === "env" || steps.length === 0 ? next : next.replace("(env", `(${env}`)
}

const emit = (ctx: EmitContext, step: EffectStep, env: string): string => {
  switch (step.kind) {
    case "effectValue":
      return "Continue"
    case "gen": {
      const body = compile(ctx, step.inner, isRunPath(step.op) ? "{}" : env)
      return step.op === "Effect.runPromiseExit" || step.op === "Effect.runSyncExit"
        ? `(var captured := ${body}; if captured.Missing? then captured else Continue)`
        : `EffectReturn(${body})`
    }
    case "scoped":
      return compile(ctx, step.inner, env)
    case "return":
      return "Returned"
    case "selfInterrupt":
      return "Interrupted"
    case "fail":
      return `Failed(${step.tag === undefined ? 0 : atom(ctx.tags, step.tag)})`
    case "serviceRequire":
      return `EffectRequire(${env}, ${atom(ctx.tags, step.service)})`
    case "provide": {
      const build = compile(ctx, step.layer.steps, env)
      const services = step.layer.provides.map((tag) => atom(ctx.tags, tag))
      const inner = compile(ctx, step.inner, `${env} + {${services.join(", ")}}`)
      return `(var built := ${build}; if built == Continue then ${inner} else built)`
    }
    case "recover": {
      const primary = compile(ctx, step.inner, env)
      let fallback = "failure"
      for (const handler of [...step.handlers].reverse()) {
        const recovery = compile(ctx, handler.steps, env)
        fallback = handler.tag === undefined ? recovery : `if failure.errorTag == ${atom(ctx.tags, handler.tag)} then ${recovery} else ${fallback}`
      }
      return `(var failure := ${primary}; if failure.Failed? then ${fallback} else failure)`
    }
    case "branch":
      return `(if ${emitGuard(step.guard!, ctx.guards)} then ${compile(ctx, step.thenSteps, env)} else ${compile(ctx, step.elseSteps, env)})`
    case "all":
      return compile(ctx, step.branches.flat(), env)
    default:
      throw new Error(`Unsupported sequential operator ${step.op}`)
  }
}

/** Prove the typed error and service-availability invariants of a sequential Effect expression. */
export const buildEffectPipelineSource = (pipeline: EffectPipeline, moduleName: string, _extraErrorTags?: readonly string[]): LoweredPipeline => {
  const problems = unsupportedSequentialOperations(pipeline)
  if (problems.length > 0) throw new Error(`Sequential Dafny lowering does not cover ${problems.join(", ")}.`)
  const ctx: EmitContext = { functions: [], tags: new Map(), guards: new Map(), next: 0 }
  const checks = new Set<string>()
  let explicitRunner = false
  visitEffectSteps(pipeline.steps, (step) => {
    explicitRunner ||= step.kind === "gen" && isRunPath(step.op)
    if (step.kind === "branch" && step.guard !== undefined) emitGuard(step.guard, ctx.guards)
    if (step.kind === "fail") checks.add("errors-handled")
    if (step.kind === "serviceRequire" && pipeline.hasRunBoundary) checks.add("services-provided")
  })
  const runtimeRoot = pipeline.hasRunBoundary && !explicitRunner
  const output = compile(ctx, pipeline.steps, runtimeRoot ? "{}" : "env")
  const assumptions = !runtimeRoot ? [...ctx.tags.values()].map((id) => `${id} in env`).join(" && ") : ""
  const ensures = [...(checks.has("services-provided") ? [`EffectProvided(${output})`] : []), ...(checks.has("errors-handled") ? [`EffectHandled(${output})`] : [])]
  const source = `module ${moduleName} {
  import opened EffectCommandConcurrency
${ctx.functions.join("\n")}
  lemma UserEffectSafety(${params(ctx)})
${assumptions.length > 0 ? `    requires ${assumptions}\n` : ""}${ensures.map((condition) => `    ensures ${condition}`).join("\n")}
  {}
}`
  return { source, moduleName, checks: [...checks] }
}

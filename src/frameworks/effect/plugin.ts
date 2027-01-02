import { computeDigest, type ReceiptClaim, type ReceiptFinding, type TrustBoundaryItem } from "../../receipt"
import { effectRules } from "../rule-definitions"
import { inScope, makePluginComposeOpts } from "../plugin-helpers"
import type { FrameworkPlugin, FrameworkVerifyContext, FrameworkVerifyOutput } from "../types"
import { createEffectBindings, type EffectBindings } from "./bindings"
import { extractCommandGate } from "./command-gate"
import { commandIntent, extractCommandMode, runCommandModel } from "./command-model"
import {
  composeEffectSource,
  verifyEffectCommandWithBayleaf,
  verifyEffectInfiniteWithBayleaf,
  verifyEffectQueryCacheKeyWithBayleaf,
  verifyEffectStreamWithBayleaf,
  type EffectComposeOptions,
  type EffectKernelObligation,
} from "./compose"
import { extractFilePipelines, lowerEffectCallback, rootContext } from "./extract"
import { collectUnsupportedOperators, type EffectPipeline } from "./ir"
import { extractStreamLifecycle, runLifecycleModel, STREAM_LIFECYCLE_RULE, STREAM_RULES } from "./lifecycle-model"
import { safeEffectIdent, type EffectQueryInput } from "./lower"
import { runEffectModel } from "./machine"
import { EFFECT_LAYER_RULE, EFFECT_STREAM_GUARD_RULE, recordModel } from "./model-findings"
import { checkPageRace, repeatedPageWitness } from "./page-model"
import { extractPageKey, extractQueryKey, queryPageSource } from "./query-model"
import { extractUiDefinitions, type EffectUiDefinition } from "./ui-extract"

const QUERY_KEY = "screenproof/effect-kernel-query-cache-key"
const INFINITE_EPOCH = "screenproof/effect-kernel-infinite-epoch"
const INFINITE_RACE = "screenproof/effect-infinite-page-reset-race"
const INFINITE_DEDUPE = "screenproof/effect-infinite-duplicate-page"
const SWITCH_RACE = "screenproof/effect-command-switch-race"

interface Output {
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly coveredRuleIds: Set<string>
  readonly trustBoundary: TrustBoundaryItem[]
  readonly isEnabled: (rule: string) => boolean
}

const addFinding = (out: Output, finding: ReceiptFinding): void => {
  if (!out.isEnabled(finding.code)) return
  out.coveredRuleIds.add(finding.code)
  out.findings.push(finding)
}
const addClaim = (out: Output, claim: ReceiptClaim & { readonly ruleId: string }): void => {
  if (!out.isEnabled(claim.ruleId)) return
  out.coveredRuleIds.add(claim.ruleId)
  out.proved.push(claim)
}
const subject = (def: EffectUiDefinition, location: string): string => `${location} ${def.id}`
const incomplete = (out: Output, rules: readonly string[], location: string, message: string): void => {
  for (const code of rules) addFinding(out, { code, severity: "inconclusive", location, message })
}

const reportKernel = (out: Output, ob: EffectKernelObligation, location: string): void => {
  if (ob.result.ok && ob.result.status === "proved") {
    addClaim(out, {
      ruleId: ob.ruleId,
      subject: `${location} ${ob.subject}`,
      property: ob.property,
      level: "smt-proved",
      detail: `Bayleaf checked the source-lowered obligations with ${ob.kernelId}.${ob.result.receipt !== undefined ? ` Query ${ob.result.receipt.queryDigest}.` : ""}`,
    })
  } else if (ob.diagnostic !== undefined) {
    addFinding(out, {
      code: ob.ruleId,
      severity: ob.diagnostic.severity === "inconclusive" ? "inconclusive" : "error",
      location,
      message: ob.diagnostic.message,
      ...(ob.result.status === "refuted" ? { level: "smt-proved" } : {}),
      ...(ob.result.counterexample !== undefined ? { counterexample: ob.result.counterexample } : {}),
    })
  }
}

const reportPipeline = (out: Output, model: EffectPipeline, opts: EffectComposeOptions): void => {
  const report = recordModel(model, runEffectModel(model, opts))
  for (const finding of report.findings) addFinding(out, finding)
  for (const claim of report.proved) if (claim.ruleId !== undefined) addClaim(out, { ...claim, ruleId: claim.ruleId })
}

const reportCommand = async (out: Output, b: EffectBindings, def: EffectUiDefinition, location: string, opts: EffectComposeOptions): Promise<void> => {
  const mode = await extractCommandMode(b, def)
  const expected = await commandIntent(b, def)
  const gate = mode !== undefined ? await extractCommandGate(b, def.node.getSourceFile(), def) : undefined
  const modes = expected !== undefined ? [expected] : gate === undefined || mode?.mode !== "concurrent" ? [] : ["drop" as const, "exhaust" as const]
  if (mode === undefined)
    incomplete(
      out,
      expected === undefined
        ? ["screenproof/effect-kernel-command-queue", "screenproof/effect-kernel-command-switch", SWITCH_RACE]
        : [`screenproof/effect-kernel-command-${expected}`, ...(expected === "switch" ? [SWITCH_RACE] : [])],
      location,
      "Command mode, encoded group fields, or constructor options could not be resolved."
    )
  else
    for (const intended of modes) {
      const code = `screenproof/effect-kernel-command-${intended}`
      const boundedRule = intended === "switch" ? SWITCH_RACE : code
      if ((intended === "drop" || intended === "exhaust") && gate === undefined) {
        incomplete(out, [code], location, `Effect UI has no built-in ${intended} mode. The issuing component's admission gate could not be resolved.`)
        continue
      }
      const dispatcher = { ...mode, ...(gate !== undefined ? { guard: gate } : {}) }
      const analysis = runCommandModel({ ...dispatcher, intended })
      const failure = analysis.violations[0]
      const scope = mode.groupFields.length === 0 ? "one dispatch group per instance" : `encoded group fields ${mode.groupFields.join(", ")}`
      if (failure !== undefined) {
        addFinding(out, { code: boundedRule, severity: "error", location, message: failure.message, level: "bounded-model-checked", counterexample: failure.trace.join(" → ") })
      } else if (intended === "switch" || intended === "drop" || intended === "exhaust") {
        addClaim(out, {
          ruleId: boundedRule,
          subject: subject(def, location),
          property: `Command ${intended} policy for ${scope}${gate !== undefined ? " in the resolved issuing component" : ""}`,
          level: "bounded-model-checked",
          detail: `Explored ${analysis.states} states with up to ${analysis.maxRequests} submissions. Model ${computeDigest(JSON.stringify({ dispatcher, intended }))}.`,
        })
      }
      if ((intended === "queue" || intended === "switch") && out.isEnabled(code)) {
        if (failure !== undefined && mode.mode === intended) {
          addFinding(out, { code, severity: "error", location, message: failure.message, level: "bounded-model-checked", counterexample: failure.trace.join(" → ") })
        } else reportKernel(out, await verifyEffectCommandWithBayleaf({ id: def.id, concurrency: intended, dispatcher }, opts), location)
      }
    }
}

const reportStream = async (
  out: Output,
  bindings: EffectBindings,
  def: EffectUiDefinition,
  location: string,
  opts: EffectComposeOptions,
  ctx: FrameworkVerifyContext
): Promise<void> => {
  const ruleOptions = ctx.options?.rules
  const configured: unknown = ruleOptions instanceof Map ? ruleOptions.get(STREAM_LIFECYCLE_RULE) : undefined
  const settings = configured !== null && typeof configured === "object" ? (configured as Readonly<Record<string, unknown>>) : undefined
  const disconnected = ctx.options?.effectDisconnectedTag ?? settings?.effectDisconnectedTag
  const revoked = ctx.options?.effectRevokedTag ?? settings?.effectRevokedTag
  const model = await extractStreamLifecycle(bindings, def, {
    ...(typeof disconnected === "string" ? { disconnected } : {}),
    ...(typeof revoked === "string" ? { revoked } : {}),
  })
  if (model === undefined) {
    incomplete(out, STREAM_RULES, location, "The attached stream transport, error handlers, or retry schedule could not be resolved.")
    return
  }
  const result = runLifecycleModel(model)
  if (result.incomplete) {
    incomplete(out, STREAM_RULES, location, "The lifecycle graph exceeded its analysis bound or has an unsupported guard.")
    return
  }
  for (const issue of result.issues)
    addFinding(out, {
      code: issue.ruleId,
      severity: "error",
      location,
      message: issue.message,
      level: "model-checked",
      ...(issue.trace.length > 0 ? { counterexample: issue.trace.join(" → ") } : {}),
    })
  for (const ruleId of STREAM_RULES.filter((rule) => rule !== STREAM_LIFECYCLE_RULE && !result.issues.some((issue) => issue.ruleId === rule))) {
    addClaim(out, {
      ruleId,
      subject: subject(def, location),
      property: "Reachable stream lifecycle transitions satisfy the rule",
      level: "model-checked",
      detail: `Analyzed ${model.chart.nodes.length} lifecycle states and ${model.chart.transitions.length} transition edges for one stream execution. Model ${computeDigest(JSON.stringify(model))}.`,
    })
  }
  if (out.isEnabled(STREAM_LIFECYCLE_RULE))
    reportKernel(
      out,
      await verifyEffectStreamWithBayleaf(
        {
          id: def.id,
          lifecycle: model,
          handlesDisconnectPause: false,
          handlesReconnect: false,
          handlesRevocationTerminal: false,
        },
        opts
      ),
      location
    )
}

const reportQuery = async (out: Output, b: EffectBindings, def: EffectUiDefinition, location: string, opts: EffectComposeOptions): Promise<void> => {
  const encoding = await extractQueryKey(b, def)
  const rules = def.kind === "infinite" ? [QUERY_KEY, INFINITE_EPOCH, INFINITE_RACE] : [QUERY_KEY]
  if (encoding === undefined) incomplete(out, rules, location, "The query argument Schema has an unsupported codec or shape.")
  const query: EffectQueryInput | undefined =
    encoding === undefined
      ? undefined
      : {
          id: def.id,
          kind: def.kind === "infinite" ? "infinite" : "query",
          encoding,
          cacheKey: () => {
            throw new Error("Schema-backed keys use the extracted encoder.")
          },
        }
  if (query !== undefined && encoding?.fields.length !== 0 && out.isEnabled(QUERY_KEY)) {
    const ob = await verifyEffectQueryCacheKeyWithBayleaf(query, opts)
    if (ob !== undefined) reportKernel(out, ob, location)
  }
  if (def.kind !== "infinite") return
  if (query !== undefined && encoding?.fields.length !== 0) {
    const race = checkPageRace(encoding!)
    const witness = race.failure?.witness
    if (race.failure !== undefined)
      addFinding(out, {
        code: INFINITE_RACE,
        severity: "error",
        location,
        level: "bounded-model-checked",
        message: "A delayed page can enter the cache slot that the new filter selects.",
        counterexample: [...(witness !== undefined ? [`${witness.field.join(".")}: ${witness.first} → ${witness.next}`] : []), ...race.failure.trace].join(" → "),
      })
    else if (race.states > 0 && out.isEnabled(INFINITE_RACE))
      addClaim(out, {
        ruleId: INFINITE_RACE,
        subject: subject(def, location),
        property: "A late page remains attached to the encoded key of its request",
        level: "bounded-model-checked",
        detail: `Explored ${race.states} states across representative distinct field values and both change/completion orders. Encoder ${computeDigest(JSON.stringify(encoding))}.`,
      })
    if (out.isEnabled(INFINITE_EPOCH)) reportKernel(out, await verifyEffectInfiniteWithBayleaf(query, opts), location)
  }
  if (!out.isEnabled(INFINITE_DEDUPE)) return
  const key = await extractPageKey(b, def)
  if (key === undefined) {
    const duplicate = await repeatedPageWitness(b, def)
    if (duplicate !== undefined)
      addFinding(out, {
        code: INFINITE_DEDUPE,
        severity: "error",
        location,
        level: "bounded-model-checked",
        message: "The item-key function assigns different keys to two occurrences of the same item. Both survive the page merge.",
        counterexample: duplicate.join(" → "),
      })
    else incomplete(out, [INFINITE_DEDUPE], location, "The infinite query item-key callback is not a resolved pure projection.")
    return
  }
  const module = `EffectPage_${safeEffectIdent(def.id, "query")}`
  reportKernel(
    out,
    await composeEffectSource(
      {
        subject: def.id,
        ruleId: INFINITE_DEDUPE,
        kind: "infinite",
        kernelId: "effect/StreamAndQuery",
        property: "Overlapping page items are deduplicated by the resolved item-key projection",
      },
      module,
      queryPageSource(key, module),
      opts,
      "The page merge can expose the same item key twice."
    ),
    location
  )
}

const hasEffectCue = async (ctx: FrameworkVerifyContext): Promise<boolean> =>
  ctx.project?.frameworks?.includes("effect") === true ||
  [...ctx.codeFiles, ...ctx.tsxFiles].some((file) => /["'](?:effect(?:\/[^"']*)?|@effect\/[^"']+|@ontoapp\/effect\/ui)["']/.test(file.code))

const verifyEffect = async (ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  const { loadTypeScript } = await import("../../verify/ast-utils")
  const { createDataflowProgram } = await import("../../verify/ts-dataflow")
  const { createVcCache } = await import("../../verify/cache")
  const out: Output = {
    findings: [],
    proved: [],
    coveredRuleIds: new Set(),
    trustBoundary: [],
    isEnabled: (rule) => ctx.enabledRuleIds?.has(rule) ?? true,
  }
  const ts = await loadTypeScript()
  if (ts === undefined) {
    incomplete(
      out,
      effectRules.map((rule) => rule.id),
      "effect",
      "TypeScript is unavailable for Effect source lowering."
    )
    return out
  }
  const targetFiles = [...new Map([...ctx.codeFiles, ...ctx.tsxFiles].map((file) => [file.path, file])).values()]
  const programFiles = [...new Map([...targetFiles, ...(ctx.externalWorkspaceFiles ?? [])].map((file) => [file.path, file])).values()]
  const program = await createDataflowProgram(ts, programFiles)
  const bindings = createEffectBindings(program)
  const opts: EffectComposeOptions = { ...makePluginComposeOpts(ctx, ctx.cache ?? createVcCache()), ...(ctx.skipSmt !== undefined ? { skipSmt: ctx.skipSmt } : {}) }
  let ui = false
  for (const file of targetFiles) {
    if (!inScope(file.path, ctx.onlyFiles)) continue
    const sf = program.getSourceFile(file.path)
    if (sf === undefined) continue
    for (const pipeline of await extractFilePipelines(bindings, sf, file.path)) reportPipeline(out, pipeline, opts)
    for (const def of await extractUiDefinitions(bindings, sf)) {
      ui = true
      const location = `${file.path}:${def.line}`
      if (def.kind === "command") await reportCommand(out, bindings, def, location, opts)
      else if (def.kind === "stream") await reportStream(out, bindings, def, location, opts, ctx)
      else await reportQuery(out, bindings, def, location, opts)
      if (def.kind === "command" && def.implementation !== undefined) {
        const steps = await lowerEffectCallback(rootContext(bindings, sf), def.implementation, "effect")
        reportPipeline(
          out,
          { id: def.id, kind: "command", file: file.path, line: def.line, hasRunBoundary: false, steps, unsupportedOperators: collectUnsupportedOperators(steps) },
          opts
        )
      }
    }
  }
  if (ui)
    out.trustBoundary.push({
      surface: "Effect UI host and transport",
      reason: "The modeled Effect 4.2 API operators own dispatch grouping and cache entries. Stream transitions are conditional on transport outcomes in one open execution.",
      mitigation: "Use runtime tests to verify provider identity, transport outcomes, historical cleanup, and host invalidation.",
    })
  if (out.coveredRuleIds.has(EFFECT_LAYER_RULE) || out.coveredRuleIds.has(EFFECT_STREAM_GUARD_RULE))
    out.trustBoundary.push({
      surface: "Effect runtime contracts",
      reason: "Modeled resource constructors and finalizers use the standard Effect runtime and conforming host resource implementations.",
      mitigation: "Replay findings against the deployed Effect version and host.",
    })
  return out
}

export const effectFrameworkPlugin: FrameworkPlugin = {
  apiVersion: 1,
  id: "effect",
  displayName: "Effect UI",
  phase: "extract",
  packages: ["effect"],
  kernels: [
    { id: "effect/CommandConcurrency", moduleName: "EffectCommandConcurrency" },
    { id: "effect/StreamAndQuery", moduleName: "EffectStreamAndQuery" },
  ],
  rules: effectRules,
  cue: hasEffectCue,
  verify: verifyEffect,
}

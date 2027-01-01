import type { EffectCommandSpec, EffectUiReport, EffectUiSpec } from "../../effect/ui-types"
import type { RuleDiagnostic } from "../../kernel/types"
import type { ComposeKernelResult, KernelId } from "../../verify/kernel-compose"
import { runFrameworkKernel, type FrameworkComposeOptions } from "../compose-helpers"
import { commandKernelSource, type CommandModel } from "./command-model"
import { collectUnsupportedOperators, type EffectPipeline, type EffectStep } from "./ir"
import { lifecycleDafnySource, streamLifecycleGraph, STREAM_LIFECYCLE_RULE } from "./lifecycle-model"
import { buildEffectCacheKeySource, indexEffectCacheKeySamples, safeEffectIdent, type EffectQueryInput, type EffectStreamInput } from "./lower"
import { buildEffectPipelineSource, unsupportedSequentialOperations } from "./pipeline-lower"
import { queryEpochSource, queryKeySource } from "./query-model"

export type { EffectQueryInput, EffectStreamInput, EffectPipeline, EffectStep }
export type EffectComposeOptions = FrameworkComposeOptions & { readonly skipSmt?: boolean }

export interface EffectCommandInput extends EffectCommandSpec {
  readonly actions?: readonly string[]
  readonly steps?: readonly EffectStep[]
  /** The dispatch mode, encoded group, and optional update gate lowered from the actual issuing component. */
  readonly dispatcher?: Omit<CommandModel, "intended">
}

export interface EffectKernelObligation {
  readonly subject: string
  readonly ruleId: string
  readonly kind: "command" | "stream" | "infinite" | "query-cache-key" | "pipeline"
  readonly kernelId: KernelId
  readonly property: string
  readonly steps?: readonly EffectStep[]
  readonly unsupportedOperators?: readonly string[]
  readonly dafnySource?: string
  readonly result: ComposeKernelResult
  readonly diagnostic?: RuleDiagnostic
}
export interface EffectBayleafReport {
  readonly ok: boolean
  readonly name: string
  readonly obligations: readonly EffectKernelObligation[]
  readonly diagnostics: readonly RuleDiagnostic[]
  readonly baseReport?: EffectUiReport
}

type ObligationHead = Pick<EffectKernelObligation, "subject" | "ruleId" | "kind" | "kernelId" | "property" | "steps">
const kernelModule = (kernelId: KernelId): string => (kernelId === "effect/CommandConcurrency" ? "EffectCommandConcurrency" : "EffectStreamAndQuery")

export const inconclusiveEffect = (head: ObligationHead, reason: string, unsupportedOperators?: readonly string[]): EffectKernelObligation => ({
  ...head,
  ...(unsupportedOperators !== undefined ? { unsupportedOperators } : {}),
  result: {
    ok: false,
    status: "unknown",
    level: "unverified",
    kernelId: head.kernelId,
    kernelModule: kernelModule(head.kernelId),
    members: [],
    failedMembers: [],
    reason,
    durationMs: 0,
  },
  diagnostic: { ruleId: head.ruleId, severity: "inconclusive", location: head.subject, message: reason, proofLevel: "ast-pattern" },
})

export const composeEffectSource = async (head: ObligationHead, module: string, source: string, opts: EffectComposeOptions, violation: string): Promise<EffectKernelObligation> => {
  if (opts.skipSmt === true) return inconclusiveEffect(head, "Bayleaf verification was disabled for this invocation.")
  const result = await runFrameworkKernel(head.kernelId, module, source, head.ruleId, opts)
  const diagnostic: RuleDiagnostic | undefined = result.ok
    ? undefined
    : {
        ruleId: head.ruleId,
        severity: result.status === "refuted" ? "error" : "inconclusive",
        location: head.subject,
        message: result.status === "refuted" ? violation : (result.reason ?? `Bayleaf returned ${result.status}.`),
        proofLevel: result.status === "refuted" ? "smt-proved" : "ast-pattern",
      }
  return { ...head, result, dafnySource: source, ...(diagnostic !== undefined ? { diagnostic } : {}) }
}

/** Prove sequential typed-failure and environment obligations. Concurrent operators use the explicit Effect model. */
export const verifyEffectPipelineWithBayleaf = async (
  pipeline: EffectPipeline,
  opts: EffectComposeOptions = {},
  _extraErrorTags?: readonly string[]
): Promise<EffectKernelObligation> => {
  const ruleId = `screenproof/effect-kernel-pipeline-${pipeline.kind === "stream" ? "stream" : "effect"}`
  const property = `Sequential Effect "${pipeline.id}" typed errors and runtime services`
  const head: ObligationHead = { subject: pipeline.id, kind: "pipeline", kernelId: "effect/CommandConcurrency", ruleId, property, steps: pipeline.steps }
  const unsupported = [...new Set([...collectUnsupportedOperators(pipeline.steps), ...unsupportedSequentialOperations(pipeline)])]
  if (unsupported.length > 0) return inconclusiveEffect(head, `Sequential kernel has no transition for ${unsupported.join(", ")}.`, unsupported)
  const module = `EffectPipe_${safeEffectIdent(pipeline.id, "run")}`
  const lowered = buildEffectPipelineSource(pipeline, module)
  if (lowered.checks.length === 0) return inconclusiveEffect(head, "The sequence has no reachable typed-error or service obligation for the sequential kernel.")
  return composeEffectSource(head, module, lowered.source, opts, `The Effect has an uncovered obligation (${lowered.checks.join(", ")}).`)
}

/** Prove Command admission and cancellation decisions from the actual dispatch configuration. */
export const verifyEffectCommandWithBayleaf = async (cmd: EffectCommandInput, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const mode = cmd.concurrency
  const head: ObligationHead = {
    subject: cmd.id,
    kind: "command",
    kernelId: "effect/CommandConcurrency",
    ruleId: `screenproof/effect-kernel-command-${mode}`,
    property: `Command "${cmd.id}" ${mode} dispatch policy`,
    ...(cmd.steps !== undefined ? { steps: cmd.steps } : {}),
  }
  if (cmd.dispatcher === undefined) return inconclusiveEffect(head, "No extracted command dispatcher or update gate is available.")
  const module = `EffectCommand_${safeEffectIdent(cmd.id, "command")}`
  const source = commandKernelSource({ ...cmd.dispatcher, intended: mode }, module)
  if (source === undefined) return inconclusiveEffect(head, `Effect UI has no native ${mode} mode. Its application admission gate requires explicit state exploration.`)
  return composeEffectSource(head, module, source, opts, `Command runtime mode ${cmd.dispatcher.mode} does not enforce ${mode} for its dispatch group.`)
}

/** Verify an explicit flat lifecycle graph, using every modeled edge. */
export const verifyEffectStreamWithBayleaf = async (stream: EffectStreamInput, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const head: ObligationHead = {
    subject: stream.id,
    kind: "stream",
    kernelId: "effect/StreamAndQuery",
    ruleId: STREAM_LIFECYCLE_RULE,
    property: `StreamService "${stream.id}" lifecycle after disconnect, reconnect, and revocation`,
  }
  const model = stream.lifecycle ?? (stream.customStatechart !== undefined ? streamLifecycleGraph(stream.customStatechart, stream.roles) : undefined)
  if (model === undefined) return inconclusiveEffect(head, "No executable stream lifecycle graph is available.")
  const module = `EffectStream_${safeEffectIdent(stream.id, "stream")}`
  const source = lifecycleDafnySource(model, module)
  if (source === undefined) return inconclusiveEffect(head, "The lifecycle has hierarchy, opaque guards, invalid edges, or exceeds the graph bound.")
  return composeEffectSource(head, module, source, opts, `StreamService "${stream.id}" fails disconnect, reconnect, or terminal-revocation obligations.`)
}

/** Verify that distinct modeled filters cannot select one entry after an old page settles. */
export const verifyEffectInfiniteWithBayleaf = async (query: EffectQueryInput, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation> => {
  const head: ObligationHead = {
    subject: query.id,
    kind: "infinite",
    kernelId: "effect/StreamAndQuery",
    ruleId: "screenproof/effect-kernel-infinite-epoch",
    property: `InfiniteService "${query.id}" keeps late pages in the initiating filter's cache entry`,
  }
  if (query.encoding === undefined || query.encoding.fields.length === 0) return inconclusiveEffect(head, "No composable filter-key encoding with distinct inputs is available.")
  const module = `EffectEpoch_${safeEffectIdent(query.id, "pages")}`
  return composeEffectSource(
    head,
    module,
    queryEpochSource(query.encoding, module),
    opts,
    `A page requested for one filter can settle in the entry selected by a different filter in "${query.id}".`
  )
}

/** Prove the lowered Schema encoding, or the relation over a supplied finite parameter table. */
export const verifyEffectQueryCacheKeyWithBayleaf = async (query: EffectQueryInput, opts: EffectComposeOptions = {}): Promise<EffectKernelObligation | undefined> => {
  const indexed = indexEffectCacheKeySamples(query)
  const model = query.encoding
  const sampled = indexed !== undefined && indexed.keyIds.length >= 2
  if (model === undefined && !sampled && query.paramDimensions === undefined && query.paramSamples === undefined) return undefined
  const head: ObligationHead = {
    subject: query.id,
    kind: "query-cache-key",
    kernelId: "effect/StreamAndQuery",
    ruleId: "screenproof/effect-kernel-query-cache-key",
    property:
      model !== undefined
        ? `QueryService "${query.id}" encoded argument key separates distinct normalized inputs`
        : `QueryService "${query.id}" cache-key injectivity across ${indexed?.keyIds.length ?? 0} supplied inputs`,
  }
  if ((model === undefined || model.fields.length === 0) && !sampled)
    return inconclusiveEffect(
      head,
      indexed === undefined
        ? "The samples contain unsupported keys or parameters, or the key callback failed."
        : "No executable key encoding or distinct sample pairs are available."
    )
  const module = `EffectCacheKey_${safeEffectIdent(query.id, "query")}`
  const source = model !== undefined && model.fields.length > 0 ? queryKeySource(model, module) : buildEffectCacheKeySource(module, indexed!)
  return composeEffectSource(head, module, source, opts, `Distinct inputs can encode to the same cache key in "${query.id}".`)
}

export const verifyEffectSpecWithBayleaf = async (spec: EffectUiSpec, opts: EffectComposeOptions = {}): Promise<EffectBayleafReport> => {
  const obligations: EffectKernelObligation[] = []
  for (const command of spec.commands ?? []) obligations.push(await verifyEffectCommandWithBayleaf(command, opts))
  for (const stream of spec.streams ?? []) obligations.push(await verifyEffectStreamWithBayleaf(stream, opts))
  for (const query of spec.queries ?? []) {
    const key = await verifyEffectQueryCacheKeyWithBayleaf(query, opts)
    if (key !== undefined) obligations.push(key)
    if (query.kind === "infinite") obligations.push(await verifyEffectInfiniteWithBayleaf(query, opts))
  }
  const diagnostics = obligations.flatMap((o) => (o.diagnostic !== undefined ? [o.diagnostic] : []))
  return { ok: obligations.length > 0 && diagnostics.length === 0, name: spec.name, obligations, diagnostics }
}

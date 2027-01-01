// Dafny lowering helpers for Effect StreamService, InfiniteService, and QueryService cache-key verification.
import type { EffectQuerySpec, EffectStreamSpec } from "../../effect/ui-types"
import { stableStringify } from "../../effect/ui-types"

import { safeDafnyIdent } from "../compose-helpers"

export interface EffectStreamInput extends EffectStreamSpec {
  readonly bufferStrategy?: "bounded" | "unbounded"
  readonly backpressure?: "drop-oldest" | "drop-newest" | "suspend" | "none"
  readonly bufferCapacity?: number
  readonly finalizerSteps?: readonly string[]
}

export interface EffectQueryInput extends EffectQuerySpec {
  readonly keyDimensions?: readonly string[]
  readonly paramDimensions?: readonly string[]
}

export { safeDafnyIdent as safeEffectIdent }

const lowerStreamChart = (s: EffectStreamInput): { decl: string; ensures: string } => {
  const chart = s.customStatechart
  if (chart === undefined || chart.nodes.length === 0) return { decl: "", ensures: "" }
  const states = chart.nodes.slice(0, 12).map((n) => n.id)
  const syms = new Map(states.map((st, i) => [st, `SP_${safeDafnyIdent(st, `s${i}`)}`]))
  const revokedId = states.find((st) => /revok/i.test(st))
  const revSym = revokedId !== undefined ? syms.get(revokedId) : undefined
  const evs = [...new Set(chart.transitions.map((t) => t.event))].slice(0, 12)
  const evSyms = new Map(evs.map((e, i) => [e, `SE_${safeDafnyIdent(e, `e${i}`)}`]))
  if (evSyms.size === 0) evSyms.set("NOOP", "SE_NOOP")
  const stepLines = chart.transitions
    .slice(0, 32)
    .map((t) => {
      const f = syms.get(t.from)
      const to = syms.get(t.to)
      const ev = evSyms.get(t.event)
      return f && to && ev && f !== to ? `    if p == ${f} && ev == ${ev} then ${to}` : undefined
    })
    .filter((l): l is string => l !== undefined)
  const stepBody = stepLines.length === 0 ? "    p" : stepLines.join("\n").replace(/\n {4}if /g, "\n    else if ") + "\n    else p"
  const revEnsures = revSym !== undefined ? `\n    ensures forall ev: UserChartEvent :: UserChartStep(${revSym}, ev) == ${revSym}` : ""
  return {
    decl: `  datatype UserChartPhase = ${[...syms.values()].join(" | ")}\n  datatype UserChartEvent = ${[...evSyms.values()].join(" | ")}\n  function UserChartStep(p: UserChartPhase, ev: UserChartEvent): UserChartPhase\n  {\n${stepBody}\n  }`,
    ensures: revEnsures,
  }
}

export const buildEffectStreamSource = (s: EffectStreamInput, mod: string): string => {
  const revokedOk = s.handlesRevocationTerminal === true && s.reconnectAfterRevocation !== true
  const pauseBranch = s.handlesDisconnectPause ? "StreamState(Paused, s.lastSeq, s.chunksReceived)" : "s"
  const reconnectBranch = s.handlesReconnect ? "StreamState(Connecting, s.lastSeq, s.chunksReceived)" : "s"
  const revokedBranch = revokedOk ? "      case Revoked => s" : "      case Revoked => if e.Reconnect? then StreamState(Connecting, s.lastSeq, s.chunksReceived) else s"
  const hasBufferModel = s.bufferStrategy !== undefined || s.backpressure !== undefined || s.bufferCapacity !== undefined
  const boundedOk = s.bufferStrategy !== "unbounded" && s.backpressure !== "none"
  const cap = Math.max(1, s.bufferCapacity ?? 16)
  const bufferDecl = hasBufferModel ? `  function UserBufferPush(len: int): int\n  { ${boundedOk ? `if len < ${cap} then len + 1 else ${cap}` : "len + 1"} }` : ""
  const bufferEnsures = hasBufferModel ? `\n    ensures forall len: int :: 0 <= len <= ${cap} ==> UserBufferPush(len) <= ${cap}` : ""
  const hasFinalizer = s.finalizerSteps !== undefined
  const finalizerOk = (s.finalizerSteps?.length ?? 0) > 0
  const finDecl = hasFinalizer ? `  predicate UserFinalizerRunsOnRevoke(e: StreamEvent)\n  { ${finalizerOk ? "e.Revoke?" : "false"} }` : ""
  const finEnsures = hasFinalizer ? "\n    ensures UserFinalizerRunsOnRevoke(Revoke)" : ""
  const chart = lowerStreamChart(s)
  return `module ${mod} {
  import opened EffectStreamAndQuery

  function UserStreamStep(s: StreamState, e: StreamEvent): StreamState
  {
    match s.status {
${revokedBranch}
      case Streaming =>
        match e {
          case Disconnected => ${pauseBranch}
          case Revoke => StreamState(Revoked, s.lastSeq, s.chunksReceived)
          case DataChunk(n) => if n > s.lastSeq then StreamState(Streaming, n, s.chunksReceived + 1) else s
          case _ => s
        }
      case Paused =>
        match e {
          case Reconnect => ${reconnectBranch}
          case Revoke => StreamState(Revoked, s.lastSeq, s.chunksReceived)
          case _ => s
        }
      case _ => StepStream(s, e)
    }
  }
${bufferDecl}
${finDecl}
${chart.decl}

  lemma UserStreamLifecycleSafe(s: StreamState, e: StreamEvent, events: seq<StreamEvent>)
    requires ValidStream(s)
    ensures ValidStream(RunStreamTrace(s, events))
    ensures RunStreamTrace(s, events).lastSeq >= s.lastSeq
    ensures s.status == Revoked ==> UserStreamStep(s, e).status == Revoked
    ensures s.status == Streaming ==> UserStreamStep(s, Disconnected).status == Paused
    ensures s.status == Paused ==> UserStreamStep(s, Reconnect).status == Connecting${bufferEnsures}${finEnsures}${chart.ensures}
  {
    StreamTracePreservesInvariant(s, events);
    if s.status == Revoked { RevokedPermanentAcrossTrace(s, events); }
  }
}`
}

export const effectStreamFailureReason = (s: EffectStreamInput): string => {
  if (!s.handlesRevocationTerminal || s.reconnectAfterRevocation === true) {
    return "does not absorb revocation as a terminal state, allowing traffic or reconnection after access is revoked."
  }
  if (!s.handlesDisconnectPause) return "does not transition to a paused state when the stream disconnects."
  if (!s.handlesReconnect) return "does not provide a reconnect transition out of the paused state."
  if (s.bufferStrategy === "unbounded" || s.backpressure === "none") return "uses an unbounded stream buffer without a backpressure bound."
  if (s.finalizerSteps !== undefined && s.finalizerSteps.length === 0) return "does not run teardown finalizer steps when the stream is revoked."
  return "failed the stream lifecycle invariant."
}

export const buildEffectInfiniteSource = (q: EffectQueryInput, mod: string): string => {
  const changeBody = q.resetsPageOnKeyChange === true ? "ChangeFilter(st, newFilterId)" : "InfiniteState(st.activeEpoch, newFilterId, st.pages, st.seenIndices)"
  const mergeBody =
    q.dedupesPages !== false
      ? "MergePage(st, p)"
      : "if p.epoch == st.activeEpoch && p.pageIndex >= 0 then InfiniteState(st.activeEpoch, st.filterId, st.pages + [p], st.seenIndices + {p.pageIndex}) else st"
  return `module ${mod} {
  import opened EffectStreamAndQuery
  function UserChangeFilter(st: InfiniteState, newFilterId: int): InfiniteState { ${changeBody} }
  function UserMergePage(st: InfiniteState, p: Page): InfiniteState { ${mergeBody} }
  lemma UserInfiniteSafe(st: InfiniteState, events: seq<InfiniteEvent>, p: Page, fid: int)
    requires ValidInfinite(st)
    ensures ValidInfinite(RunInfiniteTrace(st, events))
    ensures RunInfiniteTrace(st, events).activeEpoch >= st.activeEpoch
    ensures UserChangeFilter(st, fid).activeEpoch > st.activeEpoch
    ensures UserChangeFilter(st, fid).pages == []
    ensures p.epoch != st.activeEpoch ==> UserMergePage(st, p) == st
    ensures ValidInfinite(UserMergePage(st, p))
  {
    InfiniteTracePreservesInvariant(st, events);
    FilterChangeResetsPages(st, fid);
    if p.epoch != st.activeEpoch { StaleEpochPageRejected(st, p); }
  }
}`
}

const TENANT_DIM_RE = /^(?:tenant|tenantId|org|orgId|workspace|workspaceId|account|accountId|userId)$/i

export interface IndexedParamSamples {
  readonly dims: readonly string[]
  readonly tenantDims: readonly string[]
  readonly dimValues: readonly (readonly number[])[]
  readonly keyIds: readonly number[]
}

const getOrAssignBucket = (buckets: Map<string, number>, keyText: string): number => {
  const existing = buckets.get(keyText)
  if (existing !== undefined) return existing
  const id = buckets.size
  buckets.set(keyText, id)
  return id
}

export const indexEffectCacheKeySamples = (q: EffectQueryInput): IndexedParamSamples => {
  const uniqueRows = new Map<string, { readonly param: Readonly<Record<string, unknown>>; readonly keyText: string }>()
  for (const sample of q.paramSamples ?? []) {
    uniqueRows.set(stableStringify(sample), { param: sample, keyText: stableStringify(q.cacheKey(sample)) })
  }
  const rows = [...uniqueRows.values()]
  const dimSet = new Set<string>(q.paramDimensions ?? [])
  for (const r of rows) for (const k of Object.keys(r.param)) dimSet.add(k)
  const dims = [...dimSet].sort().slice(0, 12)
  const tenantDims = dims.filter((d) => TENANT_DIM_RE.test(d))
  const valBuckets = dims.map(() => new Map<string, number>())
  const keyBuckets = new Map<string, number>()
  const dimValues = rows.map((r) => dims.map((d, di) => getOrAssignBucket(valBuckets[di]!, stableStringify(r.param[d]))))
  const keyIds = rows.map((r) => getOrAssignBucket(keyBuckets, r.keyText))
  return { dims, tenantDims, dimValues, keyIds }
}

export const buildEffectCacheKeySource = (mod: string, indexed: IndexedParamSamples): string => {
  const dimSyms = indexed.dims.map((d, i) => `D_${safeDafnyIdent(d, `d${i}`)}`)
  const keyLines = indexed.keyIds.map((kid, i) => `    ${i === 0 ? "if" : "else if"} sampleIdx == ${i} then ${kid}`).join("\n")
  const paramLines = indexed.dimValues
    .flatMap((vals, si) => vals.map((v, di) => `    if sampleIdx == ${si} && dim == ${dimSyms[di]} then ${v}`))
    .join("\n")
    .replace(/\n {4}if /g, "\n    else if ")
  const tenantSym = indexed.tenantDims.map((td) => dimSyms[indexed.dims.indexOf(td)]).filter((s): s is string => s !== undefined)
  const tenantPred =
    tenantSym.length > 0 ? `\n  predicate SameTenant(a: int, b: int)\n  { ${tenantSym.map((ts) => `UserParamValue(a, ${ts}) == UserParamValue(b, ${ts})`).join(" && ")} }` : ""
  const tenantEnsures = tenantSym.length > 0 ? "\n    ensures !SameTenant(a, b) ==> UserCacheKeyBucket(a) != UserCacheKeyBucket(b)" : ""
  return `module ${mod} {
  import opened EffectStreamAndQuery
  datatype ParamDim = ${dimSyms.join(" | ")}
  function UserParamValue(sampleIdx: int, dim: ParamDim): int
  {
${paramLines}
    else -1
  }
  function UserCacheKeyBucket(sampleIdx: int): int
  {
${keyLines}
    else -1
  }
  predicate SameParams(a: int, b: int)
  { forall d: ParamDim :: UserParamValue(a, d) == UserParamValue(b, d) }${tenantPred}
  lemma UserCacheKeyInjective(a: int, b: int)
    requires 0 <= a < ${indexed.keyIds.length} && 0 <= b < ${indexed.keyIds.length}
    ensures !SameParams(a, b) ==> UserCacheKeyBucket(a) != UserCacheKeyBucket(b)${tenantEnsures}
  {}
}`
}

export const buildEffectDimCoverageSource = (mod: string, q: EffectQueryInput): string => {
  const paramDims = [...new Set(q.paramDimensions ?? [])]
  const keyDims = new Set(q.keyDimensions ?? [])
  const syms = paramDims.map((d, i) => ({ raw: d, sym: `D_${safeDafnyIdent(d, `d${i}`)}` }))
  const cases = syms.map(({ raw, sym }) => `    case ${sym} => ${keyDims.has(raw)}`).join("\n")
  return `module ${mod} {
  import opened EffectStreamAndQuery
  datatype ParamDim = ${syms.map((s) => s.sym).join(" | ")}
  predicate DimIncludedInKey(d: ParamDim)
  { match d {\n${cases}\n  } }
  lemma UserQueryKeyCoversDims(d: ParamDim)
    ensures DimIncludedInKey(d)
  {}
}`
}

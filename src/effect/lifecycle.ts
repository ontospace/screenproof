// Executable stream lifecycle contracts shared by the browser adapter and compiler.
import { verifyStatechart } from "../statechart/verify"
import type { Statechart } from "../statechart/types"

export const STREAM_PAUSE_RULE = "screenproof/effect-stream-no-disconnect-pause"
export const STREAM_RECONNECT_RULE = "screenproof/effect-stream-no-reconnect"
export const STREAM_REVOKE_RULE = "screenproof/effect-stream-revocation-not-terminal"
export const STREAM_CHART_RULE = "screenproof/effect-stream-statechart"
export const STREAM_LIFECYCLE_RULE = "screenproof/effect-kernel-stream-lifecycle"
export const STREAM_RULES = [STREAM_PAUSE_RULE, STREAM_RECONNECT_RULE, STREAM_REVOKE_RULE, STREAM_CHART_RULE, STREAM_LIFECYCLE_RULE]

export interface StreamRoles {
  readonly streaming: string
  readonly paused: string
  readonly revoked: string
  readonly connecting: string
}
export interface StreamLifecycleModel {
  readonly chart: Statechart
  readonly roles: StreamRoles
}

export const DEFAULT_ROLES: StreamRoles = { connecting: "connecting", streaming: "streaming", paused: "paused", revoked: "revoked" }

export const streamLifecycleGraph = (chart: Statechart, roles: StreamRoles = DEFAULT_ROLES): StreamLifecycleModel | undefined =>
  chart.nodes.some((n) => n.id === roles.streaming) && chart.nodes.some((n) => n.id === roles.revoked) ? { chart, roles } : undefined

export interface LifecycleIssue {
  readonly ruleId: string
  readonly message: string
  readonly trace: readonly string[]
}

export const runLifecycleModel = (model: StreamLifecycleModel): { readonly issues: readonly LifecycleIssue[]; readonly incomplete: boolean } => {
  const { chart, roles } = model
  const report = verifyStatechart(chart)
  const issues: LifecycleIssue[] = []
  const inspect = (code: string, condition: boolean, message: string, trace: readonly string[]) => {
    if (!condition) issues.push({ ruleId: code, message, trace })
  }
  if (report.inconclusive || report.guardAbstracted) return { issues: [], incomplete: true }
  const reachable = new Set(report.reachableNodes)
  const edges = chart.transitions.filter((e) => reachable.has(e.from) && e.guard !== "false")
  const disconnect = edges.filter((e) => e.from === roles.streaming && e.event === "disconnect")
  const resumes = edges.filter((e) => e.from === roles.paused && e.event === "reconnect")
  const revoke = edges.filter((e) => e.event === "revoke")
  const escapes = edges.filter((e) => e.from === roles.revoked)
  inspect(
    STREAM_PAUSE_RULE,
    disconnect.length > 0 && disconnect.every((e) => e.to === roles.paused),
    "A disconnect can leave the stream without entering its paused state.",
    disconnect.map((e) => e.id)
  )
  inspect(
    STREAM_RECONNECT_RULE,
    resumes.some((e) => e.to === roles.streaming || e.to === roles.connecting),
    "No reconnect transition leads from the reachable paused state to a connecting or active stream.",
    resumes.map((e) => e.id)
  )
  inspect(
    STREAM_REVOKE_RULE,
    revoke.length > 0 && revoke.every((e) => e.to === roles.revoked) && escapes.length === 0,
    "A revocation can fail to terminate the stream or allow it to acquire a new connection.",
    [...revoke, ...escapes].map((e) => e.id)
  )
  for (const f of report.findings) issues.push({ ruleId: STREAM_CHART_RULE, message: f.message, trace: f.transitionIds ?? f.path ?? [] })
  for (const node of chart.nodes) {
    if (node.isTerminal !== true) continue
    const outgoing = edges.filter((edge) => edge.from === node.id)
    if (outgoing.length > 0)
      issues.push({ ruleId: STREAM_CHART_RULE, message: `A terminal lifecycle state "${node.id}" has reachable outgoing transitions.`, trace: outgoing.map((edge) => edge.id) })
  }
  return { issues, incomplete: false }
}

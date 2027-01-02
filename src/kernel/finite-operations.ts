import { verifySanitizer } from "../check/sanitizer"
import { verifyAgentTrace, type AgentTraceInput } from "../check/agent/index"
import { checkAlgebraLaws } from "../check/algebra/index"
import { verifyHeaderPolicies } from "../check/headers/index"
import { verifyI18nCatalogs } from "../check/i18n/index"
import { verifyEditLens, type EditLens } from "../check/lenses/index"
import { checkIframeSandbox, checkOutboundPostMessage } from "../check/postmessage/index"
import { verifyRouteTable } from "../check/routing/index"
import { verifySignalGraph } from "../check/signals/index"
import { verifyMonotonicPrefixFrames } from "../check/stream/index"
import { checkViewSoundness } from "../check/view/index"
import type { EngineReceipt } from "../receipt"

type FiniteRun = <R extends { readonly ok: boolean }>(input: unknown, report: R, count: number) => { readonly result: R; readonly receipt: EngineReceipt }

type AgentProperty = "dual-lattice-ifc" | "hitl-toctou" | "monotonic-privilege" | "citation-grounding"

const agentProjection = (input: AgentTraceInput, property: AgentProperty) => {
  switch (property) {
    case "dual-lattice-ifc":
      return { model: { ...input, events: [], claims: [] }, count: input.flows.length }
    case "hitl-toctou":
      return {
        model: { ...input, events: input.events.filter((e) => e.kind !== "privilege-change"), flows: [], claims: [] },
        count: input.events.filter((e) => e.kind === "action-exec" && e.privileged).length,
      }
    case "monotonic-privilege": {
      const events = input.events.filter((e) => e.kind === "privilege-change")
      return { model: { ...input, events, flows: [], claims: [] }, count: events.length }
    }
    case "citation-grounding":
      return { model: { ...input, flows: [], events: [] }, count: input.claims?.length ?? 0 }
  }
}

export const finiteOperations = (model: FiniteRun) => ({
  transducer: (input: Parameters<typeof verifySanitizer>[0]) => {
    const result = verifySanitizer(input)
    return model(["transducer", input, result], result, result.checkedCount)
  },
  agentTrace: (input: AgentTraceInput, property: AgentProperty) => {
    const scoped = agentProjection(input, property)
    return model(["agent", property, scoped.model], verifyAgentTrace(scoped.model), scoped.count)
  },
  view: (input: Parameters<typeof checkViewSoundness>[0]) => model(["view", input], checkViewSoundness(input), input.states.length),
  algebra: (input: Parameters<typeof checkAlgebraLaws>[0]) => {
    const result = checkAlgebraLaws(input)
    return model(["algebra", input, result], result, result.checkedLaws)
  },
  routes: (input: Parameters<typeof verifyRouteTable>[0]) => {
    const result = verifyRouteTable(input)
    return model(["routes", input], result, result.stateCount)
  },
  locales: (input: Parameters<typeof verifyI18nCatalogs>[0]) => {
    const result = verifyI18nCatalogs(input)
    return model(["locales", input, result.localeProfiles], result, result.checkedObligations)
  },
  signals: async (input: Parameters<typeof verifySignalGraph>[0]) => model(["signals", input], await verifySignalGraph(input), input.nodes.length),
  frames: (input: Parameters<typeof verifyMonotonicPrefixFrames>[0]) => model(["frames", input], verifyMonotonicPrefixFrames(input), Math.max(0, input.length - 1)),
  headers: (input: Parameters<typeof verifyHeaderPolicies>[0]) => model(["headers", input], verifyHeaderPolicies(input), input.length),
  messages: (input: Parameters<typeof checkOutboundPostMessage>[0]) => model(["messages", input], checkOutboundPostMessage(input), input.length),
  iframes: (input: Parameters<typeof checkIframeSandbox>[0]) => model(["iframes", input], checkIframeSandbox(input), input.length),
  lens: <S, V>(lens: EditLens<S, V>, sources: readonly S[], views: readonly V[]) => {
    const result = verifyEditLens(lens, sources, views)
    return model(["lens", lens.name, sources, views, result], result, result.checkedPairs)
  },
})

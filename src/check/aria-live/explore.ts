import { advance, canonical, clock, start, type Monitor } from "./monitor"
import type { AriaLiveAutomaton, AriaLiveEvent, AriaLiveFinding, AriaLiveLimits, AriaLivePolicy, AriaLiveReport, AriaLiveTransition } from "./index"

class Search {
  readonly findings: AriaLiveFinding[] = []
  checked = 0
  max = 0
  global = 0
  constructor(readonly graph: boolean) {}
  checkedEdge(result: ReturnType<typeof advance>) {
    this.checked++
    this.max = Math.max(this.max, result.localCount)
    this.global = Math.max(this.global, result.assertiveCount)
  }
  report(reason?: string, states?: number, saturated = false): AriaLiveReport {
    return {
      ok: reason === undefined && this.findings.every((f) => f.severity !== "error"),
      proofLevel: reason ? "unverified" : "model-checked",
      checkedEvents: this.checked,
      maxWindowCount: this.max,
      maxAssertiveWindowCount: this.global,
      findings: this.findings,
      ...(reason ? { inconclusive: true, reason } : {}),
      ...(states === undefined ? {} : { exploredStates: states }),
      ...(this.graph && saturated ? { saturated: true } : {}),
    }
  }
}
const valid = (event: string, mode?: string) => ["mount", "unmount", "tick", "announce"].includes(event) && (mode === undefined || ["assertive", "polite", "off"].includes(mode))

/** Check exactly the supplied trace with an open left window boundary. */
export const verifyAriaLiveTrace = (events: readonly AriaLiveEvent[], policy: AriaLivePolicy = {}): AriaLiveReport => {
  const search = new Search(false)
  try {
    const p = clock(
      events.map((e) => e.timeMs),
      policy
    )
    let state = start()
    let previous: bigint | undefined
    const trace: string[] = []
    for (const [index, event] of events.entries()) {
      const time = p.scale(event.timeMs)
      const regionId = event.kind === "tick" ? "*" : event.regionId
      const mode = "politeness" in event ? event.politeness : undefined
      if (!valid(event.kind, mode) || typeof regionId !== "string" || (event.kind === "announce" && typeof event.message !== "string"))
        return search.report("Malformed live-region event " + index)
      trace.push(regionId + "." + event.kind + "@" + event.timeMs + "ms")
      if (previous !== undefined && time < previous) {
        search.checked++
        search.findings.push({
          code: "non-monotonic-time",
          severity: "error",
          regionId,
          eventIndex: index,
          timeMs: event.timeMs,
          message: "Event " + index + " precedes the prior timestamp " + p.ms(previous) + "ms.",
          counterexample: trace.slice(-2).join(" -> "),
        })
        break
      }
      const result = advance(state, p, { ...event, event: event.kind }, regionId, time, index, true)
      search.checkedEdge(result)
      for (const f of result.findings) search.findings.push({ ...f, counterexample: trace.slice(-8).join(" -> ") })
      state = result.next
      previous = time
    }
    return search.report()
  } catch (error) {
    return search.report(String(error))
  }
}

interface Node {
  readonly state: Monitor
  readonly time: bigint
  readonly control: string
  readonly parent?: Node
  readonly incoming?: number
}
const pathOf = (node: Node, index: number) => {
  const path = [index]
  for (let cursor: Node | undefined = node; cursor?.incoming !== undefined; cursor = cursor.parent) path.push(cursor.incoming)
  return path.reverse()
}

/** Explore the reachable product of the control graph with the exact age
 * monitor. Cross-region transitions advance every clock. A selected region
 * limits local diagnostics, while the global assertive budget spans all IDs. */
export const verifyAriaLiveAutomaton = (automaton: AriaLiveAutomaton, regionId?: string, policy: AriaLivePolicy = {}, limits: AriaLiveLimits = {}): AriaLiveReport => {
  const search = new Search(true)
  const visited = new Set<string>()
  const reported = new Set<string>()
  try {
    const max = limits.maxStates ?? 50_000,
      edgeLimit = limits.maxTransitions ?? 1_000_000
    if (!Number.isSafeInteger(max) || max < 1 || !Number.isSafeInteger(edgeLimit) || edgeLimit < 1)
      return search.report("Live-region exploration requires positive finite state and edge limits.")
    const graph = new Map<string, { index: number; tx: AriaLiveTransition }[]>()
    for (const state of automaton.states) {
      if (typeof state !== "string" || graph.has(state)) return search.report("Invalid or repeated control state.")
      graph.set(state, [])
    }
    if (!graph.has(automaton.initial)) return search.report("Unknown initial control state.")
    const p = clock(
      automaton.transitions.map((t) => t.dtMs ?? 0),
      policy
    )
    for (const [index, tx] of automaton.transitions.entries()) {
      const from = graph.get(tx.from)
      if (
        !from ||
        !graph.has(tx.to) ||
        !valid(tx.event, tx.politeness) ||
        (tx.dtMs ?? 0) < 0 ||
        (tx.regionId !== undefined && typeof tx.regionId !== "string") ||
        (tx.message !== undefined && typeof tx.message !== "string")
      )
        return search.report("Invalid live-region transition " + index + ".")
      from.push({ index, tx })
    }
    const initial = { state: start(), time: 0n, control: automaton.initial }
    const frontier: Node[] = [initial]
    visited.add(canonical(initial.control, initial.state, initial.time, p))
    for (let i = 0; i < frontier.length; i++) {
      const node = frontier[i]!
      for (const { index, tx } of graph.get(node.control)!) {
        if (limits.signal?.aborted) return search.report("Live-region exploration was cancelled.", visited.size)
        if (search.checked >= edgeLimit) return search.report("Live-region transition limit reached.", visited.size)
        const time = node.time + p.scale(tx.dtMs ?? 0)
        const id = tx.regionId ?? regionId ?? "default"
        const result = advance(node.state, p, tx, id, time, index, false)
        search.checkedEdge(result)
        for (const issue of result.findings) {
          if (regionId !== undefined && regionId !== id && issue.code !== "assertive-storm") continue
          const key = JSON.stringify([issue.code, id, index])
          if (reported.has(key)) continue
          reported.add(key)
          const path = pathOf(node, index)
          const steps = path.map((n) => {
            const t = automaton.transitions[n]!
            return t.event + "(+" + (t.dtMs ?? 0) + "ms) " + t.to
          })
          search.findings.push({ ...issue, path, counterexample: [initial.control, ...steps].join(" -> ") })
        }
        const key = canonical(tx.to, result.next, time, p)
        if (visited.has(key)) continue
        if (visited.size >= max) return search.report("Live-region state limit reached.", visited.size)
        visited.add(key)
        frontier.push({ control: tx.to, time, state: result.next, parent: node, incoming: index })
      }
    }
    return search.report(undefined, visited.size, search.max > p.count || search.global > p.interrupts)
  } catch (error) {
    return search.report(String(error), visited.size)
  }
}

import type { TsSourceFile } from "../ast-utils"
import { induction, lowerLoop, type Induction, type LoopStudy } from "./float-loop"
import type { StatementHost } from "./float-stmt"

export type BlockedLoop = Pick<LoopStudy, "node" | "facts"> & { readonly gap: string }
export type LoopWork = { kind: "safety"; study: Induction } | { kind: "ranking"; study: LoopStudy | BlockedLoop; startup: boolean }

// A selected loop needs the full recurrence relation of every loop it
// entered, including a foreign call that never returned. The converse
// does not hold: a caller outside that loop only needs the induction
// facts that flow back to the selected code. Decide this at the end of
// the outermost loop, before lowering the rest of the module.
export const loopWork = (files: ReadonlySet<TsSourceFile>) => {
  const studies: LoopWork[] = []
  const batch: LoopStudy[] = []
  const finish = () => {
    const required = new Set<LoopStudy["facts"]>()
    for (const s of batch.toReversed()) {
      if (!files.has(s.node.getSourceFile()) && !required.has(s.facts)) continue
      required.add(s.facts)
      for (const child of s.nested) required.add(child)
    }
    // Preserve depth-first order. The facts objects are shared with
    // later checks and receive accepted invariants during discharge.
    for (const s of batch) {
      const gap = s.initial.gaps.values().next().value
      if (required.has(s.facts)) {
        const study = gap === undefined ? s : { node: s.node, facts: s.facts, gap }
        studies.push({ kind: "ranking", study, startup: s.initial.startupProjection !== undefined })
      } else if (gap === undefined && s.step.back.length && !s.writes.reasons.size && s.tracked.length) {
        studies.push({ kind: "safety", study: induction(s) })
      }
    }
    batch.length = 0
  }
  let depth = 0
  const lower = async (host: StatementHost, ...args: Parameters<StatementHost["loop"]>) => {
    depth++
    try {
      return await lowerLoop(host, batch, ...args)
    } finally {
      if (--depth === 0 && batch.length) finish()
    }
  }
  return { studies, lower }
}

import { ruleInfo, runSourceBatch, type LowerSources } from "../kernel/source-batch"
export { ruleInfo } from "../kernel/source-batch"
export type { SourceBatch } from "../kernel/source-batch"
export type { SourceInput, TextInput } from "../kernel/sources"
import { defineCompilerPlugin, type Analysis } from "../kernel/analysis"
import type { ScreenproofPlugin } from "../kernel/types"
import { RULE_METADATA, type RuleCatalogEntry } from "./metadata"

export const packs = (...names: readonly string[]): RuleCatalogEntry[] => RULE_METADATA.filter((r) => names.includes(r.pack))
export const rules = (...ids: readonly string[]): RuleCatalogEntry[] =>
  ids.map((id) => {
    const rule = RULE_METADATA.find((r) => r.id === id)
    if (!rule) throw new TypeError("Rule has no definition: " + id)
    return rule
  })

export const batch = (name: string, definitions: readonly RuleCatalogEntry[], phase: Analysis["phase"], run: Analysis["run"]): ScreenproofPlugin =>
  defineCompilerPlugin({ name: "@ontoapp/screenproof/" + name, version: "1.0.0", phase, rules: definitions.map(ruleInfo), run })

export const sourceBatch = (name: string, metadata: readonly RuleCatalogEntry[], phase: Analysis["phase"], run: LowerSources): ScreenproofPlugin =>
  batch(name, metadata, phase, async (opts) => runSourceBatch(opts, run))

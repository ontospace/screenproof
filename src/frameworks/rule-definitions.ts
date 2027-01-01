import { CORE_EXTRA_SPECS, type ExtraSpec } from "../standard/catalog-extra-core"
import { DEEP_A_EXTRA_SPECS } from "../standard/catalog-extra-deep-a"
import { DEEP_B_EXTRA_SPECS } from "../standard/catalog-extra-deep-b"
import type { FrameworkRuleSpec } from "./types"

const kernel = (pack: string, id: string, title: string, remediation: string): FrameworkRuleSpec => ({
  id: "screenproof/" + id,
  pack,
  title,
  remediation,
  category: "correctness",
  severity: "error",
  proofLevel: "smt-proved",
  needs: ["ast", "bayleaf"],
})
export const expoRules: readonly FrameworkRuleSpec[] = [
  kernel("expo", "expo-kernel-navigation", "Navigation actions must stay in the Expo route and tab model", "Use a declared route and a valid tab index."),
  kernel("expo", "expo-kernel-offline-sync", "Queued mutations respect replay and conflict policy", "Specify stable mutation identities and a conflict policy when reconnecting."),
]
export const exactRules: readonly FrameworkRuleSpec[] = [
  kernel("exact", "exact-kernel-machine", "Machine transitions remain inside the Exact state model", "Declare all target states and supply handlers for each reachable event."),
]
const fromTuple = ([id, pack, category, severity, proofLevel, needs, title, remediation, preset]: ExtraSpec): FrameworkRuleSpec => ({
  id,
  pack,
  title,
  remediation,
  category: category === "policy" ? "correctness" : category,
  severity: severity === "warn" || severity === "off" ? "warning" : severity,
  proofLevel,
  needs: needs as FrameworkRuleSpec["needs"],
  ...(preset ? { preset } : {}),
})
export const reactTreeRules = [...DEEP_A_EXTRA_SPECS, ...DEEP_B_EXTRA_SPECS].filter((tuple) => tuple[1] === "deep/react").map(fromTuple)
const effectMachine = (id: string, title: string, remediation: string): FrameworkRuleSpec => ({
  id: "screenproof/effect-kernel-" + id,
  pack: "effect",
  title,
  remediation,
  category: "correctness",
  severity: "error",
  proofLevel: "bounded-model-checked",
  needs: ["ast", "model-checker"],
})
export const effectRules: readonly FrameworkRuleSpec[] = [
  ...CORE_EXTRA_SPECS.filter((tuple) => tuple[1] === "effect").map(fromTuple),
  ...["effect", "stream"].map((kind) =>
    effectMachine("pipeline-" + kind, "Effect " + kind + " pipeline safety", "Check resource, concurrency and error handling in the composed pipeline.")
  ),
  kernel("effect", "effect-kernel-query-cache-key", "Effect queries separate cached inputs", "Include every input that affects the result in its cache key."),
  kernel("effect", "effect-kernel-command-queue", "Effect command queue policy", "Process each command in queue order."),
  ...["drop", "exhaust"].map((mode) => effectMachine("command-" + mode, "Effect command " + mode + " policy", "Ensure the command respects its declared concurrency policy.")),
]

import type { EffectQuerySpec, EffectStreamSpec } from "../../effect/ui-types"
import { safeDafnyIdent } from "../compose-helpers"
import type { EffectStep } from "./ir"
import type { StreamLifecycleModel, StreamRoles } from "./lifecycle-model"
import type { QueryKeyModel } from "./query-model"

export interface EffectStreamInput extends EffectStreamSpec {
  readonly steps?: readonly EffectStep[]
  readonly roles?: StreamRoles
  readonly lifecycle?: StreamLifecycleModel
  readonly bufferStrategy?: "bounded" | "unbounded"
  readonly backpressure?: "drop-oldest" | "drop-newest" | "suspend" | "none"
  readonly bufferCapacity?: number
  readonly finalizerSteps?: readonly string[]
}

export interface EffectQueryInput extends EffectQuerySpec {
  readonly steps?: readonly EffectStep[]
  readonly keyDimensions?: readonly string[]
  readonly paramDimensions?: readonly string[]
  readonly encoding?: QueryKeyModel
}

export { safeDafnyIdent as safeEffectIdent }

interface IndexedParamSamples {
  readonly keyIds: readonly number[]
}

// The explicit adapter supplies plain data, with structural equality on input
// records and their key arrays. Keep undefined, missing, null, and -0 distinct
// here. The automatic runtime extraction uses its actual Schema codec instead.
const dataKey = (value: unknown, visited = new Set<object>()): string => {
  if (value === undefined) return "undefined"
  if (value === null || typeof value === "boolean" || typeof value === "string") return JSON.stringify(value)
  if (typeof value === "number" && Number.isFinite(value)) return Object.is(value, -0) ? "-0" : String(value)
  if (typeof value !== "object" || visited.has(value)) throw new TypeError("Unsupported sample value")
  const next = new Set([...visited, value])
  if (Array.isArray(value)) {
    if (Array.from({ length: value.length }, (_, i) => i).some((i) => !Object.hasOwn(value, i))) throw new TypeError("Sparse sample array")
    return `[${value.map((part) => dataKey(part, next)).join(",")}]`
  }
  if (Object.getPrototypeOf(value) !== Object.prototype && Object.getPrototypeOf(value) !== null) throw new TypeError("Non-structural sample input")
  if (Object.getOwnPropertySymbols(value).length > 0) throw new TypeError("Symbol sample member")
  const props = Object.getOwnPropertyDescriptors(value)
  const entries = Object.keys(props)
    .sort()
    .map((key) => {
      const desc = props[key]!
      if (!("value" in desc)) throw new TypeError("Sample accessor")
      return `${JSON.stringify(key)}:${dataKey(desc.value, next)}`
    })
  return `{${entries.join(",")}}`
}

export const indexEffectCacheKeySamples = (query: EffectQueryInput): IndexedParamSamples | undefined => {
  if ((query.paramSamples?.length ?? 0) > 256) return undefined
  const inputs = new Map<string, number>()
  const outputs = new Map<string, number>()
  try {
    for (const input of query.paramSamples ?? []) {
      const args = dataKey(input)
      const a = dataKey(query.cacheKey(input))
      if (a !== dataKey(query.cacheKey(input))) return undefined
      const bucket = outputs.get(a) ?? outputs.size
      outputs.set(a, bucket)
      if (inputs.has(args) && inputs.get(args) !== bucket) return undefined
      inputs.set(args, bucket)
    }
  } catch {
    return undefined
  }
  return { keyIds: [...inputs.values()] }
}

export const buildEffectCacheKeySource = (module: string, indexed: IndexedParamSamples): string => `module ${module} {
  import opened EffectStreamAndQuery
  lemma UserSampleKeysSeparate(a: int, b: int)
    requires 0 <= a < ${indexed.keyIds.length} && 0 <= b < ${indexed.keyIds.length}
    ensures UserKeysSeparate([a], [b], [[${indexed.keyIds.join(", ")}][a]], [[${indexed.keyIds.join(", ")}][b]])
  {}
}`

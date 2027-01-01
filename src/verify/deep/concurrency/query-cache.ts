import { filterAsync, mapAsync } from "../../../lang/ts/async"
import type { SourceFile } from "../../../lang/ts"
import type { EngineReceipt, ProofLevel, ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript } from "../../ast-utils"
import { cacheMutation, evaluateKeySites } from "./cache-model"
import type { ConcurrencySmtOptions } from "./interleaving-z3"
import { certify, emptyEvidence, exploreSchedules, incomplete, observedLevel, type ModelFinding } from "./model-check"
import { ownNodes, propertyName, sourceModel, type SourceModel } from "./source"

export type QueryCacheFindingCode = "query-prefix-key-mismatch" | "optimistic-wholesale-rollback" | "optimistic-missing-cancel"
export type QueryCacheFinding = ModelFinding<QueryCacheFindingCode>
export interface QueryCacheOptions extends ConcurrencySmtOptions {
  readonly fileName?: string
  readonly sourceFile?: SourceFile
}
export interface QueryCacheReport {
  readonly ok: boolean
  readonly proofLevel: ProofLevel
  readonly checkedSites: number
  readonly findings: readonly QueryCacheFinding[]
  readonly proved: readonly ReceiptClaim[]
  readonly incomplete: readonly ReceiptFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

export type CacheKeySegment =
  | { readonly kind: "str"; readonly value: string }
  | { readonly kind: "num"; readonly value: number }
  | { readonly kind: "bool"; readonly value: boolean }
  | { readonly kind: "obj"; readonly fields: Readonly<Record<string, CacheKeySegment>> }
  | { readonly kind: "sym"; readonly name: string }
export interface QueryKeySite {
  readonly lib: "tanstack" | "swr"
  readonly api: string
  readonly line: number
  readonly segments: readonly CacheKeySegment[]
}
export interface CacheOpSite {
  readonly lib: "tanstack" | "swr"
  readonly api: "cancelQueries" | "invalidateQueries" | "removeQueries" | "resetQueries" | "mutate"
  readonly line: number
  readonly segments: readonly CacheKeySegment[]
}
export interface MutationSite {
  readonly lib: "tanstack" | "zustand"
  readonly line: number
  readonly hasCancel: boolean
  readonly cancelKeys: readonly (readonly CacheKeySegment[])[]
  readonly hasOptimisticWrite: boolean
  readonly capturesPrev: boolean
  readonly wholesaleRollback: boolean
  readonly functionalRollback: boolean
  readonly revalidatesOnError: boolean
  readonly label: string
}

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Cache scope and interleaving bound",
    reason:
      "Query selectors are paired with registered keys in the same cache and collection. Optimistic updates are explored with two distinct item IDs and one initially in-flight refetch.",
    mitigation: "Exercise application-specific merge semantics and non-serializable custom keys in integration tests.",
  },
]

const QUERY_APIS = new Set(["query.useQuery", "query.useInfiniteQuery", "query.useSuspenseQuery", "swr.useSWR", "swr.useSWRImmutable"])
const CACHE_OPS = new Set(["queryClient.cancelQueries", "queryClient.invalidateQueries", "queryClient.removeQueries", "queryClient.resetQueries", "swr.mutate"])
const PROPERTIES: Record<QueryCacheFindingCode, string> = {
  "query-prefix-key-mismatch": "The filter reaches the registered query",
  "optimistic-wholesale-rollback": "A failing mutation preserves the other mutation's committed item",
  "optimistic-missing-cancel": "An older refetch cannot overwrite the optimistic value",
}

export const verifyQueryCache = async function (source: string, opts: QueryCacheOptions = {}, shared?: SourceModel): Promise<QueryCacheReport> {
  const fileName = opts.fileName ?? "cache.tsx"
  const text = opts.sourceFile?.text ?? source
  const evidence = emptyEvidence<QueryCacheFindingCode>()
  const ts = shared?.ts ?? (await loadTypeScript())
  if (!ts) for (const code of Object.keys(PROPERTIES) as QueryCacheFindingCode[]) incomplete(evidence, fileName, code, 1, "TypeScript compiler is unavailable.")
  if (ts) {
    const model = shared ?? (await sourceModel(ts, fileName, text))
    const calls = await mapAsync(await filterAsync(model.calls, model.reachable), async (call) => ({ call, name: (await model.api(call.expression)) ?? "" }))
    const queries = calls.filter(({ name }) => QUERY_APIS.has(name))
    for (const { call, name } of calls) {
      const line = model.line(call)
      const check = (run: Awaited<ReturnType<typeof exploreSchedules>>, code: QueryCacheFindingCode, bound: string, level?: ProofLevel) =>
        certify(evidence, run, { line, code, property: PROPERTIES[code], bound }, { fileName, source: text }, level)
      if (CACHE_OPS.has(name)) {
        const swr = name === "swr.mutate"
        for (const query of queries.filter((site) => site.name.startsWith("swr.") === swr)) {
          check(
            await exploreSchedules(async () => evaluateKeySites(model, query.call, call, swr), opts.signal),
            "query-prefix-key-mismatch",
            "Serialized keys in the same collection",
            "static-ir-proved"
          )
        }
      } else if (name === "query.useMutation") {
        const arg = call.arguments[0]
        const options = arg ? await model.expression(arg) : undefined
        const callbacks =
          options && ts.isObjectLiteralExpression(options)
            ? options.properties.flatMap((prop) => {
                const member = propertyName(ts, prop.name!)
                return member && ["onMutate", "onError", "onSuccess"].includes(member) ? [prop] : []
              })
            : undefined
        if (callbacks?.length === 0) continue
        const run = await exploreSchedules(async () => cacheMutation(model, call, "tanstack"), opts.signal)
        if (callbacks === undefined || callbacks.some((prop) => propertyName(ts, prop.name!) === "onError"))
          check(run, "optimistic-wholesale-rollback", "Two distinct mutation IDs with one successful and one failed mutation")
        check(run, "optimistic-missing-cancel", "One older in-flight refetch and two optimistic mutations")
      } else if (name === "zustand.create") {
        const factory = await model.fn(call.arguments[0])
        if (!factory) continue
        for (const fn of model.functions) {
          if (fn === factory || fn.getStart() < factory.getStart() || fn.end > factory.end) continue
          if (!(await ownNodes(model, fn)).some(ts.isAwaitExpression)) continue
          const nameNode = fn.name ?? (ts.isPropertyAssignment(fn.parent) ? fn.parent.name : undefined)
          const action = nameNode ? propertyName(ts, nameNode) : undefined
          if (action === undefined) continue
          check(
            await exploreSchedules(async () => cacheMutation(model, call, "zustand", action), opts.signal),
            "optimistic-wholesale-rollback",
            "Two distinct overlapping store operations"
          )
        }
      }
    }
  }
  return {
    ok: evidence.findings.length === 0 && evidence.incomplete.length === 0,
    proofLevel: observedLevel(evidence),
    checkedSites: evidence.checked,
    findings: evidence.findings,
    incomplete: evidence.incomplete,
    proved: evidence.proved,
    receipts: evidence.receipts,
    trustBoundary: TRUST_BOUNDARY,
  }
}

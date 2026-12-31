// lemmascript-exempt(io-adapter): Deduplicates and batches React tree Dafny kernel obligations into one Bayleaf call per kernel.
import type { EngineReceipt } from "../../../receipt"
import type { ComposeKernelResult, KernelId } from "../../kernel-compose"
import { isKernelActive, runKernelObligations, uniqueModuleName } from "./bayleaf-lower"
import type { ReactTreeDeepFinding, ReactTreeDeepOptions } from "./index"

const KERNEL_IMPORT: Readonly<Record<string, string>> = {
  "react/ExternalStore": "ReactExternalStore",
  "react/UpdateQueue": "ReactUpdateQueue",
  "react/TransitionsSuspense": "ReactTransitionsSuspense",
  "react/RenderCommit": "ReactRenderCommit",
  "react/ReconcileHydration": "ReactReconcileHydration",
}

const isKernelResActive = (res: ReturnType<SharedKernelBatch["resultOf"]>): boolean => res !== undefined && isKernelActive(res)
const receiptOf = (res: ReturnType<SharedKernelBatch["resultOf"]>): EngineReceipt[] => (res?.receipt !== undefined ? [res.receipt] : [])
const markSmtIf = (findings: readonly ReactTreeDeepFinding[], active: boolean): ReactTreeDeepFinding[] =>
  active ? findings.map((f) => ({ ...f, level: "smt-proved" as const })) : [...findings]
export { isKernelResActive, markSmtIf, receiptOf }

export interface KernelLemmaBatch {
  readonly bySig: Map<string, { readonly id: string; readonly emit: (id: string) => string }>
  add(sig: string, prefix: string, emit: (id: string) => string): string
  entries(): readonly string[]
}

export const createLemmaBatch = (): KernelLemmaBatch => {
  const bySig = new Map<string, { readonly id: string; readonly emit: (id: string) => string }>()
  return {
    bySig,
    add(sig, prefix, emit) {
      const hit = bySig.get(sig)
      if (hit !== undefined) return hit.id
      const id = `${prefix}_${bySig.size}`
      bySig.set(sig, { id, emit })
      return id
    },
    entries() {
      const out: string[] = []
      bySig.forEach((v) => out.push(v.emit(v.id)))
      return out
    },
  }
}

export interface SharedKernelBatch {
  forKernel(kernelId: KernelId): KernelLemmaBatch
  flush(opts: ReactTreeDeepOptions): Promise<void>
  resultOf(kernelId: KernelId): ComposeKernelResult | undefined
}

const flushOneKernel = async (kernelId: KernelId, batch: KernelLemmaBatch, opts: ReactTreeDeepOptions): Promise<ComposeKernelResult | undefined> => {
  if (batch.bySig.size === 0) return undefined
  const body = batch.entries().join("\n")
  const modName = uniqueModuleName("UserBatch", `${kernelId}:${body}`)
  const imp = KERNEL_IMPORT[kernelId] ?? "ReactRenderCommit"
  const src = `module ${modName} {\n  import opened ${imp}\n${body}\n}`
  return runKernelObligations(kernelId, modName, src, `${modName}.dfy`, opts)
}

/** Create a shared per-kernel batch collector that executes at most one Bayleaf invocation per unique kernel. */
export const createSharedKernelBatch = (): SharedKernelBatch => {
  const kernels = new Map<KernelId, KernelLemmaBatch>()
  const results = new Map<KernelId, ComposeKernelResult>()
  return {
    forKernel(kernelId) {
      let b = kernels.get(kernelId)
      if (b === undefined) {
        b = createLemmaBatch()
        kernels.set(kernelId, b)
      }
      return b
    },
    async flush(opts) {
      const jobs: Promise<void>[] = []
      kernels.forEach((batch, kernelId) => {
        jobs.push(
          flushOneKernel(kernelId, batch, opts).then((res) => {
            if (res !== undefined) results.set(kernelId, res)
          })
        )
      })
      await Promise.all(jobs)
    },
    resultOf(kernelId) {
      return results.get(kernelId)
    },
  }
}

export const pushMeta = <T>(map: Map<string, T[]>, id: string, meta: T): void => {
  const list = map.get(id)
  if (list !== undefined) list.push(meta)
  else map.set(id, [meta])
}

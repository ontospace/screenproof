import { runTreePass } from "./pass"
import type { runKernelObligations } from "./bayleaf-lower"
import { checkConcurrentUse } from "./concurrent-promises"
import type { ReactTreeCheckResult, ReactTreeDeepOptions, ReactTreeSourceFile } from "./index"
import { checkOptimistic } from "./optimistic-model"
import { checkTearing } from "./tearing-model"

export const verifyConcurrent = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> =>
  runTreePass(
    files,
    opts,
    "concurrent",
    [
      "concurrent-optimistic-rollback-clobber",
      "concurrent-store-tearing",
      "concurrent-use-promise-livelock",
      "concurrent-use-missing-suspense",
      "concurrent-use-missing-error-boundary",
    ],
    async (source, evidence) => {
      const queries = new Map<string, ReturnType<typeof runKernelObligations>>()

      for (const path of source.paths) {
        for (const fiber of path.fibers) {
          await checkConcurrentUse(fiber, evidence, opts)
          await checkOptimistic(fiber, evidence, opts)
        }
        await checkTearing(path, evidence, opts, queries)
      }
    }
  )

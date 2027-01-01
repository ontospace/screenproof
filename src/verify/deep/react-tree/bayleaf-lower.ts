import { proveAgainstFrameworkKernel, type ComposeKernelResult, type KernelId } from "../../kernel-compose"
import type { ReactTreeDeepOptions } from "./index"

export const uniqueModuleName = (prefix: string, file: string): string => {
  let hash = 2166136261
  for (let i = 0; i < file.length; i += 1) hash = Math.imul(hash ^ file.charCodeAt(i), 16777619)
  return `${prefix}_${(hash >>> 0).toString(16)}`
}

const optFields = (opts: ReactTreeDeepOptions) => ({
  ...(opts.z3Path !== undefined ? { z3Path: opts.z3Path } : {}),
  ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
  ...(opts.signal !== undefined ? { signal: opts.signal } : {}),
})

export const runKernelObligations = async (
  kernelId: KernelId,
  userModuleName: string,
  userModuleSource: string,
  fileName: string,
  opts: ReactTreeDeepOptions,
  ruleId = `screenproof/react-kernel/${kernelId}/${userModuleName}`
): Promise<ComposeKernelResult> =>
  proveAgainstFrameworkKernel({
    kernelId,
    userModuleName,
    userModuleSource,
    fileName,
    ruleId,
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    ...optFields(opts),
  })

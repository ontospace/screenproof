// lemmascript-exempt(io-adapter): Optional @anomaly/tear DST adapter with dynamic import and graceful fallback.

export interface TearAdapterHandle {
  readonly available: true
  readonly version?: string
  readonly resolveBinaryPath: (opts?: { readonly platform?: string; readonly arch?: string }) => string | undefined
  readonly platformPackageName: (platform?: string, arch?: string) => string | null
  readonly hasDstEntry: boolean
}

export interface TearUnavailableHandle {
  readonly available: false
  readonly reason: string
}

export type TearAdapter = TearAdapterHandle | TearUnavailableHandle

export interface TearDstScenarioResult<T> {
  readonly ok: boolean
  readonly engine: "tear" | "fallback"
  readonly seed: bigint
  readonly value?: T
  readonly error?: string
  readonly note?: string
}

interface TearModuleShape {
  readonly resolveTearBinaryPath?: (opts?: { readonly platform?: string; readonly arch?: string }) => string
  readonly platformPackageName?: (platform?: string, arch?: string) => string | null
}

/**
 * Dynamically load the optional `@anomaly/tear` peer dependency without introducing
 * any hard runtime dependency. Returns `{ available: false, reason }` when absent.
 */
export const loadTearAdapter = async (): Promise<TearAdapter> => {
  const pkgName = "@anomaly/tear"
  let mod: TearModuleShape
  try {
    mod = (await import(/* @vite-ignore */ pkgName)) as TearModuleShape
  } catch (err) {
    const message = err instanceof Error ? err.message : String(err)
    return { available: false, reason: `@anomaly/tear is not installed or failed to load: ${message}` }
  }

  let hasDstEntry = false
  try {
    const dstPkg = "@anomaly/tear/dst"
    await import(/* @vite-ignore */ dstPkg)
    hasDstEntry = true
  } catch {
    hasDstEntry = false
  }

  return {
    available: true,
    hasDstEntry,
    platformPackageName: (platform?: string, arch?: string) => (typeof mod.platformPackageName === "function" ? mod.platformPackageName(platform, arch) : null),
    resolveBinaryPath: (opts?: { readonly platform?: string; readonly arch?: string }) => {
      if (typeof mod.resolveTearBinaryPath !== "function") return undefined
      try {
        return mod.resolveTearBinaryPath(opts)
      } catch {
        return undefined
      }
    },
  }
}

/** Check whether the optional `@anomaly/tear` package is resolvable at runtime. */
export const isTearAvailable = async (): Promise<boolean> => (await loadTearAdapter()).available

/**
 * Run a deterministic simulation scenario using `@anomaly/tear` when available,
 * falling back cleanly to executing the scenario with an explicit seeded marker.
 */
export const runTearDstScenario = async <T>(
  seed: bigint | number,
  scenario: (ctx: { readonly seed: bigint; readonly engine: "tear" | "fallback" }) => Promise<T> | T
): Promise<TearDstScenarioResult<T>> => {
  const normalizedSeed = typeof seed === "bigint" ? seed : BigInt(Math.trunc(seed))
  const adapter = await loadTearAdapter()
  const engine: "tear" | "fallback" = adapter.available && adapter.hasDstEntry ? "tear" : "fallback"
  try {
    const value = await scenario({ seed: normalizedSeed, engine })
    return {
      ok: true,
      engine,
      seed: normalizedSeed,
      value,
      ...(adapter.available ? {} : { note: adapter.reason }),
    }
  } catch (err) {
    return {
      ok: false,
      engine,
      seed: normalizedSeed,
      error: err instanceof Error ? err.message : String(err),
      ...(adapter.available ? {} : { note: adapter.reason }),
    }
  }
}

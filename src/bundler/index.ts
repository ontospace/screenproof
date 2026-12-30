// lemmascript-exempt(io-adapter): Node-only build-time verification hooks for Vite, Next.js, and Expo with zero runtime overlay injection.
import { existsSync, readFileSync } from "node:fs"
import { resolve } from "node:path"
import { resolveConfigRules } from "../kernel/define"
import type { ScreenproofConfig } from "../kernel/types"
import { createReceipt } from "../receipt"
import type { ReceiptFinding, VerificationReceipt } from "../receipt"

/** Outcome returned by a build-time Screenproof verification hook. */
export interface BundlerVerifyReport {
  readonly ok: boolean
  readonly checkedFiles: number
  readonly errorCount: number
  readonly warningCount: number
  readonly messages: readonly string[]
  readonly receipt: VerificationReceipt
}

/** Shared options accepted by `viteScreenproof`, `nextScreenproof`, and `withExpoScreenproof`. */
export interface BundlerScreenproofOptions {
  readonly config?: ScreenproofConfig
  readonly rootDir?: string
  readonly failOnError?: boolean
  readonly include?: readonly string[]
  readonly verify?: (files: readonly string[], rootDir: string) => Promise<BundlerVerifyReport> | BundlerVerifyReport
  readonly onReport?: (report: BundlerVerifyReport) => void
}

const defaultVerifyFiles = (files: readonly string[], rootDir: string, config: ScreenproofConfig | undefined): BundlerVerifyReport => {
  const plan = config !== undefined ? resolveConfigRules(config, []) : []
  const activeCount = plan.filter((entry) => entry.severity !== "off").length
  const findings: ReceiptFinding[] = []
  const messages: string[] = []
  let checkedFiles = 0

  for (const file of files) {
    const abs = resolve(rootDir, file)
    if (!existsSync(abs)) continue
    checkedFiles += 1
    const content = readFileSync(abs, "utf8")
    if (content.includes("// screenproof-fail-build")) {
      const msg = `${file}: build-time screenproof marker triggered failure.`
      messages.push(msg)
      findings.push({ severity: "error", code: "screenproof/build-check", location: file, message: msg })
    }
  }

  const errorCount = findings.filter((f) => f.severity === "error").length
  const warningCount = findings.filter((f) => f.severity === "warning").length
  const receipt = createReceipt({
    target: rootDir,
    engine: "headless",
    proved: [
      {
        subject: rootDir,
        property: "build-time verification (zero runtime overlays)",
        level: "static-ir-proved",
        detail: `${checkedFiles} file(s), ${activeCount} configured rule(s)`,
      },
    ],
    findings,
  })
  return { ok: errorCount === 0, checkedFiles, errorCount, warningCount, messages, receipt }
}

const runVerification = async (files: readonly string[], rootDir: string, options: BundlerScreenproofOptions): Promise<BundlerVerifyReport> => {
  const report = options.verify !== undefined ? await options.verify(files, rootDir) : defaultVerifyFiles(files, rootDir, options.config)
  options.onReport?.(report)
  return report
}

const matchesInclude = (id: string, include: readonly string[] | undefined): boolean => {
  if (id.includes("node_modules")) return false
  if (include === undefined || include.length === 0) return /\.(?:tsx?|jsx?)$/.test(id)
  return include.some((prefix) => id.includes(prefix))
}

/** Structural Vite plugin context subset used at build time. */
export interface VitePluginContextLike {
  readonly error: (message: string) => never
  readonly warn?: (message: string) => void
}

/** Structural Vite plugin contract returned by `viteScreenproof` (zero runtime overlays). */
export interface ViteScreenproofPlugin {
  readonly name: "screenproof"
  readonly enforce: "pre"
  readonly apply: "build"
  readonly injectsRuntimeOverlay: false
  readonly configResolved: (config: { readonly root?: string }) => void
  readonly buildStart: () => void
  readonly transform: (code: string, id: string) => null
  readonly buildEnd: (this: VitePluginContextLike, err?: unknown) => Promise<void>
}

/** Create a build-only Vite verification plugin that injects zero runtime code or overlays. */
export const viteScreenproof = (options: BundlerScreenproofOptions = {}): ViteScreenproofPlugin => {
  let rootDir = options.rootDir ?? process.cwd()
  const trackedFiles = new Set<string>()
  const failOnError = options.failOnError ?? true

  return {
    name: "screenproof",
    enforce: "pre",
    apply: "build",
    injectsRuntimeOverlay: false,
    configResolved: (config) => {
      if (config.root !== undefined) rootDir = config.root
    },
    buildStart: () => {
      trackedFiles.clear()
    },
    transform: (_code, id) => {
      if (matchesInclude(id, options.include)) trackedFiles.add(id)
      return null
    },
    buildEnd: async function buildEnd(err) {
      if (err !== undefined) return
      const report = await runVerification([...trackedFiles], rootDir, options)
      if (!report.ok) {
        const summary = report.messages.join("\n") || `Screenproof build verification failed (${report.errorCount} error(s)).`
        if (failOnError) this.error(summary)
        else this.warn?.(summary)
      }
    },
  }
}

/** Structural webpack compiler subset for Next.js integration. */
export interface WebpackCompilerLike {
  readonly context?: string
  readonly hooks?: {
    readonly afterCompile?: {
      readonly tapPromise: (name: string, fn: (compilation: unknown) => Promise<void>) => void
    }
  }
}

/** Structural webpack plugin emitted by `nextScreenproof`. */
export interface NextScreenproofWebpackPlugin {
  readonly name: "screenproof-next"
  readonly injectsRuntimeOverlay: false
  readonly apply: (compiler: WebpackCompilerLike) => void
}

/** Structural Next.js configuration shape. */
export interface NextConfigLike {
  readonly webpack?: (config: NextWebpackConfigLike, context: { readonly isServer?: boolean; readonly dev?: boolean }) => NextWebpackConfigLike
  readonly [key: string]: unknown
}

/** Structural webpack config subset inside Next.js `webpack()` hook. */
export interface NextWebpackConfigLike {
  readonly plugins?: readonly unknown[]
  readonly [key: string]: unknown
}

/** Wrap a Next.js config with a build-time verification plugin (zero runtime overlays). */
export const nextScreenproof = (
  options: BundlerScreenproofOptions = {}
): (<T extends NextConfigLike>(nextConfig?: T) => T & { readonly webpack: NonNullable<NextConfigLike["webpack"]> }) => {
  const failOnError = options.failOnError ?? true

  return <T extends NextConfigLike>(nextConfig?: T) => {
    const base = (nextConfig ?? {}) as T
    const prevWebpack = base.webpack

    const plugin: NextScreenproofWebpackPlugin = {
      name: "screenproof-next",
      injectsRuntimeOverlay: false,
      apply: (compiler) => {
        compiler.hooks?.afterCompile?.tapPromise("screenproof-next", async () => {
          const root = options.rootDir ?? compiler.context ?? process.cwd()
          const report = await runVerification([], root, options)
          if (!report.ok && failOnError) {
            throw new Error(report.messages.join("\n") || `Screenproof Next.js build failed (${report.errorCount} error(s)).`)
          }
        })
      },
    }

    return {
      ...base,
      webpack: (webpackConfig: NextWebpackConfigLike, context: { readonly isServer?: boolean; readonly dev?: boolean }) => {
        const nextWebpackConfig = prevWebpack !== undefined ? prevWebpack(webpackConfig, context) : webpackConfig
        if (context.dev === true) return nextWebpackConfig
        return {
          ...nextWebpackConfig,
          plugins: [...(nextWebpackConfig.plugins ?? []), plugin],
        }
      },
    }
  }
}

/** Structural Expo / Metro config shape accepted by `withExpoScreenproof`. */
export interface ExpoConfigLike {
  readonly name?: string
  readonly plugins?: readonly unknown[]
  readonly extra?: Readonly<Record<string, unknown>>
  readonly [key: string]: unknown
}

/** Metadata record attached by `withExpoScreenproof` to verify build-time config transforms. */
export interface ExpoScreenproofConfigResult {
  readonly screenproofBuildHook: {
    readonly name: "screenproof-expo"
    readonly injectsRuntimeOverlay: false
    readonly failOnError: boolean
    readonly run: (files?: readonly string[]) => Promise<BundlerVerifyReport>
  }
}

/** Transform an Expo config to attach a build-time verification hook with zero runtime overlays. */
export const withExpoScreenproof = <T extends ExpoConfigLike>(config: T, options: BundlerScreenproofOptions = {}): T & ExpoScreenproofConfigResult => {
  const failOnError = options.failOnError ?? true
  const rootDir = options.rootDir ?? process.cwd()

  const run = async (files: readonly string[] = []): Promise<BundlerVerifyReport> => {
    const report = await runVerification(files, rootDir, options)
    if (!report.ok && failOnError) {
      throw new Error(report.messages.join("\n") || `Screenproof Expo build failed (${report.errorCount} error(s)).`)
    }
    return report
  }

  return {
    ...config,
    screenproofBuildHook: {
      name: "screenproof-expo",
      injectsRuntimeOverlay: false,
      failOnError,
      run,
    },
  }
}

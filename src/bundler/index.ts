// Node-only build-time verification hooks for Vite, Next.js, and Expo with no runtime overlay injection.
import { existsSync, readdirSync, readFileSync, statSync } from "node:fs"
import { isAbsolute, join, relative, resolve } from "node:path"
import { loadScreenproofConfig } from "../config/load"
import { matchGlob, resolveConfigRules, resolveFileRuleSeverities } from "../kernel/define"
import { runRules } from "../kernel/runner"
import type { ProjectSnapshot, ScreenproofConfig } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import { createReceipt } from "../receipt"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem, VerificationReceipt } from "../receipt"
import { runFormalVerifiers } from "../verify/formal-verifiers"
import { verifyProject } from "../verify/runner"

const SKIP_DIRS = new Set(["node_modules", ".git", ".next", "dist", "build", "out", "coverage", ".screenproof-cache", ".expo"])
const SOURCE_EXT_RE = /\.(?:tsx?|jsx?|mts|cts|mjs|cjs)$/
const NEXT_SOURCE_DIRS = ["src", "app", "pages"] as const
const EXPO_SOURCE_DIRS = ["src", "app", "pages", "components", "screens"] as const
const EXPO_ROOT_FILES = ["App.tsx", "App.jsx", "App.ts", "App.js", "index.tsx", "index.jsx", "index.ts", "index.js"] as const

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
  readonly failOnWarning?: boolean
  readonly skipSmt?: boolean
  readonly include?: readonly string[]
  readonly verify?: (files: readonly string[], rootDir: string) => Promise<BundlerVerifyReport> | BundlerVerifyReport
  readonly onReport?: (report: BundlerVerifyReport) => void
}

const matchesInclude = (id: string, include: readonly string[] | undefined): boolean => {
  if (id.includes("node_modules")) return false
  if (include === undefined || include.length === 0) return SOURCE_EXT_RE.test(id)
  return include.some((prefix) => id.includes(prefix))
}

const scanSourceDirs = (rootDir: string, dirs: readonly string[], include: readonly string[] | undefined, rootCandidates: readonly string[] = []): string[] => {
  const out = new Set<string>()
  const visit = (dir: string): void => {
    let entries
    try {
      entries = readdirSync(dir, { withFileTypes: true }).sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0))
    } catch {
      return
    }
    for (const entry of entries) {
      const full = join(dir, entry.name)
      if (entry.isDirectory()) {
        if (!SKIP_DIRS.has(entry.name)) visit(full)
        continue
      }
      if (!entry.isFile()) continue
      const rel = relative(rootDir, full).replaceAll("\\", "/")
      if (matchesInclude(rel, include)) out.add(rel)
    }
  }
  for (const name of dirs) {
    const abs = join(rootDir, name)
    if (existsSync(abs) && statSync(abs).isDirectory()) visit(abs)
  }
  for (const rel of rootCandidates) {
    const abs = join(rootDir, rel)
    if (existsSync(abs) && statSync(abs).isFile() && matchesInclude(rel, include)) out.add(rel)
  }
  return [...out]
}

const detectDeps = (rootDir: string): Record<string, string> => {
  const pkgPath = join(rootDir, "package.json")
  if (!existsSync(pkgPath)) return {}
  try {
    const pkg = JSON.parse(readFileSync(pkgPath, "utf8")) as {
      readonly dependencies?: Record<string, string>
      readonly devDependencies?: Record<string, string>
    }
    return { ...pkg.dependencies, ...pkg.devDependencies }
  } catch {
    return {}
  }
}

const NESTED_FW_DEPS = ["next", "expo", "react-native", "astro"] as const
const MAX_NESTED_DEP_DEPTH = 2
const NESTED_SKIP_DIRS = new Set([...SKIP_DIRS, ".claude", ".worktrees", ".cache", ".turbo", "fixtures", "e2e", "test", "tests", "__tests__"])

const detectNestedFwDeps = (rootDir: string): Record<string, string> => {
  const out: Record<string, string> = {}
  const scan = (dir: string, depth: number): void => {
    if (depth > MAX_NESTED_DEP_DEPTH) return
    let entries: import("node:fs").Dirent[]
    try {
      entries = readdirSync(dir, { withFileTypes: true })
    } catch {
      return
    }
    for (const entry of entries) {
      if (!entry.isDirectory() || NESTED_SKIP_DIRS.has(entry.name) || entry.name.startsWith(".")) continue
      const sub = join(dir, entry.name)
      const subDeps = detectDeps(sub)
      for (const name of NESTED_FW_DEPS) {
        if (name in subDeps) out[name] = subDeps[name]!
      }
      if (depth < MAX_NESTED_DEP_DEPTH) scan(sub, depth + 1)
    }
  }
  scan(rootDir, 1)
  return out
}

const VITE_CONFIG_FILES = ["vite.config.ts", "vite.config.js", "vite.config.mts", "vite.config.mjs"] as const
const APP_FW_DEPS = ["next", "nuxt", "remix", "@remix-run/react", "astro", "expo", "@sveltejs/kit"] as const
const readPkgRaw = (dir: string): Record<string, unknown> | undefined => {
  try {
    return existsSync(join(dir, "package.json")) ? (JSON.parse(readFileSync(join(dir, "package.json"), "utf8")) as Record<string, unknown>) : undefined
  } catch {
    return undefined
  }
}
const hasLibFields = (pkg: Record<string, unknown>): boolean =>
  [pkg.exports, pkg.types, pkg.typings].some((v) => v !== undefined) || (typeof pkg.main === "string" && pkg.private !== true)
const hasViteSpaApp = (rootDir: string): boolean =>
  ["", "web", "app", "client"].some((sub) => {
    const dir = sub.length === 0 ? rootDir : join(rootDir, sub)
    const cfg = existsSync(join(dir, "index.html")) ? VITE_CONFIG_FILES.find((f) => existsSync(join(dir, f))) : undefined
    return cfg !== undefined && !/\blib\s*:\s*\{/.test(readFileSync(join(dir, cfg), "utf8"))
  })
const detectBundlerMode = (rootDir: string, deps: Record<string, string>): "app" | "library" => {
  if (APP_FW_DEPS.some((d) => d in deps) || ("vite" in deps && hasViteSpaApp(rootDir))) return "app"
  const rootPkg = readPkgRaw(rootDir)
  if (rootPkg !== undefined) return hasLibFields(rootPkg) ? "library" : "app"
  try {
    let foundLib = false
    for (const d of readdirSync(rootDir, { withFileTypes: true })) {
      if (!d.isDirectory() || NESTED_SKIP_DIRS.has(d.name) || d.name.startsWith(".")) continue
      const subPkg = readPkgRaw(join(rootDir, d.name))
      if (subPkg === undefined) continue
      const subDeps = { ...(subPkg.dependencies as Record<string, string> | undefined), ...(subPkg.devDependencies as Record<string, string> | undefined) }
      if (APP_FW_DEPS.some((fw) => fw in subDeps) || hasViteSpaApp(join(rootDir, d.name))) return "app"
      if (hasLibFields(subPkg)) foundLib = true
    }
    return foundLib ? "library" : "app"
  } catch {
    return "app"
  }
}

const buildSnapshot = (rootDir: string, files: readonly string[]): ProjectSnapshot => {
  const deps = detectDeps(rootDir)
  const fwDeps = { ...detectNestedFwDeps(rootDir), ...deps }
  const mode = detectBundlerMode(rootDir, deps)
  const fileCache = new Map<string, string | undefined>()
  const frameworks: string[] = []
  if ("react" in deps || "react-dom" in deps) frameworks.push("react")
  if ("next" in fwDeps) frameworks.push("nextjs")
  if ("expo" in fwDeps || "react-native" in fwDeps) frameworks.push("expo")
  if ("astro" in fwDeps) frameworks.push("astro")
  if ("vue" in deps) frameworks.push("vue")
  if ("svelte" in deps) frameworks.push("svelte")
  if ("solid-js" in deps) frameworks.push("solid")
  if ("@angular/core" in deps) frameworks.push("angular")
  if ("effect" in deps) frameworks.push("effect")
  if ("exact" in deps || "@ontoapp/exact" in deps) frameworks.push("exact")
  return {
    rootDir,
    files,
    frameworks,
    mode,
    capabilities: {
      ssr: "next" in deps || "remix" in deps || "@remix-run/react" in deps || "nuxt" in deps || "astro" in deps,
      aiBoundary: "ai" in deps || "@anthropic-ai/sdk" in deps || "openai" in deps || "@ai-sdk/react" in deps,
    },
    readFile: (relPath) => {
      if (fileCache.has(relPath)) return fileCache.get(relPath)
      const abs = resolve(rootDir, relPath)
      let content: string | undefined
      try {
        const st = statSync(abs, { throwIfNoEntry: false })
        if (st?.isFile()) content = readFileSync(abs, "utf8")
      } catch {
        content = undefined
      }
      fileCache.set(relPath, content)
      return content
    },
  }
}

const normalizeExistingFiles = (files: readonly string[], rootDir: string, ignore: readonly string[] | undefined): string[] => {
  const out = new Set<string>()
  for (const file of files) {
    const abs = isAbsolute(file) ? file : resolve(rootDir, file)
    if (!existsSync(abs)) continue
    const rel = relative(rootDir, abs).replaceAll("\\", "/")
    if (rel.startsWith("..")) continue
    if (ignore?.some((pattern) => matchGlob(pattern, rel))) continue
    out.add(rel)
  }
  return [...out]
}

const locationToRelFile = (location: string): string => location.replace(/:\d+(?::\d+)?$/, "").replaceAll("\\", "/")

const applyPerFileSeverities = (items: readonly ReceiptFinding[], config: ScreenproofConfig, baseSeverities: ReadonlyMap<string, "off" | "warn" | "error">): ReceiptFinding[] => {
  const out: ReceiptFinding[] = []
  for (const finding of items) {
    const relFile = locationToRelFile(finding.location)
    const fileSevs = resolveFileRuleSeverities(config, relFile, baseSeverities)
    const sev = fileSevs.get(finding.code)
    if (sev === "off") continue
    if (sev === "warn" && finding.severity === "error") {
      out.push({ ...finding, severity: "warning" })
      continue
    }
    if (sev === "error" && finding.severity === "warning") {
      out.push({ ...finding, severity: "error" })
      continue
    }
    out.push(finding)
  }
  return out
}

const defaultVerifyFiles = async (files: readonly string[], rootDir: string, options: BundlerScreenproofOptions): Promise<BundlerVerifyReport> => {
  const config: ScreenproofConfig = options.config ?? (await loadScreenproofConfig(rootDir)).config
  const checkedList = normalizeExistingFiles(files, rootDir, config.ignore)
  const checkedFiles = checkedList.length
  const failOnWarning = options.failOnWarning ?? false

  if (checkedFiles === 0) {
    const receipt = createReceipt({
      target: rootDir,
      engine: "headless",
      proved: [],
      trustBoundary: [
        {
          surface: rootDir,
          reason: "No source files were scanned; zero rules executed and nothing was proved.",
          mitigation: "Ensure source files exist under src/, app/, or pages/ or configure include globs.",
        },
      ],
      findings: [],
    })
    return { ok: true, checkedFiles: 0, errorCount: 0, warningCount: 0, messages: [], receipt }
  }

  const baseSeverities = new Map<string, "off" | "warn" | "error">()
  for (const plan of resolveConfigRules(config, ALL_BUILTIN_PLUGINS)) {
    baseSeverities.set(plan.rule.id, plan.severity)
  }
  for (const [id, entry] of Object.entries(config.rules ?? {})) {
    baseSeverities.set(id, typeof entry === "string" ? entry : entry[0])
  }

  const enabledRuleIds = new Set<string>()
  for (const rel of checkedList) {
    const fileSevs = resolveFileRuleSeverities(config, rel, baseSeverities)
    for (const [ruleId, sev] of fileSevs) {
      if (sev !== "off") enabledRuleIds.add(ruleId)
    }
  }

  const snapshot = buildSnapshot(rootDir, checkedList)
  const skipSmt = options.skipSmt ?? true
  const onlyFiles = new Set(checkedList)
  const [verifyRes, formalRes, pluginReceipt] = await Promise.all([
    verifyProject({
      dir: rootDir,
      jsx: { files: checkedList, readFile: snapshot.readFile },
      skipSmt,
    }),
    runFormalVerifiers({
      project: snapshot,
      enabledRuleIds,
      skipSmt,
      onlyFiles,
    }),
    runRules({
      target: rootDir,
      project: snapshot,
      config,
      builtInPlugins: ALL_BUILTIN_PLUGINS,
    }),
  ])

  const covered = formalRes.coveredRuleIds
  const findings = applyPerFileSeverities(
    [...formalRes.findings, ...pluginReceipt.findings.filter((f) => !covered.has(f.code)), ...verifyRes.receipt.findings],
    config,
    baseSeverities
  )
  const proved: ReceiptClaim[] = [...formalRes.proved, ...pluginReceipt.proved.filter((p) => !covered.has(p.subject)), ...verifyRes.receipt.proved]
  const trustBoundary: TrustBoundaryItem[] = [...formalRes.trustBoundary, ...pluginReceipt.trustBoundary, ...verifyRes.receipt.trustBoundary]

  const errorCount = findings.filter((f) => f.severity === "error").length
  const warningCount = findings.filter((f) => f.severity === "warning").length
  const messages = findings.filter((f) => f.severity === "error" || (failOnWarning && f.severity === "warning")).map((f) => `${f.location} [${f.code}] ${f.message}`)
  const receipt = createReceipt({ target: rootDir, engine: "headless", proved, trustBoundary, findings })
  const ok = errorCount === 0 && (!failOnWarning || warningCount === 0)
  return { ok, checkedFiles, errorCount, warningCount, messages, receipt }
}

const runVerification = async (files: readonly string[], rootDir: string, options: BundlerScreenproofOptions): Promise<BundlerVerifyReport> => {
  const report = options.verify !== undefined ? await options.verify(files, rootDir) : await defaultVerifyFiles(files, rootDir, options)
  options.onReport?.(report)
  return report
}

const shouldFailReport = (report: BundlerVerifyReport, failOnError: boolean, failOnWarning: boolean): boolean =>
  (!report.ok && failOnError) || (failOnWarning && report.warningCount > 0)

const formatFailureSummary = (report: BundlerVerifyReport, label: string): string =>
  report.messages.join("\n") || `${label} (${report.errorCount} error(s), ${report.warningCount} warning(s)).`

/** Structural Vite plugin context subset used at build time. */
export interface VitePluginContextLike {
  readonly error: (message: string) => never
  readonly warn?: (message: string) => void
}

/** Structural Vite plugin contract returned by `viteScreenproof` (no runtime overlays). */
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

/** Create a build-only Vite verification plugin that injects no runtime code or overlays. */
export const viteScreenproof = (options: BundlerScreenproofOptions = {}): ViteScreenproofPlugin => {
  let rootDir = options.rootDir ?? process.cwd()
  const trackedFiles = new Set<string>()
  const failOnError = options.failOnError ?? true
  const failOnWarning = options.failOnWarning ?? false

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
      if (!report.ok || (failOnWarning && report.warningCount > 0)) {
        const summary = formatFailureSummary(report, "Screenproof build verification failed")
        if (shouldFailReport(report, failOnError, failOnWarning)) this.error(summary)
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

/** Wrap a Next.js config with a build-time verification plugin (no runtime overlays). */
export const nextScreenproof = (
  options: BundlerScreenproofOptions = {}
): (<T extends NextConfigLike>(nextConfig?: T) => T & { readonly webpack: NonNullable<NextConfigLike["webpack"]> }) => {
  const failOnError = options.failOnError ?? true
  const failOnWarning = options.failOnWarning ?? false

  return <T extends NextConfigLike>(nextConfig?: T) => {
    const base = (nextConfig ?? {}) as T
    const prevWebpack = base.webpack

    const plugin: NextScreenproofWebpackPlugin = {
      name: "screenproof-next",
      injectsRuntimeOverlay: false,
      apply: (compiler) => {
        compiler.hooks?.afterCompile?.tapPromise("screenproof-next", async () => {
          const root = options.rootDir ?? compiler.context ?? process.cwd()
          const files = scanSourceDirs(root, NEXT_SOURCE_DIRS, options.include)
          const report = await runVerification(files, root, options)
          if (shouldFailReport(report, failOnError, failOnWarning)) {
            throw new Error(formatFailureSummary(report, "Screenproof Next.js build failed"))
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

/** Transform an Expo config to attach a build-time verification hook with no runtime overlays. */
export const withExpoScreenproof = <T extends ExpoConfigLike>(config: T, options: BundlerScreenproofOptions = {}): T & ExpoScreenproofConfigResult => {
  const failOnError = options.failOnError ?? true
  const failOnWarning = options.failOnWarning ?? false
  const rootDir = options.rootDir ?? process.cwd()

  const run = async (files?: readonly string[]): Promise<BundlerVerifyReport> => {
    const targetFiles = files !== undefined ? files : scanSourceDirs(rootDir, EXPO_SOURCE_DIRS, options.include, EXPO_ROOT_FILES)
    const report = await runVerification(targetFiles, rootDir, options)
    if (shouldFailReport(report, failOnError, failOnWarning)) {
      throw new Error(formatFailureSummary(report, "Screenproof Expo build failed"))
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

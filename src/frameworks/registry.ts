// Registry and runner for modular Screenproof framework plugins.
import { existsSync } from "node:fs"
import { dirname } from "node:path/posix"
import { createWorkspaceContextReader } from "../bin/fs-scan"
import { filterAsync } from "../lang/ts/async"
import { createPluginAstSync, type PluginAstFile } from "../plugins/ast"
import { checkAnalysisEvidence } from "../kernel/analysis-evidence"
import { isSelected, mergeAnalyses } from "../kernel/analysis"
import { cachePromise, createSourceAccess, filesIn, hasLanguage, inheritLanguages, trackSources, unreportedGaps } from "../kernel/project-sources"
import type { ProjectSnapshot } from "../kernel/types"
import { readSource } from "../lang/sources"
import { receiptCursor, type TrustBoundaryItem } from "../receipt"
import { createAstCache, loadTypeScript, type TsModule } from "../verify/ast-utils"
import { metadataPaths, packageAt, resolveProjectModules, workspacePatterns } from "../verify/ts-dataflow/resolver"
import type {
  FrameworkAuthorContext,
  FrameworkKernelSpec,
  FrameworkPhase,
  FrameworkPlugin,
  FrameworkRuleSpec,
  FrameworkSourceFile,
  FrameworkVerifyContext,
  FrameworkVerifyOutput,
} from "./types"

const registry = new Map<string, FrameworkPlugin>()

const shipped = new WeakSet<FrameworkPlugin>()
export const installFramework = (plugin: FrameworkPlugin): void => {
  shipped.add(Object.freeze(plugin))
  registry.set(plugin.id, plugin)
}

const projectOf = (ctx: FrameworkVerifyContext): ProjectSnapshot => {
  if (ctx.project) return ctx.project
  const sources = new Map([...ctx.tsxFiles, ...ctx.codeFiles].map((file) => [file.path, file.code]))
  return { rootDir: ".", files: [...new Set([...ctx.allProjectPaths, ...sources.keys()])], readFile: (path) => sources.get(path) }
}

/** Attach `source` and `files` if they are not already set. */
export const withFrameworkSources = (ctx: FrameworkVerifyContext, plugin?: Pick<FrameworkPlugin, "languages">): FrameworkAuthorContext => {
  const { parseAst, signal } = ctx
  const project = projectOf(ctx)
  return {
    ...ctx,
    source: ctx.source ?? createSourceAccess(project, { read: readSource, ...(parseAst ? { parseAst } : {}), ...(signal ? { signal } : {}) }),
    files: (query) => filesIn(project.files, query?.languages ?? plugin?.languages),
  }
}

/** Selected rules whose languages the project has. */
const activeRules = (plugin: FrameworkPlugin, ctx: FrameworkVerifyContext): FrameworkPlugin["rules"] => {
  const { files } = projectOf(ctx)
  return inheritLanguages(plugin).rules.filter((r) => (!ctx.enabledRuleIds || isSelected(r.id, ctx.enabledRuleIds)) && hasLanguage(files, r.languages))
}

/** Validate external reports before they enter either analysis pipeline. */
export const runFramework = async (plugin: FrameworkPlugin, ctx: FrameworkVerifyContext): Promise<FrameworkVerifyOutput> => {
  if (shipped.has(plugin)) return plugin.verify(ctx)
  const rules = activeRules(plugin, ctx)
  const selected = new Set(rules.map((r) => r.id))
  if (selected.size === 0 && plugin.rules.length > 0) return { findings: [], proved: [], coveredRuleIds: new Set(), trustBoundary: [] }
  const start = receiptCursor()
  const sources = withFrameworkSources(ctx, plugin)
  const tracked = trackSources(sources.source, ctx.options)
  const raw = await plugin.verify({ ...sources, source: tracked.source, enabledRuleIds: new Set(selected) })
  const report = checkAnalysisEvidence(
    { ...raw, proved: raw.proved ?? [], coveredRuleIds: raw.coveredRuleIds ?? new Set(), trustBoundary: [...(raw.trustBoundary ?? []), ...tracked.boundaries.values()] },
    selected,
    start
  )
  // `verify` serves every rule in one call, so a gap applies to each rule that reads the language of the file.
  const gaps = rules.flatMap(({ id, languages }) =>
    unreportedGaps(
      tracked.gaps.values(),
      report.findings.filter((finding) => finding.code === id)
    )
      .filter(({ language }) => language === undefined || languages === undefined || languages.includes(language))
      .map(({ location, message }) => ({ code: id, location, message, severity: "inconclusive" as const, level: "unverified" as const }))
  )
  if (gaps.length === 0) return report
  const open = new Set(gaps.map(({ code }) => code))
  return { ...report, findings: [...report.findings, ...gaps], proved: report.proved.filter((claim) => !open.has(claim.ruleId ?? claim.subject)) }
}

/** Register (or replace by `id`) a framework plugin. */
export const registerFrameworkPlugin = (plugin: FrameworkPlugin): void => {
  registry.set(plugin.id, plugin)
}

/** Remove a registered framework plugin by `id`. Returns true if removed. */
export const unregisterFrameworkPlugin = (id: string): boolean => registry.delete(id)

/** Return all currently registered framework plugins in registration order. */
export const getFrameworkPlugins = (phase?: FrameworkPhase): readonly FrameworkPlugin[] => {
  const all = [...registry.values()]
  return phase === undefined ? all : all.filter((p) => p.phase === phase)
}

/** Look up a single framework plugin by `id`. */
export const getFrameworkPlugin = (id: string): FrameworkPlugin | undefined => registry.get(id)

/** Return all kernel specs contributed by registered framework plugins. */
export const getAllFrameworkKernelSpecs = (): readonly FrameworkKernelSpec[] => [...registry.values()].flatMap((p) => p.kernels)

/** Return all catalog rules contributed by registered framework plugins. */
export const getAllFrameworkCatalogRules = (): readonly FrameworkRuleSpec[] => [...registry.values()].flatMap((p) => p.rules)

const mergeTrust = (target: TrustBoundaryItem[], seen: Set<string>, items: readonly TrustBoundaryItem[]): void => {
  for (const item of items) {
    if (seen.has(item.surface)) continue
    seen.add(item.surface)
    target.push(item)
  }
}

/** Attach a shared-cache `parseAst(file)` helper, `source` and `files` to a `FrameworkVerifyContext` if they are not already set. */
export const withFrameworkParseAst = (ctx: FrameworkVerifyContext, ts: TsModule | undefined): FrameworkVerifyContext => {
  if (ctx.parseAst !== undefined || ts === undefined) return withFrameworkSources(ctx)
  const sharedAstCache = ctx.astCache ?? createAstCache(ts)
  const fileIndex = new Map<string, FrameworkSourceFile>()
  for (const f of ctx.codeFiles) fileIndex.set(f.path, f)
  for (const f of ctx.tsxFiles) {
    if (!fileIndex.has(f.path)) fileIndex.set(f.path, f)
  }
  const parsedCache = new Map<string, { readonly code: string; readonly ast: Promise<PluginAstFile> }>()
  const resolveFile = (fileOrPath: string | FrameworkSourceFile): FrameworkSourceFile | undefined => {
    if (typeof fileOrPath !== "string") return fileOrPath
    const indexed = fileIndex.get(fileOrPath)
    if (indexed !== undefined) return indexed
    const code = ctx.project?.readFile(fileOrPath)
    return code !== undefined ? { path: fileOrPath, code } : undefined
  }
  const parseAst = async (fileOrPath: string | FrameworkSourceFile): Promise<PluginAstFile | undefined> => {
    const file = resolveFile(fileOrPath)
    if (file === undefined) return undefined
    const hit = parsedCache.get(file.path)
    if (hit !== undefined && hit.code === file.code) return await hit.ast
    const ast = createPluginAstSync(ts, file.path, file.code, file.sourceFile, sharedAstCache)
    cachePromise(parsedCache, file.path, { code: file.code, ast }, ast)
    return await ast
  }
  return withFrameworkSources({ ...ctx, astCache: sharedAstCache, parseAst })
}

const stripRel = (path: string): string => path.replaceAll("\\", "/").replace(/^\.?\//, "")

const discoverWorkspaceManifests = (
  repoPaths: readonly string[],
  read: (path: string) => string | undefined,
  readManifests: (patterns: readonly string[]) => ReadonlyMap<string, string>
): ReadonlyMap<string, string> => {
  const seenDirs = new Map<string, { pkg?: ReturnType<typeof packageAt>; yaml?: string }>()
  for (const key of metadataPaths(repoPaths)) {
    const dir = dirname(key)
    const entry = seenDirs.get(dir) ?? {}
    const text = read(key)
    if (text !== undefined) {
      if (key.endsWith("package.json")) entry.pkg = packageAt(text)
      else if (key.endsWith("pnpm-workspace.yaml")) entry.yaml = text
    }
    seenDirs.set(dir, entry)
  }
  const merged = new Map<string, string>()
  for (const { pkg, yaml } of seenDirs.values()) {
    const patterns = workspacePatterns(pkg, yaml)
    if (!patterns?.length) continue
    for (const [k, v] of readManifests(patterns)) merged.set(k, v)
  }
  return merged
}

/** Populate `FrameworkSourceFile.imports` once per project run using the unified snapshot + optional `.git`-bounded workspace reader. */
export const attachFrameworkImports = async (
  ctx: FrameworkVerifyContext,
  ts: TsModule | undefined
): Promise<{ readonly ctx: FrameworkVerifyContext; readonly boundaries: readonly TrustBoundaryItem[] }> => {
  if (!ctx.project || !ts) return { ctx, boundaries: [] }
  const all = new Map<string, FrameworkSourceFile>()
  for (const f of ctx.codeFiles) all.set(f.path, f)
  for (const f of ctx.tsxFiles) if (!all.has(f.path)) all.set(f.path, f)
  const files = [...all.values()]
  if (files.length === 0 || files.every((f) => f.imports !== undefined)) return { ctx, boundaries: [] }

  const wsReader = ctx.project.rootDir !== "." && existsSync(ctx.project.rootDir) ? createWorkspaceContextReader(ctx.project.rootDir) : undefined
  const prefix = wsReader?.snapshotPrefix ?? ""
  const toRepo = (p: string): string => (prefix ? `${prefix}/${stripRel(p)}` : stripRel(p))
  const fromRepo = (p: string): string => (prefix && p.startsWith(prefix + "/") ? p.slice(prefix.length + 1) : p)
  const repoFiles = files.map((f) => ({
    path: toRepo(f.path),
    code: f.code,
    ...(f.sourceFile ? { sourceFile: f.sourceFile } : {}),
    ...(f.imports !== undefined ? { imports: f.imports } : {}),
  }))
  const readCache = new Map<string, string | undefined>()
  const read = (repoPath: string): string | undefined => {
    if (readCache.has(repoPath)) return readCache.get(repoPath)
    const inSnap = !prefix || repoPath.startsWith(prefix + "/")
    const snap = inSnap ? ctx.project!.readFile(fromRepo(repoPath)) : undefined
    const val = snap !== undefined ? snap : wsReader?.readMetadata(repoPath)
    readCache.set(repoPath, val)
    return val
  }
  const extraPackageManifests = wsReader
    ? discoverWorkspaceManifests(
        repoFiles.map((f) => f.path),
        read,
        wsReader.readWorkspaceManifests
      )
    : undefined
  const prefixedCache =
    ctx.astCache === undefined || !prefix
      ? ctx.astCache
      : ctx.astCache instanceof Map
        ? {
            get: async (p: string, code: string) => {
              const orig = fromRepo(p)
              const hit = (ctx.astCache as Map<string, import("../verify/ast-utils").TsSourceFile>).get(orig)
              if (hit !== undefined && hit.text === code) return hit
              const sf = await ts.parseSource(orig, code)
              ;(ctx.astCache as Map<string, import("../verify/ast-utils").TsSourceFile>).set(orig, sf)
              return sf
            },
            has: (p: string, code: string) => (ctx.astCache as Map<string, import("../verify/ast-utils").TsSourceFile>).get(fromRepo(p))?.text === code,
            clear: () => (ctx.astCache as Map<string, import("../verify/ast-utils").TsSourceFile>).clear(),
            size: () => (ctx.astCache as Map<string, import("../verify/ast-utils").TsSourceFile>).size,
          }
        : {
            get: (p: string, code: string) => (ctx.astCache as Exclude<typeof ctx.astCache, Map<string, unknown> | undefined>).get(fromRepo(p), code),
            has: (p: string, code: string) => (ctx.astCache as Exclude<typeof ctx.astCache, Map<string, unknown> | undefined>).has(fromRepo(p), code),
            clear: () => (ctx.astCache as Exclude<typeof ctx.astCache, Map<string, unknown> | undefined>).clear(),
            size: () => (ctx.astCache as Exclude<typeof ctx.astCache, Map<string, unknown> | undefined>).size(),
          }
  const linked = await resolveProjectModules(ts, repoFiles, read, {
    ...(prefixedCache !== undefined ? { cache: prefixedCache } : {}),
    ...(ctx.signal !== undefined ? { signal: ctx.signal } : {}),
    ...(extraPackageManifests && extraPackageManifests.size > 0 ? { extraPackageManifests } : {}),
    ...(wsReader ? { readExternalWorkspaceSource: wsReader.readWorkspaceSource } : {}),
  })
  const byOrig = new Map<string, ReadonlyMap<string, string>>()
  for (let i = 0; i < files.length; i++) {
    const raw = linked.files[i]?.imports
    if (raw === undefined) continue
    const mapped = new Map<string, string>()
    for (const [spec, target] of raw) mapped.set(spec, fromRepo(target))
    byOrig.set(files[i]!.path, mapped)
  }
  const remap = (list: readonly FrameworkSourceFile[]): readonly FrameworkSourceFile[] =>
    list.map((f) => {
      if (f.imports !== undefined) return f
      const imports = byOrig.get(f.path)
      return imports !== undefined ? { ...f, imports } : f
    })
  const boundaries = linked.linkedBoundaries()
  const ancestorMeta = wsReader?.accessedMetadata() ?? []
  if (ancestorMeta.length > 0 && boundaries.length > 0) {
    boundaries.push({
      surface: "module-resolver:workspace:ancestor-metadata",
      reason: `Module resolution read ancestor repository metadata (${ancestorMeta.join(", ")}).`,
      mitigation: "Verify the enclosing repository manifests and tsconfig files match the target runtime.",
    })
  }
  const externalByPath = new Map<string, FrameworkSourceFile>()
  for (const f of ctx.externalWorkspaceFiles ?? []) externalByPath.set(f.path, f)
  for (const [path, code] of linked.externalSources) {
    const mapped = fromRepo(path)
    if (!externalByPath.has(mapped)) externalByPath.set(mapped, { path: mapped, code })
  }
  const externalWorkspaceFiles = externalByPath.size > 0 ? [...externalByPath.values()] : undefined
  return {
    ctx: {
      ...ctx,
      codeFiles: remap(ctx.codeFiles),
      tsxFiles: remap(ctx.tsxFiles),
      ...(externalWorkspaceFiles !== undefined ? { externalWorkspaceFiles } : {}),
    },
    boundaries,
  }
}

/** Run matching framework plugins for a given phase (or all phases) and merge their outputs. */
export const runFrameworkPlugins = async (ctx: FrameworkVerifyContext, phase?: FrameworkPhase): Promise<FrameworkVerifyOutput> => {
  const needsImports = ctx.project !== undefined && [...ctx.codeFiles, ...ctx.tsxFiles].some((f) => f.imports === undefined)
  const ts = ctx.parseAst === undefined || needsImports ? await loadTypeScript() : undefined
  const withAst = withFrameworkParseAst(ctx, ts)
  const { ctx: enriched, boundaries: linkBoundaries } = await attachFrameworkImports(withAst, ts)
  const active = await filterAsync(
    getFrameworkPlugins(phase),
    async (plugin) => (plugin.rules.length === 0 || activeRules(plugin, enriched).length > 0) && (await plugin.cue(enriched))
  )
  const results = await Promise.all(active.map(async (plugin) => runFramework(plugin, enriched)))
  const { findings, proved } = mergeAnalyses(results)
  const coveredRuleIds = new Set<string>()
  const trustBoundary: TrustBoundaryItem[] = []
  const seenTrust = new Set<string>()
  mergeTrust(trustBoundary, seenTrust, linkBoundaries)
  for (const res of results) {
    for (const id of res.coveredRuleIds ?? []) coveredRuleIds.add(id)
    mergeTrust(trustBoundary, seenTrust, res.trustBoundary ?? [])
  }
  return { findings, proved, coveredRuleIds, trustBoundary }
}

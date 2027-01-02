import { isSassPath, isStylePath } from "../extract/css/paths"
import { readStyles, styleGapFindings } from "../kernel/sources"
import type { CssSite } from "../lang/css/model"
import { mapAsync } from "../lang/ts/async"
import type { CompiledSource } from "../lang/scss/origin"
import { resolveDeepInputs, workerSourceResolver } from "../verify/deep-input"
import { shouldIncludeFile as inScope } from "../verify/formal-ts-pass"
import { verifyConcurrencyDeep } from "../verify/deep/concurrency/index"
import { createDataflowProgram } from "../verify/ts-dataflow"
import { verifyJankModule } from "../verify/deep/jank/index"
import { verifySecurityDeep } from "../verify/deep/security/index"
import { verifySystemsDeep } from "../verify/deep/systems/index"
import { runPool } from "../verify/pool"
import type { TrustBoundaryItem } from "../receipt"
import { isTsxRel } from "../verify/ast-utils"
import { componentCss, type ComponentCss } from "./deep-styles"
import { packs, sourceBatch, type SourceBatch } from "./define"
const readStr = (obj: unknown, key: string): string | undefined => {
  if (typeof obj !== "object" || obj === null) return undefined
  const v = (obj as Record<string, unknown>)[key]
  return typeof v === "string" ? v : undefined
}

const readNum = (obj: unknown, key: string): number | undefined => {
  if (typeof obj !== "object" || obj === null) return undefined
  const v = (obj as Record<string, unknown>)[key]
  return typeof v === "number" ? v : undefined
}

const readSev = (obj: unknown): "error" | "warning" | "inconclusive" => {
  const s = readStr(obj, "severity")
  return s === "warning" || s === "warn" ? "warning" : s === "inconclusive" ? "inconclusive" : "error"
}

const siteLocation = ({ file, line }: CssSite): string => `${file}:${line}`

const normalizeLoc = (rawLoc: string | undefined, fallbackFile: string, fallbackLine = 1): string => {
  if (rawLoc !== undefined && /^.+:\d+$/.test(rawLoc)) return rawLoc
  if (rawLoc !== undefined && rawLoc.includes(".")) return `${rawLoc}:${fallbackLine}`
  return `${fallbackFile}:${fallbackLine}`
}

const environment = (ctx: SourceBatch) => {
  const { opts, trustBoundary, astCache } = ctx
  const { signal, concurrency } = opts
  const codeFiles = ctx.codeFiles.filter((f) => !f.path.endsWith(".d.ts"))
  const poolOpts = { ...(signal !== undefined ? { signal } : {}), ...(concurrency !== undefined ? { concurrency } : {}) }
  const seenTrustSurfaces = new Set<string>()
  const addTrust = (items: readonly TrustBoundaryItem[]): void => {
    for (const item of items) {
      const key = JSON.stringify([item.surface, item.reason, item.mitigation])
      if (seenTrustSurfaces.has(key)) continue
      seenTrustSurfaces.add(key)
      trustBoundary.push(item)
    }
  }
  const sharedDeepOpts = {
    ...(opts.timeoutMs !== undefined ? { timeoutMs: opts.timeoutMs } : {}),
    astCache,
    ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
    ...(signal !== undefined ? { signal } : {}),
  }

  return { ...ctx, signal, onlyFiles: opts.onlyFiles, codeFiles, poolOpts, addTrust, sharedDeepOpts }
}

export const security = sourceBatch("security", packs("deep/security"), "deep", async (ctx) => {
  const { codeFiles, findings, proved, addTrust, sharedDeepOpts, onlyFiles } = environment(ctx)
  // 2. Hyperproperty security (whole-app tenant purge, RSC, OAuth/WebAuthn, permission/XS-Leak)
  const securityFiles = codeFiles
  if (securityFiles.length > 0) {
    const rep = await verifySecurityDeep(securityFiles, sharedDeepOpts)
    const fallbackFile = securityFiles[0]?.path ?? "unknown.ts"
    for (const f of rep.findings) {
      const rawLoc = readStr(f, "location")
      const fFile = readStr(f, "file")
      const fLine = readNum(f, "line") ?? 1
      const loc = normalizeLoc(rawLoc, fFile ?? fallbackFile, fLine)
      const fileOnly = loc.slice(0, loc.lastIndexOf(":"))
      if (!inScope(fileOnly, onlyFiles)) continue
      const msg = readStr(f, "message") ?? ""
      const witness = readStr(f, "counterexample") ?? readStr(f, "witness")
      findings.push({
        severity: readSev(f),
        code: `deep/security/${f.code}`,
        location: loc,
        message: msg,
        level: f.severity === "inconclusive" ? "unverified" : f.level,
        ...(witness !== undefined ? { counterexample: witness } : {}),
      })
    }
    proved.push(...rep.proved)
    addTrust(rep.trustBoundary)
  }
})

export const concurrency = sourceBatch("concurrency", packs("deep/concurrency"), "deep", async (ctx) => {
  const { opts, getAst, codeFiles, astCache, findings, proved, addTrust, poolOpts, signal, onlyFiles } = environment(ctx)
  const useSmt = !opts.skipSmt
  // 3. Concurrency, query-cache, event-loop, promise graph, multi-tab SW/IDB
  const concurrencyFiles = codeFiles.filter((f) => inScope(f.path, onlyFiles))
  if (concurrencyFiles.length > 0) {
    const reports = await runPool(
      concurrencyFiles,
      async (f) => ({
        path: f.path,
        rep: await verifyConcurrencyDeep(f.code, {
          fileName: f.path,
          sourceFile: await getAst(f.path, f.code),
          useSmt,
          ...(opts.timeoutMs !== undefined ? { smtTimeoutMs: opts.timeoutMs } : {}),
          astCache,
          ...(opts.cache !== undefined ? { cache: opts.cache } : {}),
          ...(signal !== undefined ? { signal } : {}),
        }),
      }),
      poolOpts
    )
    for (const { path, rep } of reports) {
      findings.push(...rep.incomplete)
      for (const d of rep.findings) {
        const witness = readStr(d, "counterexample") ?? readStr(d, "witness")
        findings.push({
          severity: readSev(d),
          code: `deep/concurrency/${d.code}`,
          location: `${path}:${d.line}`,
          message: d.message,
          level: d.level,
          ...(d.replayToken ? { replayToken: d.replayToken } : {}),
          ...(witness !== undefined ? { counterexample: witness } : {}),
        })
      }
      proved.push(...rep.proved)
      addTrust(rep.trustBoundary)
    }
  }
})

export const systems = sourceBatch("systems", packs("deep/systems"), "deep", async (ctx) => {
  const { opts, ts, getAst, codeFiles, findings, proved, addTrust, poolOpts, sharedDeepOpts, onlyFiles } = environment(ctx)
  const allPaths = opts.allProjectPaths ?? opts.project.files
  const workerResolver = workerSourceResolver(opts.project, allPaths)
  const imports = resolveDeepInputs(ts, opts.project, allPaths, getAst)
  // 4. Symbolic CSS, browser resource typestate, financial/CRDT/undo BMC, schema refinement
  const systemsFiles = codeFiles.filter((f) => inScope(f.path, onlyFiles))
  if (systemsFiles.length > 0) {
    const reports = await runPool(
      systemsFiles,
      async (f) => {
        const sourceFile = await getAst(f.path, f.code)
        const styles: ComponentCss = isTsxRel(f.path)
          ? componentCss(ts, await readStyles(opts), { fileName: f.path, sourceFile }, (await imports(f.path)).peerModules)
          : { missing: [], trustBoundary: [] }
        const rep = await verifySystemsDeep({
          source: f.code,
          fileName: f.path,
          sourceFile,
          resolveWorkerSource: workerResolver(f.path),
          ...(styles.css !== undefined ? { css: styles.css } : {}),
          ...sharedDeepOpts,
        })
        return { file: f, rep, styles }
      },
      poolOpts
    )
    const ranSystems = new Set<string>()
    const pendingSkipped: TrustBoundaryItem[] = []
    for (const { file: f, rep, styles } of reports) {
      const missingStyles = styles.missing
      findings.push(...rep.incomplete)
      if (missingStyles.length > 0) {
        for (const problem of ["css-overflow-clip", "css-stacking-context-occlusion", "css-fixed-trapped-in-transform"])
          findings.push({
            code: "deep/systems/" + problem,
            location: f.path,
            severity: "inconclusive",
            level: "unverified",
            message: "Cannot model these stylesheets of the component: " + missingStyles.join(", "),
          })
      }
      for (const d of rep.findings) {
        const cx = readStr(d, "counterexample") ?? readStr(d, "witness")
        findings.push({
          severity: readSev(d),
          code: `deep/systems/${d.code}`,
          location: `${f.path}:${readNum(d, "line") ?? 1}`,
          message: readStr(d, "message") ?? "",
          level: readSev(d) === "inconclusive" ? "unverified" : d.level,
          ...(cx !== undefined ? { counterexample: cx } : {}),
        })
      }
      const families = {
        "symbolic-css": rep.reports.symbolicCss,
        "resource-typestate": rep.reports.resourceTypestate,
        "financial-bmc": rep.reports.financialBmc,
        "schema-refinement": rep.reports.schemaRefinement,
      }
      for (const [name, family] of Object.entries(families)) {
        if (!family.checked) continue
        ranSystems.add(name)
        if (name === "symbolic-css") addTrust(styles.trustBoundary)
        if (rep.proved.includes(name) && (name !== "symbolic-css" || missingStyles.length === 0)) {
          proved.push({ subject: f.path, property: name, level: family.proofLevel, detail: `${name} check passed` })
        }
      }
      for (const item of rep.trustBoundary) {
        if (item.reason.startsWith("Skipped (")) pendingSkipped.push(item)
        else addTrust([item])
      }
    }
    addTrust(pendingSkipped.filter((item) => !ranSystems.has(item.surface)))
  }
})

const compositorCodes = ["layout-triggering-animation", "paint-triggering-animation", "transition-all", "gpu-layer-explosion"].map((code) => `deep/jank/${code}`)

/** Compiled CSS also depends on other files: a Sass entry on its partials, and a Tailwind file on the markup. */
const styleInScope = ({ filePath, origin }: CompiledSource, onlyFiles: ReadonlySet<string> | undefined): boolean =>
  inScope(filePath, onlyFiles) || (origin !== undefined && [...(onlyFiles ?? [])].some((path) => !isSassPath(filePath) || isStylePath(path)))

export const jank = sourceBatch("jank", packs("deep/jank"), "deep", async (ctx) => {
  const { opts, ts, getAst, codeFiles, findings, proved, addTrust, poolOpts, sharedDeepOpts, onlyFiles } = environment(ctx)
  const allPaths = opts.allProjectPaths ?? opts.project.files
  const imports = resolveDeepInputs(ts, opts.project, allPaths, getAst)
  const styles = await readStyles(opts)
  // A shard checks only its own files, but it compiles them against the whole project.
  const own = new Set(opts.project.files)
  findings.push(
    ...styleGapFindings(
      opts,
      styles.gaps.filter(({ path }) => own.has(path)),
      compositorCodes
    )
  )
  if (styles.files.some(({ filePath, origin }) => own.has(filePath) && origin !== undefined)) addTrust(styles.trustBoundary)
  // 5. Formal browser jank (layout-thrash CFG, compositor lattice, frame-budget QF_LRA)
  const jankCodeFiles = codeFiles.filter((f) => inScope(f.path, onlyFiles))
  const jankCssFiles = styles.files.filter((file) => own.has(file.filePath) && file.origin?.failure === undefined && styleInScope(file, onlyFiles))
  if (jankCodeFiles.length > 0 || jankCssFiles.length > 0) {
    const jankItems = [
      ...jankCodeFiles.map((f) => ({ path: f.path, name: f.path, code: f.code, isCss: false, origin: undefined })),
      // The verifier selects its CSS model by the file name, and compiled output is CSS.
      ...jankCssFiles.map(({ filePath: path, source, origin }) => ({ path, name: isSassPath(path) ? `${path}.css` : path, code: source, isCss: true, origin })),
    ]
    const closures = new Map(await mapAsync(jankCodeFiles, async (item) => [item.path, (await imports(item.path)).peerModules]))
    const sources = new Map(jankCodeFiles.map((item) => [item.path, item.code]))
    for (const peers of closures.values()) for (const peer of peers) sources.set(peer.fileName, peer.source)
    const shared = sources.size
      ? await createDataflowProgram(
          ts,
          [...sources].map(([path, code]) => ({ path, code }))
        )
      : undefined
    const reports = await runPool(
      jankItems,
      async (item) => ({
        item,
        rep: await verifyJankModule(
          item.code,
          item.name,
          item.isCss ? sharedDeepOpts : { sourceFile: await getAst(item.path, item.code), peerModules: closures.get(item.path), ...sharedDeepOpts },
          shared
        ),
      }),
      poolOpts
    )
    for (const { item, rep } of reports) {
      const { path, name, origin } = item
      const authored = (text: string): string => text.replace(name, path)
      for (const gap of rep.incomplete)
        findings.push(
          origin === undefined ? gap : { ...gap, location: authored(gap.location), message: `${gap.message} Line numbers in this message are lines of the compiled CSS.` }
        )
      for (const d of rep.findings) {
        const witness = readStr(d, "cycleWitness") ?? readStr(d, "witness")
        findings.push({
          ...(witness !== undefined ? { counterexample: witness } : {}),
          severity: readSev(d),
          code: `deep/jank/${d.code}`,
          location: origin === undefined ? `${d.file || path}:${d.line}` : siteLocation(origin.site(d.line)),
          message: d.message,
          level: d.level,
        })
      }
      proved.push(...rep.proved.map((claim) => ({ ...claim, subject: authored(claim.subject) })))
      addTrust(rep.trustBoundary.map((entry) => ({ ...entry, surface: authored(entry.surface) })))
    }
  }
})

export const DEEP_PLUGINS = [security, concurrency, systems, jank]

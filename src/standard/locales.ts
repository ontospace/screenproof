import { verifyI18nCatalogs } from "../check/i18n/index"
import { I18N_RULE_ID, type I18nOpenObligation, type I18nVerifyInput } from "../check/i18n/types"
import { detectLocaleFromPath, extractI18nCatalogs, mergeI18nextForms } from "../extract/i18n-catalogs"
import { lowerI18nProgram } from "../extract/i18n-source"
import { emptyAnalysis, type AnalysisInput, type AnalysisReport } from "../kernel/analysis"
import { sourceIndex } from "../kernel/sources"
import { computeDigest, type ReceiptFinding } from "../receipt"
import { loadTypeScript } from "../verify/ast-utils"
import { batch, rules } from "./define"

const PACKAGE_CUE = /["'](?:i18next|react-i18next|react-intl|next-intl(?:\/server)?)["']/

const runLocales = async (opts: AnalysisInput): Promise<AnalysisReport> => {
  if (!opts.enabledRuleIds.has(I18N_RULE_ID)) return emptyAnalysis()
  const { codeFiles, localeFiles, missing } = sourceIndex(opts)
  if (!localeFiles.length && !missing.some(detectLocaleFromPath) && !opts.project.capabilities?.i18n && !codeFiles.some((file) => PACKAGE_CUE.test(file.code))) {
    return emptyAnalysis()
  }
  if (!localeFiles.length && !missing.some(detectLocaleFromPath) && !opts.project.capabilities?.i18n && opts.project.files.length === 1 && codeFiles.length === 1) {
    return {
      ...emptyAnalysis(),
      trustBoundary: [
        {
          surface: "i18n:single-file",
          reason: `Single-file scan of "${codeFiles[0]!.path}" does not include sibling locale catalogs; skipped catalog completeness checks.`,
          mitigation: "Run `screenproof check` on the project directory containing your locale JSON files.",
        },
      ],
    }
  }
  const options = opts.options?.get(I18N_RULE_ID)
  const preferred = typeof options?.sourceLocale === "string" ? options.sourceLocale : undefined
  const allowHtmlKeys = Array.isArray(options?.allowHtmlKeys) ? options.allowHtmlKeys.filter((key): key is string => typeof key === "string") : []
  let catalogs = extractI18nCatalogs(
    localeFiles.map((file) => ({ filePath: file.path, content: file.content })),
    preferred
  )
  const ts = await loadTypeScript()
  const unresolved: I18nOpenObligation[] = missing.map((path) => ({ location: path, reason: "Source or locale catalog was unavailable in the project snapshot." }))
  if (!ts && codeFiles.length) unresolved.push({ location: opts.project.rootDir, reason: "TypeScript is required to lower translation calls." })
  if (opts.signal?.aborted) unresolved.push({ location: opts.project.rootDir, reason: "Translation analysis was cancelled." })
  const declarationFiles = opts.project.files.flatMap((path) => {
    if (!/\.d\.[cm]?ts$/i.test(path)) return []
    const code = opts.project.readFile(path)
    return code === undefined ? [] : [{ path, code }]
  })
  const model =
    ts && !opts.signal?.aborted
      ? await lowerI18nProgram({
          files: [...codeFiles, ...declarationFiles],
          ts,
          ...(opts.maxStates === undefined ? {} : { maxStates: opts.maxStates }),
          ...(opts.signal ? { signal: opts.signal } : {}),
        })
      : undefined
  const uses = model?.uses ?? []
  if (uses.some((use) => use.api === "i18next")) {
    catalogs = mergeI18nextForms(
      catalogs,
      new Set(uses.filter((use) => use.api === "i18next" && use.plural).flatMap((use) => use.keys.flatMap((key) => (use.plural === "ordinal" ? [key, key + "_ordinal"] : [key]))))
    )
  }
  const input: I18nVerifyInput = {
    sourceLocale: catalogs.sourceLocale,
    catalogs: catalogs.catalogs,
    ...(catalogs.lookups ? { lookups: catalogs.lookups } : {}),
    keyUses: uses,
    allowHtmlKeys,
    openObligations: [...unresolved, ...(catalogs.openObligations ?? []), ...(model?.open ?? [])],
  }
  const report = verifyI18nCatalogs(input)
  const sources = [...codeFiles, ...declarationFiles].map((file) => [file.path, file.code]).sort(([left], [right]) => left!.localeCompare(right!))
  const catalogFiles = localeFiles.map((file) => [file.path, file.content]).sort(([left], [right]) => left!.localeCompare(right!))
  const evidence = report.ok
    ? computeDigest(
        JSON.stringify({ ruleId: I18N_RULE_ID, sources, catalogFiles, input, maxStates: opts.maxStates, typescript: ts?.version, localeProfiles: report.localeProfiles })
      )
    : undefined
  const findings: ReceiptFinding[] = report.findings.map((finding) => ({
    code: finding.ruleId,
    severity: finding.severity,
    level: finding.severity === "inconclusive" ? "unverified" : "model-checked",
    location: finding.location ?? `${finding.locale}:${finding.key}`,
    message: finding.message,
    ...(finding.counterexample === undefined ? {} : { counterexample: finding.counterexample }),
  }))
  if (!report.checkedObligations && !findings.length) {
    findings.push({
      code: I18N_RULE_ID,
      severity: "inconclusive",
      level: "unverified",
      location: opts.project.rootDir,
      message: "No locale message or translation-key obligation was available to check.",
    })
  }
  return {
    findings,
    proved: report.ok
      ? [
          {
            ruleId: I18N_RULE_ID,
            subject: "Source locale catalogs and translation calls",
            property: uses.length
              ? `Locale constraints and translation-key coverage across ${uses.length} call paths and ${report.checkedLocales.length} locales`
              : "Locale catalog message constraints",
            level: "model-checked",
            detail: `Checked ${report.checkedObligations} obligations with finite TypeScript path execution and Intl.PluralRules (${model?.steps ?? 0} evaluation steps). Evidence ${evidence}. The model uses the detected catalogs and declared data input types. Locale profiles: ${JSON.stringify(report.localeProfiles)}.`,
          },
        ]
      : [],
    trustBoundary: [],
    coveredRuleIds: new Set([I18N_RULE_ID]),
  }
}

export const locales = batch("locales", rules(I18N_RULE_ID), "extract", runLocales)

import { defineCompilerPlugin, emptyAnalysis, type AnalysisInput, type AnalysisReport } from "../kernel/analysis"
import type { ProjectSnapshot } from "../kernel/types"
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../receipt"
import { CompilerAbortedError } from "../lang/ts/client"
import { isCodeRel, isTsxRel, loadTypeScript } from "../verify/ast-utils"
import { REACT_CODE_TO_RULE } from "../verify/formal-cues"
import type { ReactTreeReport, ReactVerificationReport } from "../verify/react/types"
import { sourceIndex } from "../kernel/sources"
import { getOrCreateDataflowProgram } from "../verify/ts-dataflow"
import { findMountedRoots } from "./react-entry"

type ReactApi = Pick<typeof import("../verify/react/index"), "verifyReactComponent" | "verifyReactTree"> & {
  readonly checkSubscriptionProjections?: typeof import("../verify/react/subscription-check").checkSubscriptionProjections
}
const provider = "react/provider-key-composition"
const titles = new Map([
  ["react/lost-updates", "Batched React updates retain each state change"],
  ["react/async-unmount-race", "A superseded response does not overwrite a newer state update"],
  ["react/strict-mode-idempotency", "Replayed effects preserve resource ownership"],
  ["react/effect-termination", "React update cascades reach a fixed point"],
  ["react/ref-purity", "Render preserves previously committed refs"],
  ["react/sync-external-store-stability", "Reading an unchanged store returns the same snapshot"],
  [provider, "Mounted consumers have their required context"],
  ["react/unstable-list-key", "List keys preserve identity through reorder"],
  ["react/hook-order", "All render paths use the same hook slots"],
])
const scope = (p: ProjectSnapshot) =>
  p.frameworks?.includes("react") === true ||
  p.files.some((path) => isCodeRel(path) && /(?:["'](?:react|react-dom|react-native|preact)(?:\/[^"']+)?["']|\bReact\.)/.test(p.readFile(path) ?? ""))

const verify = async (input: AnalysisInput, api: ReactApi, portable: boolean): Promise<AnalysisReport> => {
  const { enabledRuleIds, project } = input
  const ts = await loadTypeScript()
  const findings: ReceiptFinding[] = []
  const coveredRuleIds = new Set<string>()
  const proved: ReceiptClaim[] = []
  const trust = new Map<string, TrustBoundaryItem>()
  if (!ts)
    return {
      ...emptyAnalysis(),
      findings: [...enabledRuleIds].map((code) => ({
        code,
        location: project.rootDir,
        message: "React analysis requires TypeScript.",
        severity: "inconclusive" as const,
        level: "unverified" as const,
      })),
    }
  const { codeFiles: files, missing } = sourceIndex(input)
  if (input.signal?.aborted)
    return {
      ...emptyAnalysis(),
      findings: [...enabledRuleIds].map((code) => ({
        code,
        location: project.rootDir,
        message: "React analysis was cancelled before lowering.",
        severity: "inconclusive" as const,
        level: "unverified" as const,
      })),
    }
  let program: Awaited<ReturnType<typeof getOrCreateDataflowProgram>>
  try {
    program = await getOrCreateDataflowProgram(ts, files, {
      ...(input.signal ? { signal: input.signal } : {}),
      ...(input.astCache ? { astCache: input.astCache } : {}),
    })
  } catch (error) {
    if (!(error instanceof CompilerAbortedError)) throw error
    return {
      ...emptyAnalysis(),
      findings: [...enabledRuleIds].map((code) => ({
        code,
        location: project.rootDir,
        message: "React analysis was cancelled during dataflow program lowering.",
        severity: "inconclusive" as const,
        level: "unverified" as const,
      })),
    }
  }
  for (const location of missing)
    for (const code of enabledRuleIds)
      findings.push({ code, location, message: "The project source was unavailable during React lowering.", severity: "inconclusive", level: "unverified" })
  const options = { ...input, program, skipSmt: portable || input.skipSmt === true }
  const inScope = (path: string) => !input.onlyFiles || input.onlyFiles.has(path)
  if (!options.skipSmt && !input.skipProve && enabledRuleIds.has("react/strict-mode-idempotency") && api.checkSubscriptionProjections !== undefined) {
    const projected = await api.checkSubscriptionProjections(program, files, input)
    findings.push(...projected.findings)
    proved.push(...projected.proved)
    for (const id of projected.coveredRuleIds) coveredRuleIds.add(id)
    for (const item of projected.trustBoundary) trust.set(item.surface, item)
  }
  const consume = (report: ReactVerificationReport | ReactTreeReport, path: string, tree: boolean) => {
    const failed = new Set<string>()
    const incompleteRules = new Set(report.checked.filter((c) => c.incomplete).map((c) => c.ruleId))
    for (const f of report.findings) {
      const code = REACT_CODE_TO_RULE[f.code]
      if (!enabledRuleIds.has(code) || (code === provider) !== tree) continue
      coveredRuleIds.add(code)
      const source = f.fileName?.replace(/^\//, "") ?? path
      if (!inScope(source) && !inScope(path)) continue
      if (code === "react/async-unmount-race" && f.severity === "info" && f.queue) {
        if (f.queue === "detached" && !incompleteRules.has(code))
          proved.push({
            ruleId: code,
            subject: source + ":" + f.line,
            property: "A local update after unmount cannot render the detached instance.",
            level: f.level,
            detail: f.counterexample ?? f.message,
          })
        continue
      }
      failed.add(code)
      findings.push({
        code,
        location: source + ":" + f.line,
        ...(f.column != null ? { column: f.column } : {}),
        message: f.message,
        level: f.level,
        severity: f.severity === "info" ? "warning" : f.severity,
        ...(f.counterexample !== undefined ? { counterexample: f.counterexample } : {}),
      })
    }
    for (const { ruleId, count, level, incomplete, reasons } of report.checked) {
      if ((ruleId === provider) !== tree || !enabledRuleIds.has(ruleId)) continue
      coveredRuleIds.add(ruleId)
      if (incomplete) {
        const surface = ruleId + " in " + path
        trust.set(surface, { surface, reason: reasons?.join(" ") || "Unresolved render path.", mitigation: "Include the relevant component and hook bodies." })
        continue
      }
      if (!count || level === "unverified" || failed.has(ruleId) || !inScope(path)) continue
      proved.push({
        ruleId,
        subject: path,
        property: titles.get(ruleId) ?? ruleId,
        level,
        detail:
          count +
          " obligation(s) checked in the lowered React model." +
          (ruleId === "react/async-unmount-race" ? " Checked cleanup schedules up to 8 continuations and 96 paths, including one parent update and two request generations." : ""),
      })
    }
    if (report.checked.length) for (const item of report.trustBoundary) trust.set(item.surface, item)
  }
  const componentRules = [...enabledRuleIds].filter((id) => id !== provider)
  if (componentRules.length > 0)
    for (const f of files) {
      if (input.signal?.aborted) {
        for (const code of componentRules)
          findings.push({ code, location: f.path, message: "React analysis was cancelled before all components were checked.", severity: "inconclusive", level: "unverified" })
        break
      }
      if (!inScope(f.path)) continue
      if (!isTsxRel(f.path) && !/react|preact|\buse[A-Z]/.test(f.code)) continue
      const result = await api.verifyReactComponent(f.code, { ...options, fileName: f.path })
      consume(result, f.path, false)
    }
  if (enabledRuleIds.has(provider)) {
    if (input.signal?.aborted) {
      findings.push({
        code: provider,
        location: project.rootDir,
        message: "React provider analysis was cancelled before mounted roots were checked.",
        severity: "inconclusive",
        level: "unverified",
      })
    } else {
      const configured = input.options?.get(provider)?.["rootComponent"]
      const mounts =
        typeof configured === "string"
          ? [{ root: configured, file: input.entry ?? project.rootDir }]
          : await findMountedRoots(
              program,
              files.map((f) => f.path)
            )
      const components = files.map((f) => ({ fileName: f.path, source: f.code, name: f.path }))
      const seen = new Set<string>()
      for (const { root, file } of mounts) {
        if (input.signal?.aborted) {
          findings.push({
            code: provider,
            location: file,
            message: "React provider analysis was cancelled before all mounted roots were checked.",
            severity: "inconclusive",
            level: "unverified",
          })
          break
        }
        if (seen.has(root)) continue
        seen.add(root)
        const tree = await api.verifyReactTree({ ...options, compositionOnly: true, components, rootComponent: root })
        consume(tree, file, true)
      }
    }
  }
  for (const f of findings) if (f.severity === "inconclusive") coveredRuleIds.delete(f.code)
  return { findings, proved, coveredRuleIds, trustBoundary: [...trust.values()] }
}

export const makeReactPlugin = (api: ReactApi, portable: boolean) =>
  defineCompilerPlugin({
    name: "@ontoapp/screenproof/react",
    version: "1.0.0",
    phase: "project",
    rules: [...titles].map(([id, title]) => ({
      id,
      title,
      category: "correctness",
      preset: "recommended",
      defaultSeverity: id === "react/unstable-list-key" ? "warn" : "error",
      proofLevel: id === "react/lost-updates" || id === "react/strict-mode-idempotency" || id === "react/async-unmount-race" ? "bounded-model-checked" : "static-ir-proved",
      needs: id === "react/effect-termination" && !portable ? ["ast", "model-checker", "smt"] : ["ast", "model-checker"],
      trustBoundary: "Checks reachable states in the lowered render, event and commit model. Opaque callbacks and unresolved paths are recorded separately.",
      appliesTo: scope,
      pack: "react",
      ...(id === provider ? { optionsSchema: { type: "object", properties: { rootComponent: { type: "string" } }, additionalProperties: false } } : {}),
    })),
    run: async (input) => verify(input, api, portable),
  })

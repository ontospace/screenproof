import { defineCompilerPlugin, emptyAnalysis } from "../kernel/analysis"
import { sourceIndex } from "../kernel/sources"
import { isCodeRel } from "../verify/ast-utils"
import { checkJsonFile, JSON_BOUNDARY, JSON_RUNTIME } from "../verify/json-runtime"
import { verifySources } from "./project-source"

const candidate = (file: { code: string }) => file.code.includes("JSON") || file.code.includes("\\u")
const names = (list: unknown): string[] => (Array.isArray(list) ? list.filter((v): v is string => typeof v === "string") : [])

export const jsonRuntimePlugin = defineCompilerPlugin({
  name: "@ontoapp/screenproof/json-runtime",
  version: "1.0.0",
  phase: "source",
  rules: [
    {
      id: JSON_RUNTIME,
      pack: "core",
      title: "Uncaught JSON parsing, property access and string conversion exceptions",
      category: "correctness",
      preset: "recommended",
      defaultSeverity: "error",
      proofLevel: "model-checked",
      needs: ["ast", "model-checker"],
      trustBoundary: JSON_BOUNDARY,
      optionsSchema: { type: "object", properties: { stringSources: { type: "array" }, stringPrinters: { type: "array" } }, additionalProperties: false },
      appliesTo: (p) => p.files.some(isCodeRel),
    },
  ],
  run: async (input) => {
    const { codeFiles, missing } = sourceIndex(input)
    if (!missing.length && !codeFiles.some(candidate)) return emptyAnalysis()
    const settings = input.options?.get(JSON_RUNTIME)
    return verifySources(input, JSON_RUNTIME, async (source, { program, findings, proved, boundary }) => {
      if (!candidate(source)) return
      const result = await checkJsonFile(program, source.path, {
        stringSources: names(settings?.stringSources),
        stringPrinters: names(settings?.stringPrinters),
        maxStates: input.maxStates,
        signal: input.signal,
        timeoutMs: input.timeoutMs,
      })
      if (!result.findings.length && !result.proved.length) return
      findings.push(...result.findings)
      proved.push(...result.proved)
      boundary.set(JSON_RUNTIME, {
        surface: JSON_RUNTIME,
        reason: JSON_BOUNDARY,
        mitigation: "Provide local implementations or declare stringSources and stringPrinters for external functions.",
      })
    })
  },
})

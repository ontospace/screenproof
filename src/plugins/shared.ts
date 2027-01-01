// Project inputs and finding construction shared by portable rule packs.
import type { ProjectSnapshot, RuleContext, RuleDiagnostic } from "../kernel/types"
import type { EngineReceipt, ProofLevel } from "../receipt"

export const isCodeFile = (path: string): boolean => /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(path) && !/\.(?:test|spec)\.[cm]?[jt]sx?$/.test(path)

export const isTsxFile = (path: string): boolean => /\.(?:tsx|jsx)$/.test(path) && !/\.(?:test|spec)\.[jt]sx$/.test(path)

export const isCssFile = (path: string): boolean => /\.css$/i.test(path)

export const isHtmlFile = (path: string): boolean => /\.html?$/i.test(path)

export const hasAnyFile = (project: ProjectSnapshot, pred: (relPath: string) => boolean): boolean => project.files.some(pred)

export { readMatchingJson } from "./model-input"

export const readTextFiles = (project: ProjectSnapshot, pred: (relPath: string) => boolean): readonly { readonly path: string; readonly content: string }[] => {
  const out: { path: string; content: string }[] = []
  for (const file of project.files) {
    if (!pred(file)) continue
    const content = project.readFile(file)
    if (content !== undefined) out.push({ path: file, content })
  }
  return out
}

export const makeDiag = (input: {
  readonly ctx: RuleContext
  readonly location: string
  readonly message: string
  readonly proofLevel: ProofLevel
  readonly severity?: RuleDiagnostic["severity"]
  readonly receipt?: EngineReceipt
  readonly counterexample?: string
  readonly replayToken?: string
}): RuleDiagnostic => ({
  ruleId: input.ctx.ruleId,
  severity: input.severity ?? "error",
  location: input.location,
  message: input.message,
  proofLevel: input.proofLevel,
  ...(input.receipt !== undefined ? { receipt: input.receipt } : {}),
  ...(input.counterexample !== undefined ? { counterexample: input.counterexample } : {}),
  ...(input.replayToken !== undefined ? { replayToken: input.replayToken } : {}),
})

// lemmascript-exempt(io-adapter): Shared browser-safe helpers for declarative Screenproof plugin packs.
import type { ProjectSnapshot, RuleContext, RuleDiagnostic } from "../kernel/types"
import type { EngineReceipt, ProofLevel } from "../receipt"

export const isCodeFile = (path: string): boolean => /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(path) && !/\.(?:test|spec)\.[cm]?[jt]sx?$/.test(path)

export const isTsxFile = (path: string): boolean => /\.(?:tsx|jsx)$/.test(path) && !/\.(?:test|spec)\.[jt]sx$/.test(path)

export const isCssFile = (path: string): boolean => /\.css$/i.test(path)

export const isHtmlFile = (path: string): boolean => /\.html?$/i.test(path)

export const isJsonFile = (path: string): boolean => /\.json$/i.test(path)

export const hasAnyFile = (project: ProjectSnapshot, pred: (relPath: string) => boolean): boolean => project.files.some(pred)

export const readMatchingJson = <T>(project: ProjectSnapshot, pattern: RegExp): readonly { readonly path: string; readonly data: T }[] => {
  const out: { path: string; data: T }[] = []
  for (const file of project.files) {
    if (!pattern.test(file)) continue
    const raw = project.readFile(file)
    if (raw === undefined) continue
    try {
      out.push({ path: file, data: JSON.parse(raw) as T })
    } catch {
      // Malformed JSON is handled by the caller or skipped safely.
    }
  }
  return out
}

export const readTextFiles = (project: ProjectSnapshot, pred: (relPath: string) => boolean): readonly { readonly path: string; readonly content: string }[] => {
  const out: { path: string; content: string }[] = []
  for (const file of project.files) {
    if (!pred(file)) continue
    const content = project.readFile(file)
    if (content !== undefined) out.push({ path: file, content })
  }
  return out
}

export const findLine = (content: string, index: number): number => {
  let line = 1
  const end = Math.min(index, content.length)
  for (let i = 0; i < end; i += 1) {
    if (content.charCodeAt(i) === 10) line += 1
  }
  return line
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

export const scanRegexDiagnostics = (input: {
  readonly ctx: RuleContext
  readonly files: readonly { readonly path: string; readonly content: string }[]
  readonly pattern: RegExp
  readonly message: (match: RegExpExecArray) => string
  readonly proofLevel?: ProofLevel
  readonly severity?: RuleDiagnostic["severity"]
  readonly filter?: (match: RegExpExecArray, content: string, lineText: string) => boolean
}): readonly RuleDiagnostic[] => {
  const out: RuleDiagnostic[] = []
  const flags = input.pattern.flags.includes("g") ? input.pattern.flags : `${input.pattern.flags}g`
  for (const file of input.files) {
    const re = new RegExp(input.pattern.source, flags)
    const lines = file.content.split("\n")
    let match = re.exec(file.content)
    while (match !== null) {
      const line = findLine(file.content, match.index)
      const lineText = lines[line - 1] ?? ""
      if (input.filter === undefined || input.filter(match, file.content, lineText)) {
        out.push(
          makeDiag({
            ctx: input.ctx,
            location: `${file.path}:${line}`,
            message: input.message(match),
            proofLevel: input.proofLevel ?? "static-ir-proved",
            severity: input.severity ?? "error",
          })
        )
      }
      if (match[0].length === 0) re.lastIndex += 1
      match = re.exec(file.content)
    }
  }
  return out
}

export const maybeCheckSmt = async (ctx: RuleContext, smt2: string, location: string, message: string): Promise<RuleDiagnostic | undefined> => {
  const res = await ctx.smt.check(smt2, { logic: "QF_LRA", timeoutMs: ctx.engines.z3TimeoutMs })
  if (res.status === "sat") {
    return makeDiag({
      ctx,
      location,
      message,
      proofLevel: "static-ir-proved",
      ...(res.model !== undefined ? { counterexample: res.model } : {}),
    })
  }
  return undefined
}

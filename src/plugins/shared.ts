// lemmascript-exempt(io-adapter): Fast shared browser-safe helpers for Screenproof plugin packs with O(log L) lazy line indexing.
import type { ProjectSnapshot, RuleContext, RuleDiagnostic } from "../kernel/types"
import type { EngineReceipt, ProofLevel } from "../receipt"

export const isCodeFile = (path: string): boolean => /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(path) && !/\.(?:test|spec)\.[cm]?[jt]sx?$/.test(path)

export const isTsxFile = (path: string): boolean => /\.(?:tsx|jsx)$/.test(path) && !/\.(?:test|spec)\.[jt]sx$/.test(path)

export const isCssFile = (path: string): boolean => /\.css$/i.test(path)

export const isHtmlFile = (path: string): boolean => /\.html?$/i.test(path)

export const isJsonFile = (path: string): boolean => /\.json$/i.test(path)

export const hasAnyFile = (project: ProjectSnapshot, pred: (relPath: string) => boolean): boolean => project.files.some(pred)

export const readMatchingJson = <T>(project: ProjectSnapshot, pattern: RegExp, ctx?: RuleContext): readonly { readonly path: string; readonly data: T }[] => {
  const read = (): readonly { readonly path: string; readonly data: T }[] => {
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
  return ctx?.memo ? ctx.memo(`json:${pattern.source}:${pattern.flags}`, read) : read()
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

const buildLineStarts = (content: string): number[] => {
  const starts: number[] = [0]
  for (let i = 0; i < content.length; i += 1) {
    if (content.charCodeAt(i) === 10) starts.push(i + 1)
  }
  return starts
}

const lineNumberAt = (starts: readonly number[], index: number): number => {
  let lo = 0
  let hi = starts.length - 1
  while (lo <= hi) {
    const mid = (lo + hi) >>> 1
    if ((starts[mid] ?? 0) <= index) lo = mid + 1
    else hi = mid - 1
  }
  return Math.max(1, hi + 1)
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
  readonly precheck?: string
  readonly filter?: (match: RegExpExecArray, content: string, lineText: string) => boolean
}): readonly RuleDiagnostic[] => {
  const out: RuleDiagnostic[] = []
  const flags = input.pattern.flags.includes("g") ? input.pattern.flags : `${input.pattern.flags}g`
  const re = new RegExp(input.pattern.source, flags)
  for (const file of input.files) {
    if (input.precheck !== undefined && !file.content.includes(input.precheck)) continue
    re.lastIndex = 0
    let match = re.exec(file.content)
    if (match === null) continue
    const starts = buildLineStarts(file.content)
    while (match !== null) {
      const line = lineNumberAt(starts, match.index)
      const lineStart = starts[line - 1] ?? 0
      const lineEnd = line < starts.length ? (starts[line] ?? file.content.length) - 1 : file.content.length
      const lineText = input.filter !== undefined ? file.content.slice(lineStart, lineEnd) : ""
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

// SMT-LIB is a sequence of S-expressions. A string, comment or quoted symbol
// may contain entire commands. All VC decisions use the same lexical spans.
import { scanSmtTokens } from "./smt-output"

export interface SmtForm {
  readonly start: number
  readonly end: number
  readonly text: string
  readonly head: string
  readonly tokens: readonly string[]
}

export interface SmtScript {
  readonly forms: readonly SmtForm[]
  readonly checked: boolean
  readonly error?: string
}

export const parseSmtScript = (source: string): SmtScript => {
  const forms: SmtForm[] = []
  let checked = false
  let exited = false
  let error: string | undefined
  let failure: string | undefined
  const fail = (reason: string): false => {
    failure = reason
    return false
  }
  let start = 0
  let depth = 0
  let tokens: string[] = []
  scanSmtTokens(source, (kind, tokenStart, end) => {
    if (exited) error ??= "Command after exit."
    if (kind === "open") {
      if (depth === 0) {
        start = tokenStart
        tokens = []
      }
      depth += 1
      return true
    }
    if (depth === 0) return fail("Unexpected text outside SMT command.")
    if (kind === "unclosed") return fail("Unclosed string or quoted symbol.")
    if (kind !== "close") {
      tokens.push(kind === "string" ? '""' : source.slice(tokenStart, end))
      return true
    }
    depth -= 1
    if (depth > 0) return true
    const head = tokens[0]
    if (!head) return fail("Empty SMT command.")
    forms.push({ start, end, text: source.slice(start, end), head, tokens })
    if (head === "check-sat") {
      if (checked || tokens.length !== 1) error ??= "Expected one check-sat."
      checked = true
    } else if (head === "exit") {
      if (!checked) error ??= "Exit before check-sat."
      exited = true
    } else if (["get-model", "get-value", "get-unsat-core", "get-info", "get-proof", "get-assignment"].includes(head)) {
      if (!checked) error ??= "Solver result requested before check-sat."
    } else if (checked) error ??= "The verification condition changes after check-sat."
    else if (!/^(?:set-logic|set-option|set-info|assert|declare-(?:const|fun|sort|datatype|datatypes)|define-(?:const|fun|sort|fun-rec|funs-rec))$/.test(head)) {
      error ??= "Expected a single verification condition. Unsupported command " + head + "."
    }
    return true
  })
  if (failure === undefined && depth > 0) fail("Unclosed SMT command.")
  if (failure !== undefined) return { forms, checked, error: failure }
  return { forms, checked, ...(error ? { error } : {}) }
}

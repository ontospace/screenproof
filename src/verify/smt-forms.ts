// SMT-LIB is a sequence of S-expressions. A string, comment or quoted symbol
// may contain entire commands. All VC decisions use the same lexical spans.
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
  const fail = (reason: string): SmtScript => ({ forms, checked, error: reason })
  let start = 0
  let depth = 0
  let i = 0
  let tokens: string[] = []
  while (i < source.length) {
    const c = source[i]!
    if (/\s/.test(c)) {
      i += 1
      continue
    }
    if (c === ";") {
      while (i < source.length && source[i] !== "\n" && source[i] !== "\r") i += 1
      continue
    }
    if (exited) error ??= "Command after exit."
    if (c === "(") {
      if (depth === 0) {
        start = i
        tokens = []
      }
      depth += 1
      i += 1
      continue
    }
    if (depth === 0) return fail("Unexpected text outside SMT command.")
    if (c === ")") {
      depth -= 1
      i += 1
      if (depth > 0) continue
      const head = tokens[0]
      if (!head) return fail("Empty SMT command.")
      forms.push({ start, end: i, text: source.slice(start, i), head, tokens })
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
      continue
    }
    const tokenStart = i
    if (c === '"' || c === "|") {
      let closed = false
      i += 1
      while (i < source.length) {
        if (source[i++] !== c) continue
        if (c === '"' && source[i] === '"') {
          i += 1
          continue
        }
        closed = true
        break
      }
      if (!closed) return fail("Unclosed string or quoted symbol.")
      tokens.push(c === '"' ? '""' : source.slice(tokenStart, i))
    } else {
      while (i < source.length && !/[\s();"|]/.test(source[i]!)) i += 1
      tokens.push(source.slice(tokenStart, i))
    }
  }
  if (depth) return fail("Unclosed SMT command.")
  return { forms, checked, ...(error ? { error } : {}) }
}

// Tokenizer and recursive-descent parser for LemmaScript/Dafny contract expressions.
import type { IrExpr } from "./types"

interface Tok {
  readonly kind: "id" | "num" | "str" | "op" | "eof"
  readonly text: string
}

const tokenizeContract = (src: string): readonly Tok[] => {
  const tokens: Tok[] = []
  let i = 0
  while (i < src.length) {
    const ch = src[i]!
    if (/\s/.test(ch)) {
      i += 1
      continue
    }
    if (ch === '"' || ch === "'") {
      const q = ch
      let s = ""
      i += 1
      while (i < src.length && src[i] !== q) {
        if (src[i] === "\\" && i + 1 < src.length) {
          s += src[i + 1]!
          i += 2
        } else {
          s += src[i]!
          i += 1
        }
      }
      i += 1
      tokens.push({ kind: "str", text: s })
      continue
    }
    if (ch === "\\" && src.slice(i, i + 7) === "\\result") {
      tokens.push({ kind: "id", text: "\\result" })
      i += 7
      continue
    }
    const four = src.slice(i, i + 4)
    if (four === "<==>") {
      tokens.push({ kind: "op", text: four })
      i += 4
      continue
    }
    const three = src.slice(i, i + 3)
    if (three === "==>" || three === "===" || three === "!==") {
      tokens.push({ kind: "op", text: three })
      i += 3
      continue
    }
    const two = src.slice(i, i + 2)
    if (two === "==" || two === "!=" || two === "<=" || two === ">=" || two === "&&" || two === "||" || two === "::" || two === "??") {
      tokens.push({ kind: "op", text: two })
      i += 2
      continue
    }
    if (/[0-9]/.test(ch)) {
      let n = ""
      while (i < src.length && /[0-9.]/.test(src[i]!)) {
        n += src[i]!
        i += 1
      }
      tokens.push({ kind: "num", text: n })
      continue
    }
    if (/[A-Za-z_$]/.test(ch)) {
      let id = ""
      while (i < src.length && /[A-Za-z0-9_$]/.test(src[i]!)) {
        id += src[i]!
        i += 1
      }
      tokens.push({ kind: "id", text: id })
      continue
    }
    tokens.push({ kind: "op", text: ch })
    i += 1
  }
  tokens.push({ kind: "eof", text: "" })
  return tokens
}

export type MethodLowerFn = (
  target: IrExpr,
  method: string,
  args: readonly IrExpr[],
  usePrelude: (helper: string) => void,
  varTypes: ReadonlyMap<string, "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown"> | undefined
) => IrExpr | undefined

export interface ContractExprCtx {
  readonly usePrelude: (helper: string) => void
  readonly varTypes?: ReadonlyMap<string, "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown">
  readonly lowerMethod?: MethodLowerFn
}

/** Parse a LemmaScript/Dafny contract expression string into an `IrExpr`. */
export const parseContractExpr = (src: string, ctx: ContractExprCtx): IrExpr => {
  const toks = tokenizeContract(src)
  let pos = 0
  const peek = (): Tok => toks[pos] ?? { kind: "eof", text: "" }
  const next = (): Tok => toks[pos++] ?? { kind: "eof", text: "" }
  const eatOp = (op: string): boolean => {
    if (peek().kind === "op" && peek().text === op) {
      pos += 1
      return true
    }
    return false
  }

  const parseIff = (): IrExpr => {
    let left = parseImp()
    while (eatOp("<==>")) left = { kind: "binop", op: "<==>", left, right: parseImp() }
    return left
  }
  const parseImp = (): IrExpr => {
    const left = parseTernary()
    if (eatOp("==>")) return { kind: "binop", op: "==>", left, right: parseImp() }
    return left
  }
  const parseTernary = (): IrExpr => {
    const cond = parseOr()
    if (eatOp("?")) {
      const thenExpr = parseIff()
      eatOp(":")
      const elseExpr = parseIff()
      return { kind: "ternary", cond, thenExpr, elseExpr }
    }
    return cond
  }
  const parseOr = (): IrExpr => {
    let left = parseAnd()
    while (eatOp("||")) left = { kind: "binop", op: "||", left, right: parseAnd() }
    return left
  }
  const parseAnd = (): IrExpr => {
    let left = parseEq()
    while (eatOp("&&")) left = { kind: "binop", op: "&&", left, right: parseEq() }
    return left
  }
  const parseEq = (): IrExpr => {
    let left = parseRel()
    while (true) {
      if (eatOp("==") || eatOp("===")) left = { kind: "binop", op: "==", left, right: parseRel() }
      else if (eatOp("!=") || eatOp("!==")) left = { kind: "binop", op: "!=", left, right: parseRel() }
      else break
    }
    return left
  }
  const parseRel = (): IrExpr => {
    let left = parseAdd()
    while (true) {
      if (eatOp("<")) left = { kind: "binop", op: "<", left, right: parseAdd() }
      else if (eatOp("<=")) left = { kind: "binop", op: "<=", left, right: parseAdd() }
      else if (eatOp(">")) left = { kind: "binop", op: ">", left, right: parseAdd() }
      else if (eatOp(">=")) left = { kind: "binop", op: ">=", left, right: parseAdd() }
      else if (peek().kind === "id" && peek().text === "in") {
        next()
        left = { kind: "binop", op: "in", left, right: parseAdd() }
      } else if (peek().kind === "op" && peek().text === "!" && toks[pos + 1]?.text === "in") {
        next()
        next()
        left = { kind: "binop", op: "!in", left, right: parseAdd() }
      } else break
    }
    return left
  }
  const parseAdd = (): IrExpr => {
    let left = parseMul()
    while (true) {
      if (eatOp("+")) left = { kind: "binop", op: "+", left, right: parseMul() }
      else if (eatOp("-")) left = { kind: "binop", op: "-", left, right: parseMul() }
      else break
    }
    return left
  }
  const parseMul = (): IrExpr => {
    let left = parseUnary()
    while (true) {
      if (eatOp("*")) left = { kind: "binop", op: "*", left, right: parseUnary() }
      else if (eatOp("/")) left = { kind: "binop", op: "/", left, right: parseUnary() }
      else if (eatOp("%")) left = { kind: "binop", op: "%", left, right: parseUnary() }
      else break
    }
    return left
  }
  const parseUnary = (): IrExpr => {
    if (eatOp("!")) return { kind: "unop", op: "!", expr: parseUnary() }
    if (eatOp("-")) return { kind: "unop", op: "-", expr: parseUnary() }
    return parsePostfix()
  }
  const parseQuant = (q: "forall" | "exists"): IrExpr => {
    if (eatOp("(")) {
      const vars: { name: string }[] = []
      while (peek().kind === "id") {
        const isLastOrNextComma = toks[pos + 1]?.kind === "op" && toks[pos + 1]?.text === ","
        vars.push({ name: next().text })
        if (!isLastOrNextComma) break
        eatOp(",")
        if (peek().kind !== "id" || toks[pos + 1]?.text !== ",") break
      }
      const body = parseIff()
      eatOp(")")
      return { kind: "quant", quantifier: q, vars: vars.length > 0 ? vars : [{ name: "k" }], body }
    }
    const vars: { name: string }[] = []
    while (peek().kind === "id") {
      vars.push({ name: next().text })
      if (!eatOp(",")) break
    }
    eatOp("::")
    return { kind: "quant", quantifier: q, vars, body: parseIff() }
  }
  const parseArgs = (): IrExpr[] => {
    const args: IrExpr[] = []
    if (!eatOp(")")) {
      do {
        args.push(parseIff())
      } while (eatOp(","))
      eatOp(")")
    }
    return args
  }
  const parsePrimary = (): IrExpr => {
    const tok = peek()
    if (tok.kind === "num") {
      next()
      return tok.text.includes(".") ? { kind: "real", value: Number(tok.text), raw: tok.text } : { kind: "int", value: Number(tok.text) }
    }
    if (tok.kind === "str") {
      next()
      return { kind: "string", value: tok.text }
    }
    if (tok.kind === "op" && tok.text === "(") {
      next()
      const inner = parseIff()
      eatOp(")")
      return inner
    }
    if (tok.kind === "op" && tok.text === "[") {
      next()
      const elems: IrExpr[] = []
      if (!eatOp("]")) {
        do {
          elems.push(parseIff())
        } while (eatOp(","))
        eatOp("]")
      }
      return { kind: "seq", elems }
    }
    if (tok.kind === "op" && tok.text === "|") {
      next()
      const inner = parseIff()
      eatOp("|")
      return { kind: "len", target: inner }
    }
    if (tok.kind === "id") {
      next()
      if (tok.text === "\\result") return { kind: "result" }
      if (tok.text === "true") return { kind: "bool", value: true }
      if (tok.text === "false") return { kind: "bool", value: false }
      if (tok.text === "null") return { kind: "null" }
      if (tok.text === "forall" || tok.text === "exists") return parseQuant(tok.text)
      if (tok.text === "old" && eatOp("(")) {
        const inner = parseIff()
        eatOp(")")
        return { kind: "old", expr: inner }
      }
      if (eatOp("(")) return { kind: "call", name: tok.text, args: parseArgs() }
      return { kind: "var", name: tok.text }
    }
    next()
    return { kind: "raw", code: tok.text || "true" }
  }
  const parsePostfix = (): IrExpr => {
    let expr = parsePrimary()
    while (true) {
      if (eatOp(".")) {
        const prop = next().text
        if (eatOp("(")) {
          const args = parseArgs()
          const lowered = ctx.lowerMethod?.(expr, prop, args, ctx.usePrelude, ctx.varTypes)
          expr = lowered ?? { kind: "call", name: prop, args: [expr, ...args] }
        } else if (prop === "length" || prop === "size") {
          expr = { kind: "len", target: expr }
        } else {
          expr = { kind: "field", target: expr, field: prop }
        }
      } else if (eatOp("[")) {
        const idx = parseIff()
        eatOp("]")
        expr = { kind: "index", target: expr, index: idx }
      } else break
    }
    return expr
  }
  return parseIff()
}

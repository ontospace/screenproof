import { NUMBER_PREDICATES } from "./number-predicates"
// Tokenizer and recursive-descent parser for LemmaScript/Dafny contract expressions.
import type { IrExpr } from "./types"

interface Tok {
  readonly kind: "id" | "num" | "str" | "op" | "eof"
  readonly text: string
}

const unescapeChar = (src: string, idx: number): { readonly ch: string; readonly nextIdx: number } => {
  const esc = src[idx]!
  switch (esc) {
    case "n":
      return { ch: "\n", nextIdx: idx + 1 }
    case "r":
      return { ch: "\r", nextIdx: idx + 1 }
    case "t":
      return { ch: "\t", nextIdx: idx + 1 }
    case "v":
      return { ch: "\v", nextIdx: idx + 1 }
    case "f":
      return { ch: "\f", nextIdx: idx + 1 }
    case "b":
      return { ch: "\b", nextIdx: idx + 1 }
    case "0":
      return { ch: "\0", nextIdx: idx + 1 }
    case "x": {
      const hex = src.slice(idx + 1, idx + 3)
      if (/^[0-9a-fA-F]{2}$/.test(hex)) return { ch: String.fromCharCode(Number.parseInt(hex, 16)), nextIdx: idx + 3 }
      throw new SyntaxError("Invalid character escape")
    }
    case "u": {
      if (src[idx + 1] === "{") {
        const close = src.indexOf("}", idx + 2)
        if (close > idx + 2) {
          const hex = src.slice(idx + 2, close)
          if (/^[0-9a-fA-F]+$/.test(hex) && Number.parseInt(hex, 16) <= 0x10ffff) return { ch: String.fromCodePoint(Number.parseInt(hex, 16)), nextIdx: close + 1 }
        }
      }
      const hex = src.slice(idx + 1, idx + 5)
      if (/^[0-9a-fA-F]{4}$/.test(hex)) return { ch: String.fromCharCode(Number.parseInt(hex, 16)), nextIdx: idx + 5 }
      throw new SyntaxError("Invalid character escape")
    }
    default:
      return { ch: esc, nextIdx: idx + 1 }
  }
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
          const u = unescapeChar(src, i + 1)
          s += u.ch
          i = u.nextIdx
        } else {
          s += src[i]!
          i += 1
        }
      }
      if (src[i] !== q) throw new SyntaxError("Unterminated string")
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
    if (two === "==" || two === "!=" || two === "<=" || two === ">=" || two === "&&" || two === "||" || two === "::" || two === "?." || two === "??" || two === "**") {
      tokens.push({ kind: "op", text: two })
      i += 2
      continue
    }
    if (/[0-9]/.test(ch) || (ch === "." && /[0-9]/.test(src[i + 1] ?? ""))) {
      const literal =
        /^(?:0[xX][0-9a-fA-F](?:_?[0-9a-fA-F])*n?|0[bB][01](?:_?[01])*n?|0[oO][0-7](?:_?[0-7])*n?|[0-9](?:_?[0-9])*n|(?:[0-9](?:_?[0-9])*(?:\.(?:[0-9](?:_?[0-9])*)?)?|\.[0-9](?:_?[0-9])*)(?:[eE][+-]?[0-9](?:_?[0-9])*)?)/.exec(
          src.slice(i)
        )
      if (literal === null) throw new SyntaxError("Invalid numeric literal")
      tokens.push({ kind: "num", text: literal[0].replaceAll("_", "") })
      i += literal[0].length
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
) => Promise<IrExpr | undefined>

export interface ContractExprCtx {
  readonly usePrelude: (helper: string) => void
  readonly varTypes?: ReadonlyMap<string, "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown">
  readonly allowBareResult?: boolean
  readonly lowerMethod?: MethodLowerFn
  readonly lowerIntrinsic?: (name: string, member: string | undefined, args: readonly IrExpr[]) => Promise<IrExpr | undefined>
  readonly lowerConstant?: (name: string, member?: string) => Promise<IrExpr | undefined>
}

/** Parse a LemmaScript/Dafny contract expression string into an `IrExpr`. */
const parseExpression = async (src: string, ctx: ContractExprCtx): Promise<IrExpr> => {
  const toks = tokenizeContract(src)
  let pos = 0
  const boundVars = new Set<string>()
  const peek = (): Tok => toks[pos] ?? { kind: "eof", text: "" }
  const next = (): Tok => toks[pos++] ?? { kind: "eof", text: "" }
  const eatOp = (op: string): boolean => {
    if (peek().kind === "op" && peek().text === op) {
      pos += 1
      return true
    }
    return false
  }

  const expectOp = (op: string): void => {
    if (!eatOp(op)) throw new SyntaxError("Missing " + op)
  }

  const parseIff = async (): Promise<IrExpr> => {
    let left = await parseImp()
    while (eatOp("<==>")) left = { kind: "binop", op: "<==>", left, right: await parseImp() }
    return left
  }
  const parseImp = async (): Promise<IrExpr> => {
    const left = await parseTernary()
    if (eatOp("==>")) return { kind: "binop", op: "==>", left, right: await parseImp() }
    return left
  }
  const parseTernary = async (): Promise<IrExpr> => {
    let cond = await parseOr()
    while (eatOp("??")) cond = { kind: "call", name: "JsNullishCoalesce", args: [cond, await parseOr()] }
    if (eatOp("?")) {
      const thenExpr = await parseIff()
      expectOp(":")
      const elseExpr = await parseIff()
      return { kind: "ternary", cond, thenExpr, elseExpr }
    }
    return cond
  }
  const parseOr = async (): Promise<IrExpr> => {
    let left = await parseAnd()
    while (eatOp("||")) left = { kind: "binop", op: "||", left, right: await parseAnd() }
    return left
  }
  const parseAnd = async (): Promise<IrExpr> => {
    let left = await parseEq()
    while (eatOp("&&")) left = { kind: "binop", op: "&&", left, right: await parseEq() }
    return left
  }
  const parseEq = async (): Promise<IrExpr> => {
    let left = await parseRel()
    while (peek().kind === "op" && ["==", "===", "!=", "!=="].includes(peek().text)) {
      const token = next().text
      left = { kind: "binop", op: token.startsWith("!") ? "!=" : "==", left, right: await parseRel(), strict: token.length === 3 }
    }
    return left
  }
  const parseRel = async (): Promise<IrExpr> => {
    let left = await parseAdd()
    while (true) {
      if (eatOp("<")) left = { kind: "binop", op: "<", left, right: await parseAdd() }
      else if (eatOp("<=")) left = { kind: "binop", op: "<=", left, right: await parseAdd() }
      else if (eatOp(">")) left = { kind: "binop", op: ">", left, right: await parseAdd() }
      else if (eatOp(">=")) left = { kind: "binop", op: ">=", left, right: await parseAdd() }
      else if (peek().kind === "id" && peek().text === "in") {
        next()
        left = { kind: "binop", op: "in", left, right: await parseAdd() }
      } else if (peek().kind === "op" && peek().text === "!" && toks[pos + 1]?.text === "in") {
        next()
        next()
        left = { kind: "binop", op: "!in", left, right: await parseAdd() }
      } else break
    }
    return left
  }
  const parseAdd = async (): Promise<IrExpr> => {
    let left = await parseMul()
    while (true) {
      if (eatOp("+")) left = { kind: "binop", op: "+", left, right: await parseMul() }
      else if (eatOp("-")) left = { kind: "binop", op: "-", left, right: await parseMul() }
      else break
    }
    return left
  }
  const parseMul = async (): Promise<IrExpr> => {
    let left = await parseUnary()
    while (true) {
      if (eatOp("*")) left = { kind: "binop", op: "*", left, right: await parseUnary() }
      else if (eatOp("/")) left = { kind: "binop", op: "/", left, right: await parseUnary() }
      else if (eatOp("%")) left = { kind: "binop", op: "%", left, right: await parseUnary() }
      else break
    }
    return left
  }
  const parseUnary = async (): Promise<IrExpr> => {
    if (eatOp("!")) return { kind: "unop", op: "!", expr: await parseUnary() }
    if (eatOp("-")) return { kind: "unop", op: "-", expr: await parseUnary() }
    return await parsePow()
  }
  const parsePow = async (): Promise<IrExpr> => {
    const base = await parsePostfix()
    if (eatOp("**")) {
      ctx.usePrelude("IntPow")
      return { kind: "call", name: "IntPow", args: [base, await parseUnary()] }
    }
    return base
  }
  const parseQuantType = (rawType: string): import("./types").IrType | undefined => {
    const trimmed = rawType.trim()
    if (trimmed === "nat" || trimmed === "int" || trimmed === "real" || trimmed === "bool" || trimmed === "string") {
      return { kind: "prim", name: trimmed }
    }
    if (trimmed === "number") return { kind: "prim", name: "int" }
    if (/^[a-zA-Z_$][a-zA-Z0-9_$]*$/.test(trimmed)) return { kind: "named", name: trimmed }
    throw new SyntaxError("Unsupported quantifier type")
  }
  const withBoundVars = async (vars: readonly { name: string }[], fn: () => IrExpr | Promise<IrExpr>): Promise<IrExpr> => {
    const added = vars.map((v) => v.name).filter((n) => !boundVars.has(n))
    for (const n of added) boundVars.add(n)
    const body = await fn()
    for (const n of added) boundVars.delete(n)
    return body
  }
  const parseQuant = async (q: "forall" | "exists"): Promise<IrExpr> => {
    if (eatOp("(")) {
      const vars: { name: string; type?: import("./types").IrType }[] = []
      while (peek().kind === "id") {
        const nextTok = toks[pos + 1]
        const isQuantVar = nextTok?.kind === "op" && (nextTok.text === "," || nextTok.text === ":")
        if (!isQuantVar) break
        const name = next().text
        let type: import("./types").IrType | undefined
        if (eatOp(":")) {
          const typeParts: string[] = []
          while (peek().kind !== "eof" && !(peek().kind === "op" && (peek().text === "," || peek().text === "::" || peek().text === ")"))) typeParts.push(next().text)
          type = parseQuantType(typeParts.join(""))
        }
        vars.push(type !== undefined ? { name, type } : { name })
        if (eatOp("::")) break
        if (!eatOp(",")) break
        const look = toks[pos + 1]
        if (!(peek().kind === "id" && look?.kind === "op" && (look.text === ":" || look.text === ","))) break
      }
      if (vars.length === 0) throw new SyntaxError("Missing quantifier binder")
      const qVars = vars
      const body = await withBoundVars(qVars, parseIff)
      expectOp(")")
      return { kind: "quant", quantifier: q, vars: qVars, body }
    }
    const vars: { name: string; type?: import("./types").IrType }[] = []
    while (peek().kind === "id") {
      const name = next().text
      let type: import("./types").IrType | undefined
      if (eatOp(":")) {
        const typeParts: string[] = []
        while (peek().kind !== "eof" && !(peek().kind === "op" && (peek().text === "," || peek().text === "::"))) typeParts.push(next().text)
        type = parseQuantType(typeParts.join(""))
      }
      vars.push(type !== undefined ? { name, type } : { name })
      if (!eatOp(",")) break
    }
    if (vars.length === 0) throw new SyntaxError("Missing quantifier binder")
    expectOp("::")
    return { kind: "quant", quantifier: q, vars, body: await withBoundVars(vars, parseIff) }
  }
  const parseArgs = async (): Promise<IrExpr[]> => {
    const args: IrExpr[] = []
    if (!eatOp(")")) {
      do {
        args.push(await parseIff())
      } while (eatOp(","))
      expectOp(")")
    }
    return args
  }
  const parsePrimary = async (): Promise<IrExpr> => {
    const tok = peek()
    if (tok.kind === "num") {
      next()
      if (tok.text.endsWith("n")) {
        const raw = BigInt(tok.text.slice(0, -1)).toString()
        return { kind: "int", value: Number(raw), raw }
      }
      const value = Number(tok.text)
      if (!Number.isFinite(value)) throw new SyntaxError("Nonfinite numeric literal")
      return tok.text.includes(".") || !Number.isSafeInteger(value) ? { kind: "real", value, raw: String(value) } : { kind: "int", value }
    }
    if (tok.kind === "str") {
      next()
      return { kind: "string", value: tok.text }
    }
    if (tok.kind === "op" && tok.text === "(") {
      next()
      const inner = await parseIff()
      expectOp(")")
      return inner
    }
    if (tok.kind === "op" && tok.text === "[") {
      next()
      const elems: IrExpr[] = []
      if (!eatOp("]")) {
        do {
          elems.push(await parseIff())
        } while (eatOp(","))
        expectOp("]")
      }
      return { kind: "seq", elems }
    }
    if (tok.kind === "op" && tok.text === "{") {
      next()
      const elems: IrExpr[] = []
      if (!eatOp("}")) {
        do {
          elems.push(await parseIff())
        } while (eatOp(","))
        expectOp("}")
      }
      return { kind: "set", elems }
    }
    if (tok.kind === "op" && tok.text === "|") {
      next()
      const inner = await parseIff()
      expectOp("|")
      return { kind: "len", target: inner }
    }
    if (tok.kind === "id") {
      next()
      if (tok.text === "\\result") return { kind: "result" }
      if (tok.text === "result" && ctx.allowBareResult && !boundVars.has("result") && !(peek().kind === "op" && peek().text === "(")) return { kind: "result" }
      if (tok.text === "true") return { kind: "bool", value: true }
      if (tok.text === "false") return { kind: "bool", value: false }
      if (tok.text === "null") return { kind: "null", isUndefined: false }
      if (tok.text === "undefined") return { kind: "null", isUndefined: true }
      if (tok.text === "forall" || tok.text === "exists") return await parseQuant(tok.text)
      if (tok.text === "old" && eatOp("(")) {
        const inner = await parseIff()
        expectOp(")")
        return { kind: "old", expr: inner }
      }
      if (eatOp("(")) {
        const args = await parseArgs()
        const intrinsic = boundVars.has(tok.text) ? undefined : await ctx.lowerIntrinsic?.(tok.text, undefined, args)
        return intrinsic ?? { kind: "call", name: tok.text, args }
      }
      return { kind: "var", name: tok.text }
    }
    throw new SyntaxError("Expected a contract expression")
  }
  // Resolve the base before constructing a field, element or method. Once
  // wrapped in a postfix expression a free variable no longer matches here.
  const isLocal = (name: string) => boundVars.has(name) || ctx.varTypes?.has(name)
  const resolveBase = async (e: IrExpr): Promise<IrExpr> => (e.kind === "var" && !isLocal(e.name) ? ((await ctx.lowerConstant?.(e.name)) ?? e) : e)
  const intrinsicMethod = async (receiver: IrExpr, prop: string, args: readonly IrExpr[]): Promise<IrExpr | undefined> => {
    if (receiver.kind !== "var" || isLocal(receiver.name)) return undefined
    if (ctx.lowerIntrinsic) return await ctx.lowerIntrinsic(receiver.name, prop, args)
    if (receiver.name !== "Number" || ctx.varTypes?.has(receiver.name) || args.length !== 1) return undefined
    const name = NUMBER_PREDICATES[prop]
    if (typeof name !== "string") return undefined
    if (name === "IsSafeInt") ctx.usePrelude(name)
    return { kind: "call", name, args }
  }
  const parsePostfix = async (): Promise<IrExpr> => {
    let expr = await parsePrimary()
    while (true) {
      // A TypeScript non-null assertion has no runtime effect. Leave
      // the separate "! in" operator for the relational parser.
      if (peek().text === "!" && toks[pos + 1]?.text !== "in") {
        next()
        continue
      }
      const optional = eatOp("?.")
      const access = optional ? "optional" : "required"
      if (optional ? peek().text !== "[" : eatOp(".")) {
        if (peek().kind !== "id") throw new SyntaxError("Missing field name")
        const prop = next().text
        if (eatOp("(")) {
          if (optional) throw new SyntaxError("Optional method calls need a conditional receiver")
          const args = await parseArgs()
          const builtin = await intrinsicMethod(expr, prop, args)
          if (builtin !== undefined) {
            expr = builtin
            continue
          }
          expr = await resolveBase(expr)
          const lowered = await ctx.lowerMethod?.(expr, prop, args, ctx.usePrelude, ctx.varTypes)
          if (lowered !== undefined) {
            expr = lowered
          } else {
            expr = { kind: "call", name: prop, args: [expr, ...args] }
          }
        } else {
          const builtin = expr.kind === "var" && !isLocal(expr.name) ? await ctx.lowerConstant?.(expr.name, prop) : undefined
          expr = builtin ?? { kind: "field", target: await resolveBase(expr), field: prop, access }
        }
      } else if (eatOp("[")) {
        const idx = await parseIff()
        expectOp("]")
        if (eatOp("(")) {
          if (optional || idx.kind !== "string") throw new SyntaxError("Computed contract calls need a fixed method name")
          const args = await parseArgs()
          const builtin = await intrinsicMethod(expr, idx.value, args)
          expr = await resolveBase(expr)
          expr = builtin ?? (await ctx.lowerMethod?.(expr, idx.value, args, ctx.usePrelude, ctx.varTypes)) ?? { kind: "call", name: idx.value, args: [expr, ...args] }
        } else {
          expr = { kind: "index", target: await resolveBase(expr), index: idx, access }
        }
      } else break
    }
    return await resolveBase(expr)
  }
  const parsed = await parseIff()
  if (peek().kind !== "eof") throw new SyntaxError("Unexpected token in contract")
  return parsed
}

/** Never prove a prefix of the property or turn a missing expression into true. */
export const parseContractExpr = async (src: string, ctx: ContractExprCtx): Promise<IrExpr> => {
  try {
    return await parseExpression(src, ctx)
  } catch (e) {
    if (!(e instanceof SyntaxError)) throw e
    return { kind: "raw", code: "/* unparsed contract */ __Unlowerable__" }
  }
}

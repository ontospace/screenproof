// Lowers TypeScript expressions and LemmaScript contract expressions to Dafny IR.
import type { TsExpression, TsModule } from "./../ast-utils"
import { parseContractExpr as parseContractExprBase } from "./contract-expr"
import type { IrBinOp, IrExpr, TrustBoundaryNote } from "./types"

export interface ExprLowerCtx {
  readonly ts: TsModule
  readonly filePath: string
  readonly knownFns: ReadonlySet<string>
  readonly fnNameMap: ReadonlyMap<string, string>
  readonly constNames: ReadonlySet<string>
  readonly usePrelude: (helper: string) => void
  readonly addTrustNote: (note: TrustBoundaryNote) => void
  readonly lineOfPos: (pos: number) => number
  readonly varTypes?: ReadonlyMap<string, "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown">
  readonly realMode?: boolean
  readonly freshTemp?: (prefix: string) => string
}

const mapBinOp = (ts: TsModule, kind: import("typescript").SyntaxKind): IrBinOp | undefined => {
  switch (kind) {
    case ts.SyntaxKind.PlusToken:
      return "+"
    case ts.SyntaxKind.MinusToken:
      return "-"
    case ts.SyntaxKind.AsteriskToken:
      return "*"
    case ts.SyntaxKind.SlashToken:
      return "/"
    case ts.SyntaxKind.PercentToken:
      return "%"
    case ts.SyntaxKind.EqualsEqualsToken:
    case ts.SyntaxKind.EqualsEqualsEqualsToken:
      return "=="
    case ts.SyntaxKind.ExclamationEqualsToken:
    case ts.SyntaxKind.ExclamationEqualsEqualsToken:
      return "!="
    case ts.SyntaxKind.LessThanToken:
      return "<"
    case ts.SyntaxKind.LessThanEqualsToken:
      return "<="
    case ts.SyntaxKind.GreaterThanToken:
      return ">"
    case ts.SyntaxKind.GreaterThanEqualsToken:
      return ">="
    case ts.SyntaxKind.AmpersandAmpersandToken:
      return "&&"
    case ts.SyntaxKind.BarBarToken:
      return "||"
    case ts.SyntaxKind.InKeyword:
      return "in"
    default:
      return undefined
  }
}

const isStringReceiver = (target: IrExpr, varTypes: ExprLowerCtx["varTypes"]): boolean => {
  if (target.kind === "string") return true
  if (target.kind === "var") return varTypes?.get(target.name) === "string"
  if (target.kind === "call") return /^Str(Trim|TrimLeft|TrimRight|Slice|Join|ToLower|ToUpper)/.test(target.name)
  return false
}

const lowerMethodCall = (target: IrExpr, method: string, args: readonly IrExpr[], usePrelude: (helper: string) => void, varTypes: ExprLowerCtx["varTypes"]): IrExpr | undefined => {
  const isStr = isStringReceiver(target, varTypes)
  const a0 = args[0]
  const a1 = args[1]
  switch (method) {
    case "trim":
      usePrelude("StrTrim")
      return { kind: "call", name: "StrTrim", args: [target] }
    case "trimStart":
    case "trimLeft":
      usePrelude("StrTrimLeft")
      return { kind: "call", name: "StrTrimLeft", args: [target] }
    case "trimEnd":
    case "trimRight":
      usePrelude("StrTrimRight")
      return { kind: "call", name: "StrTrimRight", args: [target] }
    case "toLowerCase":
      usePrelude("StrToLower")
      return { kind: "call", name: "StrToLower", args: [target] }
    case "toUpperCase":
      usePrelude("StrToUpper")
      return { kind: "call", name: "StrToUpper", args: [target] }
    case "startsWith":
      if (a0 === undefined) return undefined
      usePrelude("StrStartsWith")
      return { kind: "call", name: "StrStartsWith", args: [target, a0] }
    case "endsWith":
      if (a0 === undefined) return undefined
      usePrelude("StrEndsWith")
      return { kind: "call", name: "StrEndsWith", args: [target, a0] }
    case "includes":
      if (a0 === undefined) return undefined
      if (isStr) {
        usePrelude("StrIncludes")
        return { kind: "call", name: "StrIncludes", args: [target, a0] }
      }
      usePrelude("SeqIncludes")
      return { kind: "call", name: "SeqIncludes", args: [target, a0] }
    case "indexOf":
      if (a0 === undefined) return undefined
      if (isStr) {
        usePrelude("StrIndexOf")
        return { kind: "call", name: "StrIndexOf", args: [target, a0] }
      }
      usePrelude("SeqIndexOf")
      return { kind: "call", name: "SeqIndexOf", args: [target, a0] }
    case "lastIndexOf":
      if (a0 === undefined) return undefined
      usePrelude("SeqLastIndexOf")
      return { kind: "call", name: "SeqLastIndexOf", args: [target, a0] }
    case "slice": {
      const start = a0 ?? { kind: "int", value: 0 }
      const end = a1 ?? { kind: "len", target }
      if (isStr) {
        usePrelude("StrSlice")
        return { kind: "call", name: "StrSlice", args: [target, start, end] }
      }
      usePrelude("SeqSlice")
      return { kind: "call", name: "SeqSlice", args: [target, start, end] }
    }
    case "split":
      if (a0 === undefined) return undefined
      usePrelude("StrSplit")
      return { kind: "call", name: "StrSplit", args: [target, a0] }
    case "join":
      usePrelude("StrJoin")
      return { kind: "call", name: "StrJoin", args: [target, a0 ?? { kind: "string", value: "," }] }
    case "concat":
      if (a0 === undefined) return target
      return { kind: "binop", op: "+", left: target, right: a0 }
    case "at":
      if (a0 === undefined) return undefined
      usePrelude("SeqAt")
      return { kind: "call", name: "SeqAt", args: [target, a0] }
    case "has":
      return a0 !== undefined ? { kind: "binop", op: "in", left: a0, right: target } : undefined
    case "get":
      return a0 !== undefined ? { kind: "index", target, index: a0 } : undefined
    case "add":
      return a0 !== undefined ? { kind: "binop", op: "+", left: target, right: { kind: "set", elems: [a0] } } : undefined
    case "push":
      return a0 !== undefined ? { kind: "binop", op: "+", left: target, right: { kind: "seq", elems: [a0] } } : undefined
    case "pop":
      return { kind: "raw", code: `if |${emitMini(target)}| > 0 then ${emitMini(target)}[..|${emitMini(target)}| - 1] else []` }
    default:
      return undefined
  }
}

const lowerArrayHigherOrder = (node: import("typescript").CallExpression, method: string, target: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  const { ts } = ctx
  const cb = node.arguments[0]
  if (cb === undefined || (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb))) return undefined
  const param = cb.parameters[0]
  if (param === undefined || !ts.isIdentifier(param.name)) return undefined
  const paramName = param.name.text
  const bodyNode = ts.isBlock(cb.body) ? undefined : cb.body
  if (bodyNode === undefined) return undefined
  const bodyIr = lowerTsExpr(bodyNode, ctx)
  const k = ctx.freshTemp ? ctx.freshTemp("__k") : "__k"
  const replaced = replaceVar(bodyIr, paramName, { kind: "index", target, index: { kind: "var", name: k } })
  const inBounds: IrExpr = {
    kind: "binop",
    op: "&&",
    left: { kind: "binop", op: "<=", left: { kind: "int", value: 0 }, right: { kind: "var", name: k } },
    right: { kind: "binop", op: "<", left: { kind: "var", name: k }, right: { kind: "len", target } },
  }
  if (method === "every") return { kind: "quant", quantifier: "forall", vars: [{ name: k }], body: { kind: "binop", op: "==>", left: inBounds, right: replaced } }
  if (method === "some") return { kind: "quant", quantifier: "exists", vars: [{ name: k }], body: { kind: "binop", op: "&&", left: inBounds, right: replaced } }
  if (method === "map") return { kind: "raw", code: `seq(|${emitMini(target)}|, ${k} requires 0 <= ${k} < |${emitMini(target)}| => ${emitMini(replaced)})` }
  if (method === "filter") return { kind: "raw", code: `seq(|${emitMini(target)}|, ${k} requires 0 <= ${k} < |${emitMini(target)}| => ${emitMini(target)}[${k}])` }
  return undefined
}

const replaceVar = (expr: IrExpr, name: string, replacement: IrExpr): IrExpr => {
  switch (expr.kind) {
    case "var":
      return expr.name === name ? replacement : expr
    case "binop":
      return { ...expr, left: replaceVar(expr.left, name, replacement), right: replaceVar(expr.right, name, replacement) }
    case "unop":
      return { ...expr, expr: replaceVar(expr.expr, name, replacement) }
    case "ternary":
      return {
        ...expr,
        cond: replaceVar(expr.cond, name, replacement),
        thenExpr: replaceVar(expr.thenExpr, name, replacement),
        elseExpr: replaceVar(expr.elseExpr, name, replacement),
      }
    case "call":
      return { ...expr, args: expr.args.map((a) => replaceVar(a, name, replacement)) }
    case "index":
      return { ...expr, target: replaceVar(expr.target, name, replacement), index: replaceVar(expr.index, name, replacement) }
    case "field":
      return { ...expr, target: replaceVar(expr.target, name, replacement) }
    case "len":
      return { ...expr, target: replaceVar(expr.target, name, replacement) }
    case "quant":
      return expr.vars.some((v) => v.name === name) ? expr : { ...expr, body: replaceVar(expr.body, name, replacement) }
    default:
      return expr
  }
}

const emitMini = (e: IrExpr): string => {
  switch (e.kind) {
    case "var":
      return e.name
    case "int":
      return String(e.value)
    case "real":
      return e.raw ?? (Number.isInteger(e.value) ? `${e.value}.0` : String(e.value))
    case "bool":
      return e.value ? "true" : "false"
    case "string":
      return JSON.stringify(e.value)
    case "len":
      return `|${emitMini(e.target)}|`
    case "index":
      return `${emitMini(e.target)}[${emitMini(e.index)}]`
    case "field":
      return `${emitMini(e.target)}.${e.field}`
    case "call":
      return `${e.name}(${e.args.map(emitMini).join(", ")})`
    case "binop":
      return `(${emitMini(e.left)} ${e.op} ${emitMini(e.right)})`
    case "unop":
      return `${e.op}(${emitMini(e.expr)})`
    case "raw":
      return e.code
    default:
      return "0"
  }
}

const lowerMathCall = (method: string, args: readonly IrExpr[], ctx: ExprLowerCtx): IrExpr | undefined => {
  const a0 = args[0]
  const a1 = args[1]
  if (a0 === undefined) return undefined
  switch (method) {
    case "min":
      if (a1 === undefined) return a0
      ctx.usePrelude("MathMin")
      return { kind: "call", name: "MathMin", args: [a0, a1] }
    case "max":
      if (a1 === undefined) return a0
      ctx.usePrelude("MathMax")
      return { kind: "call", name: "MathMax", args: [a0, a1] }
    case "abs":
      ctx.usePrelude("MathAbs")
      return { kind: "call", name: "MathAbs", args: [a0] }
    case "floor":
      ctx.usePrelude("MathFloor")
      return { kind: "call", name: "MathFloor", args: [a0] }
    case "ceil":
      ctx.usePrelude("MathCeil")
      return { kind: "call", name: "MathCeil", args: [a0] }
    case "trunc":
      ctx.usePrelude("MathTrunc")
      return { kind: "call", name: "MathTrunc", args: [a0] }
    case "round":
      ctx.usePrelude("MathFloor")
      return { kind: "call", name: "MathFloor", args: [{ kind: "binop", op: "+", left: a0, right: { kind: "real", value: 0.5, raw: "0.5" } }] }
    default:
      return undefined
  }
}

const lowerCallExpr = (node: import("typescript").CallExpression, ctx: ExprLowerCtx): IrExpr => {
  const { ts } = ctx
  const args = node.arguments.map((a) => lowerTsExpr(a, ctx))
  if (ts.isPropertyAccessExpression(node.expression)) {
    const obj = node.expression.expression
    const method = node.expression.name.text
    if (ts.isIdentifier(obj) && obj.text === "Math") {
      const m = lowerMathCall(method, args, ctx)
      if (m !== undefined) return m
    }
    if (ts.isIdentifier(obj) && obj.text === "Array" && method === "from" && args[0] !== undefined) return args[0]
    const target = lowerTsExpr(obj, ctx)
    if (method === "every" || method === "some" || method === "map" || method === "filter") {
      const ho = lowerArrayHigherOrder(node, method, target, ctx)
      if (ho !== undefined) return ho
    }
    const mc = lowerMethodCall(target, method, args, ctx.usePrelude, ctx.varTypes)
    if (mc !== undefined) return mc
    ctx.addTrustNote({
      name: `${obj.getText()}.${method}`,
      reason: `Method call ".${method}(...)" modeled as an uninterpreted/havoc boundary.`,
      line: ctx.lineOfPos(node.getStart()),
      filePath: ctx.filePath,
      kind: "unlowerable-call",
    })
    return { kind: "raw", code: `/* unlowerable: ${method} */ 0` }
  }
  if (ts.isIdentifier(node.expression)) {
    const name = node.expression.text
    const mapped = ctx.fnNameMap.get(name) ?? name
    if (!ctx.knownFns.has(name)) {
      ctx.addTrustNote({
        name,
        reason: `External/unlowered call "${name}(...)" modeled as a trust boundary.`,
        line: ctx.lineOfPos(node.getStart()),
        filePath: ctx.filePath,
        kind: "unlowerable-call",
      })
    }
    return { kind: "call", name: mapped, args }
  }
  return { kind: "raw", code: "0" }
}

const lowerTemplateExpr = (node: import("typescript").TemplateExpression, ctx: ExprLowerCtx): IrExpr => {
  let acc: IrExpr = { kind: "string", value: node.head.text }
  for (const span of node.templateSpans) {
    const expr = lowerTsExpr(span.expression, ctx)
    acc = { kind: "binop", op: "+", left: acc, right: expr }
    if (span.literal.text.length > 0) acc = { kind: "binop", op: "+", left: acc, right: { kind: "string", value: span.literal.text } }
  }
  return acc
}

/** Lower a TypeScript expression AST node into an `IrExpr`. */
export const lowerTsExpr = (expr: TsExpression, ctx: ExprLowerCtx): IrExpr => {
  const { ts } = ctx
  if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr) || ts.isSatisfiesExpression(expr)) {
    return lowerTsExpr(expr.expression, ctx)
  }
  if (ts.isNumericLiteral(expr)) {
    const raw = expr.text
    const isFloat = raw.includes(".") || raw.includes("e") || raw.includes("E")
    return isFloat ? { kind: "real", value: Number(raw), raw } : { kind: "int", value: Number(raw) }
  }
  if (ts.isBigIntLiteral(expr)) return { kind: "int", value: Number(expr.text.replace(/n$/, "")) }
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) return { kind: "string", value: expr.text }
  if (ts.isTemplateExpression(expr)) return lowerTemplateExpr(expr, ctx)
  if (expr.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true }
  if (expr.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false }
  if (expr.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(expr) && expr.text === "undefined")) return { kind: "null" }
  if (ts.isIdentifier(expr)) return { kind: "var", name: expr.text }
  if (ts.isPrefixUnaryExpression(expr)) {
    const inner = lowerTsExpr(expr.operand, ctx)
    if (expr.operator === ts.SyntaxKind.ExclamationToken) return { kind: "unop", op: "!", expr: inner }
    if (expr.operator === ts.SyntaxKind.MinusToken) return { kind: "unop", op: "-", expr: inner }
    return inner
  }
  if (ts.isBinaryExpression(expr)) {
    if (expr.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken) {
      const left = lowerTsExpr(expr.left, ctx)
      const right = lowerTsExpr(expr.right, ctx)
      ctx.usePrelude("OptionGetOr")
      return { kind: "call", name: "OptionGetOr", args: [left, right] }
    }
    const op = mapBinOp(ts, expr.operatorToken.kind)
    if (op !== undefined) return { kind: "binop", op, left: lowerTsExpr(expr.left, ctx), right: lowerTsExpr(expr.right, ctx) }
  }
  if (ts.isConditionalExpression(expr)) {
    return { kind: "ternary", cond: lowerTsExpr(expr.condition, ctx), thenExpr: lowerTsExpr(expr.whenTrue, ctx), elseExpr: lowerTsExpr(expr.whenFalse, ctx) }
  }
  if (ts.isPropertyAccessExpression(expr)) {
    const target = lowerTsExpr(expr.expression, ctx)
    if (expr.questionDotToken !== undefined) {
      ctx.usePrelude("OptionIsSome")
      if (expr.name.text === "length" || expr.name.text === "size") return { kind: "len", target }
      return {
        kind: "ternary",
        cond: { kind: "call", name: "OptionIsSome", args: [target] },
        thenExpr: { kind: "field", target: { kind: "field", target, field: "value" }, field: expr.name.text },
        elseExpr: { kind: "null" },
      }
    }
    if (expr.name.text === "length" || expr.name.text === "size") return { kind: "len", target }
    return { kind: "field", target, field: expr.name.text }
  }
  if (ts.isElementAccessExpression(expr)) {
    return { kind: "index", target: lowerTsExpr(expr.expression, ctx), index: lowerTsExpr(expr.argumentExpression, ctx) }
  }
  if (ts.isArrayLiteralExpression(expr)) {
    const hasSpread = expr.elements.some((el) => ts.isSpreadElement(el))
    if (!hasSpread) return { kind: "seq", elems: expr.elements.map((el) => lowerTsExpr(el, ctx)) }
    let acc: IrExpr | undefined
    for (const el of expr.elements) {
      const part: IrExpr = ts.isSpreadElement(el) ? lowerTsExpr(el.expression, ctx) : { kind: "seq", elems: [lowerTsExpr(el, ctx)] }
      acc = acc === undefined ? part : { kind: "binop", op: "+", left: acc, right: part }
    }
    return acc ?? { kind: "seq", elems: [] }
  }
  if (ts.isObjectLiteralExpression(expr)) {
    const fields: { name: string; value: IrExpr }[] = []
    for (const prop of expr.properties) {
      if (ts.isPropertyAssignment(prop)) {
        const name = ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name) ? prop.name.text : prop.name.getText()
        fields.push({ name, value: lowerTsExpr(prop.initializer, ctx) })
      } else if (ts.isShorthandPropertyAssignment(prop)) {
        fields.push({ name: prop.name.text, value: { kind: "var", name: prop.name.text } })
      }
    }
    return { kind: "record", typeName: "", fields }
  }
  if (ts.isCallExpression(expr)) return lowerCallExpr(expr, ctx)
  if (ts.isNewExpression(expr) && ts.isIdentifier(expr.expression)) {
    if (expr.expression.text === "Set") {
      const arg = expr.arguments?.[0]
      if (arg !== undefined && ts.isArrayLiteralExpression(arg)) return { kind: "set", elems: arg.elements.map((e) => lowerTsExpr(e, ctx)) }
      return { kind: "set", elems: [] }
    }
    if (expr.expression.text === "Map") return { kind: "map", entries: [] }
  }
  return { kind: "raw", code: "0" }
}

/** Parse a LemmaScript/Dafny contract expression string into an `IrExpr`. */
export const parseContractExpr = (src: string, ctx: Pick<ExprLowerCtx, "usePrelude" | "varTypes">): IrExpr => parseContractExprBase(src, { ...ctx, lowerMethod: lowerMethodCall })

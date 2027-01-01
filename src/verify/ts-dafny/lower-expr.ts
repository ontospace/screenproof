// Lowers TypeScript expressions and LemmaScript contract expressions to Dafny IR.
import type { TsExpression, TsModule } from "./../ast-utils"
import { parseContractExpr as parseContractExprBase } from "./contract-expr"
import { lowerFindCall, lowerFindIndexCall, lowerFlatMapCall, lowerReduceCall } from "./lower-array-ho"
import { checkCrossFamilyAsCast, checkLooseEquality, checkNonBmpString } from "./lower-expr-guards"
import { emitMiniExpr, lowerFilterCall, replaceVarInExpr } from "./lower-expr-helpers"
import { inferExprType, isMapExpr, isOptionExpr, isSetExpr, lowerArrayIsArray, lowerObjectLiteral, lowerTypeofCheck, resolveDiscriminatedCheck } from "./lower-expr-types"
import { lowerMathCall, lowerMethodCall, lowerNumberStaticCall, lowerStringConversion } from "./lower-methods"
import { extractNotNullGuardPaths } from "./lower-soundness"
import type { EnumMemberInfo, TypeEnv } from "./lower-types"
import type { IrBinOp, IrExpr, IrFunction, IrType, IrTypeDecl, TrustBoundaryNote } from "./types"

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
  readonly allocLocal?: (raw: string) => string
  readonly localNameMap?: ReadonlyMap<string, string>
  readonly narrowedOptions?: ReadonlySet<string>
  readonly irVarTypes?: ReadonlyMap<string, IrType>
  readonly typeDecls?: ReadonlyMap<string, IrTypeDecl>
  readonly typeEnv?: TypeEnv
  readonly enums?: ReadonlyMap<string, ReadonlyMap<string, EnumMemberInfo>>
  readonly fnReturnTypes?: ReadonlyMap<string, IrType>
  readonly helperReturnTypes?: Map<string, IrType>
  readonly expectedType?: IrType
  readonly registerHelper?: (fn: IrFunction) => void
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

const lowerArrayHigherOrder = (node: import("typescript").CallExpression, method: string, target: IrExpr, ctx: ExprLowerCtx): IrExpr | undefined => {
  if (method === "filter") return lowerFilterCall(node, target, ctx, lowerTsExpr)
  if (method === "reduce") return lowerReduceCall(node, target, ctx, lowerTsExpr)
  if (method === "find") return lowerFindCall(node, target, ctx, lowerTsExpr)
  if (method === "findIndex") return lowerFindIndexCall(node, target, ctx, lowerTsExpr)
  if (method === "flatMap") return lowerFlatMapCall(node, target, ctx, lowerTsExpr)
  const { ts } = ctx
  const cb = node.arguments[0]
  if (cb === undefined || (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb))) return undefined
  const param = cb.parameters[0]
  if (param === undefined || !ts.isIdentifier(param.name)) return undefined
  const paramName = param.name.text
  const bodyNode = ts.isBlock(cb.body) ? undefined : cb.body
  if (bodyNode === undefined) return undefined
  const bodyIr = lowerTsExpr(bodyNode, ctx)
  const k = ctx.freshTemp ? ctx.freshTemp("spK") : "spK"
  const replaced = replaceVarInExpr(bodyIr, paramName, { kind: "index", target, index: { kind: "var", name: k } })
  const inBounds: IrExpr = {
    kind: "binop",
    op: "&&",
    left: { kind: "binop", op: "<=", left: { kind: "int", value: 0 }, right: { kind: "var", name: k } },
    right: { kind: "binop", op: "<", left: { kind: "var", name: k }, right: { kind: "len", target } },
  }
  if (method === "every") return { kind: "quant", quantifier: "forall", vars: [{ name: k }], body: { kind: "binop", op: "==>", left: inBounds, right: replaced } }
  if (method === "some") return { kind: "quant", quantifier: "exists", vars: [{ name: k }], body: { kind: "binop", op: "&&", left: inBounds, right: replaced } }
  if (method === "map") return { kind: "raw", code: `seq(|${emitMiniExpr(target)}|, ${k} requires 0 <= ${k} < |${emitMiniExpr(target)}| => ${emitMiniExpr(replaced)})` }
  return undefined
}

const isFreshArrayCopy = (ts: TsModule, obj: TsExpression): boolean => {
  if (ts.isArrayLiteralExpression(obj)) return true
  if (ts.isCallExpression(obj) && ts.isPropertyAccessExpression(obj.expression)) {
    const m = obj.expression.name.text
    return m === "slice" || m === "concat" || m === "filter" || m === "map" || m === "flatMap" || m === "toReversed"
  }
  return false
}

const lowerCallExpr = (node: import("typescript").CallExpression, ctx: ExprLowerCtx): IrExpr => {
  const { ts } = ctx
  if (ts.isPropertyAccessExpression(node.expression)) {
    const obj = node.expression.expression
    const method = node.expression.name.text
    if (
      method === "every" ||
      method === "some" ||
      method === "map" ||
      method === "filter" ||
      method === "reduce" ||
      method === "find" ||
      method === "findIndex" ||
      method === "flatMap"
    ) {
      const hoTarget = lowerTsExpr(obj, ctx)
      const ho = lowerArrayHigherOrder(node, method, hoTarget, ctx)
      if (ho !== undefined) return ho
      ctx.addTrustNote({
        name: `${obj.getText()}.${method}`,
        reason: `Method call ".${method}(...)" cannot be soundly lowered.`,
        line: ctx.lineOfPos(node.getStart()),
        filePath: ctx.filePath,
        kind: "unlowerable-call",
      })
      return { kind: "raw", code: `/* unlowerable: ${method} */ __Unlowerable__` }
    }
    const args = node.arguments.map((a) => lowerTsExpr(a, ctx))
    if (ts.isIdentifier(obj) && obj.text === "Math") {
      const m = lowerMathCall(method, args, ctx)
      if (m !== undefined) return m
    }
    if (ts.isIdentifier(obj) && obj.text === "Number") {
      const n = lowerNumberStaticCall(method, args, ctx, ctx.lineOfPos(node.getStart()))
      if (n !== undefined) return n
    }
    if (ts.isIdentifier(obj) && obj.text === "Array" && method === "isArray" && args.length === 1 && args[0] !== undefined) {
      const arrCheck = lowerArrayIsArray(args[0], ctx)
      if (arrCheck !== undefined) return arrCheck
    }
    if (ts.isIdentifier(obj) && obj.text === "Array" && method === "from" && args.length === 1 && args[0] !== undefined) {
      const a0Node = node.arguments[0]
      if (a0Node !== undefined && ts.isArrayLiteralExpression(a0Node)) return args[0]
      if (args[0].kind === "field" && args[0].field === "Keys" && isMapExpr(args[0].target, ctx)) return args[0]
    }
    if (method === "reverse" && args.length === 0 && isFreshArrayCopy(ts, obj)) {
      ctx.usePrelude("SeqReverse")
      return { kind: "call", name: "SeqReverse", args: [lowerTsExpr(obj, ctx)] }
    }
    const target = lowerTsExpr(obj, ctx)
    const mc = lowerMethodCall(target, method, args, ctx.usePrelude, ctx.varTypes, ctx)
    if (mc !== undefined) return mc
    ctx.addTrustNote({
      name: `${obj.getText()}.${method}`,
      reason: `Method call ".${method}(...)" cannot be soundly lowered.`,
      line: ctx.lineOfPos(node.getStart()),
      filePath: ctx.filePath,
      kind: "unlowerable-call",
    })
    return { kind: "raw", code: `/* unlowerable: ${method} */ __Unlowerable__` }
  }
  const args = node.arguments.map((a) => lowerTsExpr(a, ctx))
  if (ts.isIdentifier(node.expression)) {
    const name = node.expression.text
    if (name === "String" && args.length === 1 && args[0] !== undefined) {
      const conv = lowerStringConversion(args[0], ctx)
      if (conv !== undefined) return conv
      ctx.addTrustNote({
        name: "String",
        reason: `String(...) on non-primitive/unknown type cannot be soundly lowered.`,
        line: ctx.lineOfPos(node.getStart()),
        filePath: ctx.filePath,
        kind: "unlowerable-call",
      })
      return { kind: "raw", code: "/* unlowerable: String */ __Unlowerable__" }
    }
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
  ctx.addTrustNote({
    name: node.expression.getText(),
    reason: `Indirect call "${node.expression.getText()}(...)" cannot be soundly lowered.`,
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    kind: "unlowerable-call",
  })
  return { kind: "raw", code: "/* unlowerable-call */ __Unlowerable__" }
}

const lowerTemplateExpr = (node: import("typescript").TemplateExpression, ctx: ExprLowerCtx): IrExpr => {
  checkNonBmpString(node.head.text, node.head.getStart(), ctx)
  let acc: IrExpr = { kind: "string", value: node.head.text }
  for (const span of node.templateSpans) {
    checkNonBmpString(span.literal.text, span.literal.getStart(), ctx)
    const raw = lowerTsExpr(span.expression, ctx)
    const conv = lowerStringConversion(raw, ctx)
    if (conv === undefined) {
      ctx.addTrustNote({
        name: span.expression.getText().slice(0, 30),
        reason: "Template interpolation of non-primitive/unknown type cannot be soundly lowered.",
        line: ctx.lineOfPos(span.expression.getStart()),
        filePath: ctx.filePath,
        kind: "unlowerable-expr",
      })
      return { kind: "raw", code: "/* unlowerable-template */ __Unlowerable__" }
    }
    acc = { kind: "binop", op: "+", left: acc, right: conv }
    if (span.literal.text.length > 0) acc = { kind: "binop", op: "+", left: acc, right: { kind: "string", value: span.literal.text } }
  }
  return acc
}

/** Lower a TypeScript expression AST node into an `IrExpr`. */
export const lowerTsExpr = (expr: TsExpression, ctx: ExprLowerCtx): IrExpr => {
  const { ts } = ctx
  if (ts.isAsExpression(expr)) {
    const inner = lowerTsExpr(expr.expression, ctx)
    checkCrossFamilyAsCast(ts, expr, inner, ctx, ctx.typeEnv)
    return inner
  }
  if (ts.isParenthesizedExpression(expr) || ts.isNonNullExpression(expr) || ts.isSatisfiesExpression(expr)) return lowerTsExpr(expr.expression, ctx)
  if (ts.isNumericLiteral(expr)) {
    const raw = expr.text
    return raw.includes(".") || raw.includes("e") || raw.includes("E") ? { kind: "real", value: Number(raw), raw } : { kind: "int", value: Number(raw) }
  }
  if (ts.isBigIntLiteral(expr)) {
    const exact = BigInt(expr.text.replace(/_|n$/g, "")).toString()
    return { kind: "int", value: Number(exact), raw: exact }
  }
  if (ts.isStringLiteral(expr) || ts.isNoSubstitutionTemplateLiteral(expr)) {
    checkNonBmpString(expr.text, expr.getStart(), ctx)
    return { kind: "string", value: expr.text }
  }
  if (ts.isTemplateExpression(expr)) return lowerTemplateExpr(expr, ctx)
  if (expr.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true }
  if (expr.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false }
  if (expr.kind === ts.SyntaxKind.NullKeyword) return { kind: "null", isUndefined: false }
  if (ts.isIdentifier(expr) && expr.text === "undefined") return { kind: "null", isUndefined: true }
  if (ts.isIdentifier(expr)) {
    const name = ctx.localNameMap?.get(expr.text) ?? expr.text
    return ctx.narrowedOptions?.has(name) ? { kind: "field", target: { kind: "var", name }, field: "value" } : { kind: "var", name }
  }
  if (ts.isPrefixUnaryExpression(expr)) {
    const inner = lowerTsExpr(expr.operand, ctx)
    if (expr.operator === ts.SyntaxKind.ExclamationToken) return { kind: "unop", op: "!", expr: inner }
    if (expr.operator === ts.SyntaxKind.MinusToken) return { kind: "unop", op: "-", expr: inner }
    ctx.addTrustNote({
      name: expr.getText(),
      reason: `Unsupported prefix unary operator in "${expr.getText()}" (cannot drop operator).`,
      line: ctx.lineOfPos(expr.getStart()),
      filePath: ctx.filePath,
      kind: "unlowerable-expr",
    })
    return { kind: "raw", code: "/* unlowerable-unary */ __Unlowerable__" }
  }
  if (ts.isBinaryExpression(expr)) {
    if (expr.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken) {
      const lhs = lowerTsExpr(expr.left, ctx)
      const rhs = lowerTsExpr(expr.right, ctx)
      ctx.usePrelude("Option")
      if (lhs.kind === "var" || lhs.kind === "null") {
        return { kind: "ternary", cond: { kind: "isVariant", target: lhs, ctorName: "Some" }, thenExpr: { kind: "field", target: lhs, field: "value" }, elseExpr: rhs }
      }
      const tmp = ctx.freshTemp ? ctx.freshTemp("spNc") : "spNc_1"
      const tmpVar: IrExpr = { kind: "var", name: tmp }
      return {
        kind: "let",
        name: tmp,
        value: lhs,
        body: { kind: "ternary", cond: { kind: "isVariant", target: tmpVar, ctorName: "Some" }, thenExpr: { kind: "field", target: tmpVar, field: "value" }, elseExpr: rhs },
      }
    }
    if (expr.operatorToken.kind === ts.SyntaxKind.AsteriskAsteriskToken) {
      const left = lowerTsExpr(expr.left, ctx)
      const right = lowerTsExpr(expr.right, ctx)
      const lt = inferExprType(left, ctx)
      const rt = inferExprType(right, ctx)
      if ((lt.kind === "prim" && lt.name === "real") || (rt.kind === "prim" && rt.name === "real")) {
        ctx.addTrustNote({
          name: expr.getText(),
          reason: "Floating-point exponentiation cannot be soundly lowered to IntPow.",
          line: ctx.lineOfPos(expr.getStart()),
          filePath: ctx.filePath,
          kind: "float-semantics",
        })
        return { kind: "raw", code: "/* unlowerable-pow */ __Unlowerable__" }
      }
      ctx.usePrelude("IntPow")
      return { kind: "call", name: "IntPow", args: [left, right] }
    }
    const op = mapBinOp(ts, expr.operatorToken.kind)
    if (op !== undefined) {
      const typeofRes = lowerTypeofCheck(ts, expr.left, expr.right, op, ctx, lowerTsExpr)
      if (typeofRes !== undefined) return typeofRes.expr
      if (op === "%") ctx.usePrelude("JsMod")
      if (op === "&&") {
        const left = lowerTsExpr(expr.left, ctx)
        const narrowed = extractNotNullGuardPaths(left)
        const typeofL = ts.isBinaryExpression(expr.left)
          ? lowerTypeofCheck(ts, expr.left.left, expr.left.right, mapBinOp(ts, expr.left.operatorToken.kind) ?? "==", ctx, lowerTsExpr)
          : undefined
        const extraNarrow = typeofL?.narrowPath && !typeofL.narrowInvert ? [typeofL.narrowPath] : []
        if (narrowed.length > 0 || extraNarrow.length > 0) {
          const nextNarrow = new Set([...(ctx.narrowedOptions ?? []), ...narrowed, ...extraNarrow])
          return { kind: "binop", op, left, right: lowerTsExpr(expr.right, { ...ctx, narrowedOptions: nextNarrow }) }
        }
        return { kind: "binop", op, left, right: lowerTsExpr(expr.right, ctx) }
      }
      if ((op === "==" || op === "!=") && ctx.narrowedOptions && ctx.narrowedOptions.size > 0) {
        const isNullSide = (n: TsExpression): boolean => n.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(n) && n.text === "undefined")
        const stripTarget = (n: TsExpression): string | undefined => {
          if (ts.isIdentifier(n)) return ctx.localNameMap?.get(n.text) ?? n.text
          if (ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression)) return `${ctx.localNameMap?.get(n.expression.text) ?? n.expression.text}.${n.name.text}`
          return undefined
        }
        const checkKey = isNullSide(expr.right) ? stripTarget(expr.left) : isNullSide(expr.left) ? stripTarget(expr.right) : undefined
        if (checkKey !== undefined && ctx.narrowedOptions.has(checkKey)) {
          const nextNarrow = new Set(ctx.narrowedOptions)
          nextNarrow.delete(checkKey)
          return {
            kind: "binop",
            op,
            left: lowerTsExpr(expr.left, { ...ctx, narrowedOptions: nextNarrow }),
            right: lowerTsExpr(expr.right, { ...ctx, narrowedOptions: nextNarrow }),
          }
        }
      }
      const leftIr = lowerTsExpr(expr.left, ctx)
      const rightIr = lowerTsExpr(expr.right, ctx)
      if (op === "in") {
        const rt = inferExprType(rightIr, ctx)
        if (rt.kind !== "set" && rt.kind !== "map" && !isMapExpr(rightIr, ctx) && !isSetExpr(rightIr, ctx)) {
          ctx.addTrustNote({
            name: expr.getText().slice(0, 40),
            reason: 'JS "in" operator checks property keys, not array/seq values; only Set/Map membership can be soundly lowered.',
            line: ctx.lineOfPos(expr.getStart()),
            filePath: ctx.filePath,
            kind: "unlowerable-expr",
          })
          return { kind: "raw", code: "/* unlowerable-in */ __Unlowerable__" }
        }
      }
      if (expr.operatorToken.kind === ts.SyntaxKind.EqualsEqualsToken || expr.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsToken) {
        checkLooseEquality(leftIr, rightIr, expr.operatorToken.getText(), expr.getStart(), ctx)
      }
      const disc = resolveDiscriminatedCheck(leftIr, rightIr, op, ctx)
      return disc ?? { kind: "binop", op, left: leftIr, right: rightIr }
    }
    ctx.addTrustNote({
      name: expr.getText(),
      reason: `Unsupported binary operator "${expr.operatorToken.getText()}" in "${expr.getText()}".`,
      line: ctx.lineOfPos(expr.getStart()),
      filePath: ctx.filePath,
      kind: "unlowerable-expr",
    })
    return { kind: "raw", code: "/* unlowerable-binop */ __Unlowerable__" }
  }
  if (ts.isConditionalExpression(expr)) {
    const cond = lowerTsExpr(expr.condition, ctx)
    const narrowed = extractNotNullGuardPaths(cond)
    const thenCtx = narrowed.length > 0 ? { ...ctx, narrowedOptions: new Set([...(ctx.narrowedOptions ?? []), ...narrowed]) } : ctx
    return { kind: "ternary", cond, thenExpr: lowerTsExpr(expr.whenTrue, thenCtx), elseExpr: lowerTsExpr(expr.whenFalse, ctx) }
  }
  if (ts.isPropertyAccessExpression(expr)) {
    if (ts.isIdentifier(expr.expression)) {
      const member = ctx.enums?.get(expr.expression.text)?.get(expr.name.text)
      if (member !== undefined) return { kind: "var", name: member.ctor }
    }
    const target = lowerTsExpr(expr.expression, ctx)
    if (expr.questionDotToken !== undefined) {
      ctx.usePrelude("OptionIsSome")
      if (expr.name.text === "length" || expr.name.text === "size") {
        if (!isOptionExpr(target, ctx)) return { kind: "len", target }
        return {
          kind: "ternary",
          cond: { kind: "call", name: "OptionIsSome", args: [target] },
          thenExpr: { kind: "call", name: "Some", args: [{ kind: "len", target: { kind: "field", target, field: "value" } }] },
          elseExpr: { kind: "null" },
        }
      }
      const fieldAccess: IrExpr = { kind: "field", target: { kind: "field", target, field: "value" }, field: expr.name.text }
      return {
        kind: "ternary",
        cond: { kind: "call", name: "OptionIsSome", args: [target] },
        thenExpr: inferExprType(fieldAccess, ctx).kind === "option" ? fieldAccess : { kind: "call", name: "Some", args: [fieldAccess] },
        elseExpr: { kind: "null" },
      }
    }
    if (expr.name.text === "length" || expr.name.text === "size") return { kind: "len", target }
    if (target.kind === "var" && ctx.narrowedOptions?.has(`${target.name}.${expr.name.text}`))
      return { kind: "field", target: { kind: "field", target, field: expr.name.text }, field: "value" }
    return { kind: "field", target, field: expr.name.text }
  }
  if (ts.isElementAccessExpression(expr)) {
    const target = lowerTsExpr(expr.expression, ctx)
    const index = lowerTsExpr(expr.argumentExpression, ctx)
    if (expr.questionDotToken !== undefined && isOptionExpr(target, ctx)) {
      ctx.usePrelude("OptionIsSome")
      return {
        kind: "ternary",
        cond: { kind: "call", name: "OptionIsSome", args: [target] },
        thenExpr: { kind: "call", name: "Some", args: [{ kind: "index", target: { kind: "field", target, field: "value" }, index }] },
        elseExpr: { kind: "null" },
      }
    }
    return { kind: "index", target, index }
  }
  if (ts.isArrayLiteralExpression(expr)) {
    if (!expr.elements.some((el) => ts.isSpreadElement(el))) return { kind: "seq", elems: expr.elements.map((el) => lowerTsExpr(el, ctx)) }
    let acc: IrExpr | undefined
    for (const el of expr.elements) {
      const part: IrExpr = ts.isSpreadElement(el) ? lowerTsExpr(el.expression, ctx) : { kind: "seq", elems: [lowerTsExpr(el, ctx)] }
      acc = acc === undefined ? part : { kind: "binop", op: "+", left: acc, right: part }
    }
    return acc ?? { kind: "seq", elems: [] }
  }
  if (ts.isObjectLiteralExpression(expr)) return lowerObjectLiteral(ts, expr, ctx, lowerTsExpr)
  if (ts.isCallExpression(expr)) return lowerCallExpr(expr, ctx)
  if (ts.isNewExpression(expr) && ts.isIdentifier(expr.expression)) {
    if (expr.expression.text === "Set") {
      const arg = expr.arguments?.[0]
      if (arg === undefined) return { kind: "set", elems: [] }
      if (ts.isArrayLiteralExpression(arg)) return { kind: "set", elems: arg.elements.map((e) => lowerTsExpr(e, ctx)) }
      const tmp = ctx.freshTemp ? ctx.freshTemp("spSv") : "spSv"
      return { kind: "raw", code: `(set ${tmp} | ${tmp} in ${emitMiniExpr(lowerTsExpr(arg, ctx))})` }
    }
    if (expr.expression.text === "Map") {
      const arg = expr.arguments?.[0]
      if (arg === undefined) return { kind: "map", entries: [] }
      if (ts.isArrayLiteralExpression(arg)) {
        const entries: { key: IrExpr; value: IrExpr }[] = []
        let allPairs = true
        for (const el of arg.elements) {
          if (ts.isArrayLiteralExpression(el) && el.elements.length === 2) entries.push({ key: lowerTsExpr(el.elements[0]!, ctx), value: lowerTsExpr(el.elements[1]!, ctx) })
          else {
            allPairs = false
            break
          }
        }
        if (allPairs) return { kind: "map", entries }
      }
      ctx.addTrustNote({
        name: expr.getText().slice(0, 40),
        reason: "new Map(...) with non-literal initializer cannot be soundly lowered.",
        line: ctx.lineOfPos(expr.getStart()),
        filePath: ctx.filePath,
        kind: "unlowerable-expr",
      })
      return { kind: "raw", code: "/* unlowerable-map */ __Unlowerable__" }
    }
  }
  ctx.addTrustNote({
    name: expr.getText().slice(0, 40),
    reason: `Expression "${expr.getText().slice(0, 40)}" cannot be soundly lowered.`,
    line: ctx.lineOfPos(expr.getStart()),
    filePath: ctx.filePath,
    kind: "unlowerable-expr",
  })
  return { kind: "raw", code: "/* unlowerable-expr */ __Unlowerable__" }
}

/** Parse a LemmaScript/Dafny contract expression string into an `IrExpr`. */
export const parseContractExpr = (src: string, ctx: ExprLowerCtx): IrExpr =>
  parseContractExprBase(src, {
    usePrelude: ctx.usePrelude,
    ...(ctx.varTypes !== undefined ? { varTypes: ctx.varTypes } : {}),
    lowerMethod: (target, method, args, usePrelude, varTypes) => lowerMethodCall(target, method, args, usePrelude, varTypes, ctx),
    lowerMath: (method, args, usePrelude) => lowerMathCall(method, args, { ...ctx, usePrelude }),
  })

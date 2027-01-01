// Expression-level soundness guards for loose equality, cross-family `as` casts, non-BMP strings, and contract rewriting.
import type { TsExpression, TsModule } from "./../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType, resolveDiscriminatedCheck } from "./lower-expr-types"
import { lowerTypeNode, type TypeEnv } from "./lower-types"
import type { IrExpr, IrType } from "./types"

/** Return true when a JS string contains any code point above the BMP (`> 0xFFFF`, UTF-16 surrogate pair). */
export const hasNonBmpCodePoint = (s: string): boolean => {
  for (const ch of s) {
    if ((ch.codePointAt(0) ?? 0) > 0xffff) return true
  }
  return false
}

/** Record a `utf16-surrogate-pair` trust note when a string literal contains non-BMP code points. */
export const checkNonBmpString = (s: string, pos: number, ctx: ExprLowerCtx): void => {
  if (!hasNonBmpCodePoint(s)) return
  ctx.addTrustNote({
    name: "string-literal",
    reason: "String literal contains a non-BMP code point (UTF-16 surrogate pair); JS .length counts code units, not Dafny code points.",
    line: ctx.lineOfPos(pos),
    filePath: ctx.filePath,
    kind: "utf16-surrogate-pair",
  })
}

const irTypeFamily = (t: IrType): string | undefined => {
  switch (t.kind) {
    case "prim":
      if (t.name === "int" || t.name === "nat" || t.name === "real") return "number"
      if (t.name === "unit") return "null"
      return t.name
    case "seq":
    case "tuple":
      return "seq"
    case "set":
      return "set"
    case "map":
      return "map"
    case "option":
      return "option"
    case "literal":
      return typeof t.value === "number" ? "number" : typeof t.value
    case "named":
      return `named:${t.name}`
    default:
      return undefined
  }
}

/** Check whether an `as` cast crosses incompatible type families (e.g. `string as number`, `x as unknown as number`). */
export const checkCrossFamilyAsCast = (ts: TsModule, expr: import("typescript").AsExpression, loweredInner: IrExpr, ctx: ExprLowerCtx, env: TypeEnv | undefined): void => {
  const dstNode = expr.type
  if (ts.isTypeReferenceNode(dstNode) && ts.isIdentifier(dstNode.typeName) && dstNode.typeName.text === "const") return
  if (dstNode.kind === ts.SyntaxKind.UnknownKeyword || dstNode.kind === ts.SyntaxKind.AnyKeyword) return
  const dstIr = lowerTypeNode(
    ts,
    dstNode,
    env ?? { decls: new Map(), opaqueTypes: new Set(), typeHints: new Map(), realVars: new Set(), stringLiteralUnions: new Set(), enums: new Map() },
    ctx.realMode
  )
  const dstFam = irTypeFamily(dstIr)
  if (dstFam === undefined) return

  let inner: TsExpression = expr.expression
  let throughTop = false
  while (ts.isParenthesizedExpression(inner) || ts.isAsExpression(inner)) {
    if (ts.isAsExpression(inner) && (inner.type.kind === ts.SyntaxKind.UnknownKeyword || inner.type.kind === ts.SyntaxKind.AnyKeyword)) {
      throughTop = true
    }
    inner = inner.expression
  }
  const srcIr = inferExprType(loweredInner, ctx)
  const srcFam = irTypeFamily(srcIr)
  if (throughTop && (srcFam === undefined || srcFam !== dstFam)) {
    ctx.addTrustNote({
      name: expr.getText().slice(0, 40),
      reason: `Unsafe cast through any/unknown ("${expr.getText().slice(0, 40)}") crosses type boundaries without runtime proof.`,
      line: ctx.lineOfPos(expr.getStart()),
      filePath: ctx.filePath,
      kind: "loose-equality",
    })
    return
  }
  if (srcFam !== undefined && srcFam !== dstFam) {
    if (srcFam === "option" && irTypeFamily((srcIr as Extract<IrType, { kind: "option" }>).inner) === dstFam) return
    ctx.addTrustNote({
      name: expr.getText().slice(0, 40),
      reason: `Cross-family type assertion ("${expr.getText().slice(0, 40)}") changes "${srcFam}" to "${dstFam}" without runtime proof.`,
      line: ctx.lineOfPos(expr.getStart()),
      filePath: ctx.filePath,
      kind: "loose-equality",
    })
  }
}

/** Check whether JS loose `==` / `!=` compares operands whose types are not provably identical non-option primitives. */
export const checkLooseEquality = (left: IrExpr, right: IrExpr, rawOp: string, pos: number, ctx: ExprLowerCtx): void => {
  const lt = inferExprType(left, ctx)
  const rt = inferExprType(right, ctx)
  const lf = irTypeFamily(lt)
  const rf = irTypeFamily(rt)
  const safeSamePrim = lf !== undefined && lf === rf && (lf === "number" || lf === "string" || lf === "bool") && lt.kind !== "option" && rt.kind !== "option"
  if (safeSamePrim) return
  ctx.addTrustNote({
    name: `${rawOp}`,
    reason: `Loose equality "${rawOp}" may perform JS type coercion (use strict === / !==).`,
    line: ctx.lineOfPos(pos),
    filePath: ctx.filePath,
    kind: "loose-equality",
  })
}

/** Rewrite enum/discriminated-union checks and flag non-BMP string literals inside a lowered contract expression. */
export const rewriteContractExpr = (e: IrExpr, ctx: ExprLowerCtx, line = 1): IrExpr => {
  switch (e.kind) {
    case "string":
      if (hasNonBmpCodePoint(e.value)) {
        ctx.addTrustNote({
          name: "string-literal",
          reason: "Contract string literal contains a non-BMP code point (UTF-16 surrogate pair); JS .length counts code units, not Dafny code points.",
          line,
          filePath: ctx.filePath,
          kind: "utf16-surrogate-pair",
        })
      }
      return e
    case "field": {
      if (e.target.kind === "var") {
        const em = ctx.enums?.get(e.target.name)?.get(e.field)
        if (em !== undefined) return { kind: "var", name: em.ctor }
      }
      return { ...e, target: rewriteContractExpr(e.target, ctx, line) }
    }
    case "binop": {
      const left = rewriteContractExpr(e.left, ctx, line)
      const right = rewriteContractExpr(e.right, ctx, line)
      const disc = resolveDiscriminatedCheck(left, right, e.op, ctx)
      return disc ?? { ...e, left, right }
    }
    case "unop":
      return { ...e, expr: rewriteContractExpr(e.expr, ctx, line) }
    case "ternary":
      return {
        ...e,
        cond: rewriteContractExpr(e.cond, ctx, line),
        thenExpr: rewriteContractExpr(e.thenExpr, ctx, line),
        elseExpr: rewriteContractExpr(e.elseExpr, ctx, line),
      }
    case "call":
      return { ...e, args: e.args.map((a) => rewriteContractExpr(a, ctx, line)) }
    case "index":
      return { ...e, target: rewriteContractExpr(e.target, ctx, line), index: rewriteContractExpr(e.index, ctx, line) }
    case "len":
      return { ...e, target: rewriteContractExpr(e.target, ctx, line) }
    case "old":
      return { ...e, expr: rewriteContractExpr(e.expr, ctx, line) }
    case "quant":
      return { ...e, body: rewriteContractExpr(e.body, ctx, line) }
    default:
      return e
  }
}

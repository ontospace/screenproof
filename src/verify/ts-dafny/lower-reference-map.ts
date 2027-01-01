import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-type-aliases"
import { hasScalarKeyEquality } from "./reference-shapes"
import { liftReferenceOption } from "./reference-targets"
import type { IrExpr } from "./types"

export const lowerMapConstruction = (
  expression: import("typescript").NewExpression,
  ctx: ExprLowerCtx,
  lower: (expression: import("typescript").Expression, ctx: ExprLowerCtx) => IrExpr
): IrExpr => {
  const expected = ctx.expectedType && resolveTypeAlias(ctx.expectedType, ctx.typeDecls)
  const type = expected?.kind === "map" && !expected.objectProperties ? expected : undefined
  const { ts } = ctx
  const args = expression.arguments ?? []
  const initial = args[0]
  if (!initial) return { kind: "map", entries: [] }
  if (args.length === 1 && !ts.isSpreadElement(initial)) {
    if (ts.isArrayLiteralExpression(initial)) {
      const pairs = initial.elements.filter(ts.isArrayLiteralExpression)
      if (pairs.length === initial.elements.length && pairs.every((pair) => pair.elements.length === 2 && !pair.elements.some(ts.isSpreadElement))) {
        return {
          kind: "map",
          entries: pairs.map((pair) => {
            const key = lower(pair.elements[0]!, { ...ctx, expectedType: type?.key })
            const value = lower(pair.elements[1]!, { ...ctx, expectedType: type?.value })
            return { key, value: type ? liftReferenceOption(value, type.value, ctx) : value }
          }),
        }
      }
    } else {
      const source = lower(initial, { ...ctx, expectedType: undefined })
      if (source.kind === "null") return { kind: "map", entries: [] }
      const map = resolveTypeAlias(inferExprType(source, ctx), ctx.typeDecls)
      if (map.kind === "map" && !map.objectProperties && hasScalarKeyEquality(map.key, ctx.typeDecls)) {
        ctx.usePrelude("MapCopy")
        return { kind: "call", name: "MapCopy", args: [source], returnType: map }
      }
    }
  }
  ctx.addTrustNote({
    name: expression.getText().slice(0, 40),
    reason: "The Map initializer needs literal entry pairs or a native Map with modeled scalar keys.",
    line: ctx.lineOfPos(expression.getStart()),
    filePath: ctx.filePath,
    kind: "unlowerable-expr",
  })
  return { kind: "raw", code: "/* unlowerable-map */ __Unlowerable__" }
}

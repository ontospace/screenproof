import { heritageExpression } from "../../lang/ts"
import type { CallExpression, Expression, FunctionLikeDeclaration, Node, SourceFile } from "../../lang/ts"
import type { EffectBindings } from "./bindings"
import type { EffectConcurrency, EffectGuard, EffectLayer, EffectStep } from "./ir"

export interface ExtractCtx {
  readonly bindings: EffectBindings
  readonly sf: SourceFile
  readonly resolving: ReadonlySet<Node>
  readonly reads: Map<string, string>
  readonly guardInputs: ReadonlySet<string>
  readonly guardValues?: ReadonlyMap<string, EffectGuard>
}

export interface ExtractRecurse {
  readonly effect: (ctx: ExtractCtx, expression: Expression | undefined, target?: string) => Promise<readonly EffectStep[]>
  readonly callback: (ctx: ExtractCtx, expression: Expression | FunctionLikeDeclaration | undefined, kind: "effect" | "gen" | "sync") => Promise<readonly EffectStep[]>
  readonly layer: (ctx: ExtractCtx, expression: Expression | undefined) => Promise<EffectLayer | undefined>
}

export const opPosition = (node: Node, op: string): { readonly file: string; readonly line: number; readonly op: string } => {
  const source = node.getSourceFile()
  return { file: source.fileName.replace(/^\//, ""), line: source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1, op }
}

export const opaqueStep = (node: Node, reason: string): EffectStep => ({ kind: "unknown", ...opPosition(node, reason) })

export const refIdentity = async (ctx: ExtractCtx, expr: Expression | undefined): Promise<string | undefined> =>
  expr === undefined ? undefined : await ctx.bindings.bindingIdentity(expr)

export const integer = async (ctx: ExtractCtx, expression: Expression | undefined, minimum = 0): Promise<number | undefined> => {
  if (expression === undefined) return undefined
  const v = await ctx.bindings.constValue(expression)
  if (!ctx.bindings.program.ts.isNumericLiteral(v)) return undefined
  const n = Number(v.text)
  return Number.isSafeInteger(n) && n >= minimum ? n : undefined
}

export const concurrency = async (ctx: ExtractCtx, expression: Expression | undefined): Promise<EffectConcurrency | undefined> => {
  if (expression === undefined) return "sequential"
  const props = await ctx.bindings.props(expression)
  if (props === undefined) return undefined
  const option = props.get("concurrency")
  if (option === undefined) return "sequential"
  const { ts } = ctx.bindings.program
  if (ts.isMethodDeclaration(option)) return undefined
  const v = option as Expression
  const str = await ctx.bindings.key(v)
  if (str === "unbounded") return str
  const n = await integer(ctx, v, 1)
  return n === 1 ? "sequential" : n
}

export const literalGuard = async (ctx: ExtractCtx, expression: Expression): Promise<EffectGuard | undefined> => {
  const { ts, checker } = ctx.bindings.program
  const expr = await ctx.bindings.constValue(expression)
  if (expr.kind === ts.SyntaxKind.TrueKeyword || expr.kind === ts.SyntaxKind.FalseKeyword) {
    return { kind: "literal", value: expr.kind === ts.SyntaxKind.TrueKeyword }
  }
  if (ts.isIdentifier(expr)) {
    const symbol = await ctx.bindings.program.symbolOf(expr)
    const decl = symbol?.valueDeclaration
    const name = await ctx.bindings.identity(expr)
    const bound = name !== undefined ? ctx.guardValues?.get(name) : undefined
    if (bound !== undefined) return bound
    if (
      name !== undefined &&
      ctx.guardInputs.has(name) &&
      decl !== undefined &&
      ts.isParameter(decl) &&
      decl.initializer === undefined &&
      ((await checker.getTypeAtLocation(decl.name)).flags & ts.TypeFlags.Boolean) !== 0
    )
      return { kind: "input", name }
  }
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) {
    const operand = await literalGuard(ctx, expr.operand)
    return operand === undefined ? undefined : { kind: "not", operand }
  }
  if (ts.isBinaryExpression(expr)) {
    const op = expr.operatorToken.kind
    if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
      const left = await literalGuard(ctx, expr.left)
      const right = await literalGuard(ctx, expr.right)
      if (left !== undefined && right !== undefined) return { kind: op === ts.SyntaxKind.AmpersandAmpersandToken ? "and" : "or", left, right }
    }
  }
  return undefined
}

export const arrayElements = async (ctx: ExtractCtx, expression: Expression | undefined): Promise<readonly Expression[] | undefined> => {
  if (expression === undefined) return undefined
  const v = await ctx.bindings.constValue(expression)
  const { ts } = ctx.bindings.program
  return ts.isArrayLiteralExpression(v) && v.elements.every((e) => !ts.isSpreadElement(e) && !ts.isOmittedExpression(e)) ? v.elements : undefined
}

export const itemError = async (ctx: ExtractCtx, expression: Expression | undefined): Promise<string | undefined> => {
  const value = (await ctx.bindings.props(expression))?.get("_tag")
  if (value !== undefined && !ctx.bindings.program.ts.isMethodDeclaration(value)) return await ctx.bindings.key(value as Expression)
  if (expression === undefined) return undefined
  const { ts } = ctx.bindings.program
  const expr = await ctx.bindings.constValue(expression)
  if (!ts.isNewExpression(expr)) return undefined
  const decl = (await ctx.bindings.program.symbolOf(expr.expression))?.valueDeclaration
  if (decl === undefined || !ts.isClassDeclaration(decl)) return undefined
  for (const heritage of decl.heritageClauses ?? []) {
    for (const base of heritage.types.map(heritageExpression)) {
      if (!ts.isCallExpression(base)) continue
      const ctor = base.expression
      const p = await ctx.bindings.path(ts.isCallExpression(ctor) ? ctor.expression : ctor)
      if (p === "Schema.TaggedError" || p === "Schema.TaggedErrorClass" || p === "Data.TaggedError") return await ctx.bindings.key(base.arguments[0])
    }
  }
  return undefined
}

export const isRunPath = (path: string | undefined): boolean =>
  path === "ManagedRuntime.runPromise" ||
  path === "Effect.runPromise" ||
  path === "Effect.runSync" ||
  path === "Effect.runFork" ||
  path === "Effect.runPromiseExit" ||
  path === "Effect.runSyncExit" ||
  path === "Effect.runCallback"

export const receiverAndMethod = (ctx: ExtractCtx, call: CallExpression): { readonly receiver: Expression; readonly method: string } | undefined => {
  const { ts } = ctx.bindings.program
  const e = call.expression
  if (ts.isPropertyAccessExpression(e) && e.questionDotToken === undefined) return { receiver: e.expression, method: e.name.text }
  if (ts.isElementAccessExpression(e) && e.questionDotToken === undefined && ts.isStringLiteral(e.argumentExpression)) {
    return { receiver: e.expression, method: e.argumentExpression.text }
  }
  return undefined
}

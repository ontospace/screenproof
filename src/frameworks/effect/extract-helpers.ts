import type { CallExpression, Expression, FunctionLikeDeclaration, Node, SourceFile } from "typescript"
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
  readonly effect: (ctx: ExtractCtx, expression: Expression | undefined, target?: string) => readonly EffectStep[]
  readonly callback: (ctx: ExtractCtx, expression: Expression | FunctionLikeDeclaration | undefined, kind: "effect" | "gen" | "sync") => readonly EffectStep[]
  readonly layer: (ctx: ExtractCtx, expression: Expression | undefined) => EffectLayer | undefined
}

export const opPosition = (node: Node, op: string): { readonly file: string; readonly line: number; readonly op: string } => {
  const source = node.getSourceFile()
  return { file: source.fileName.replace(/^\//, ""), line: source.getLineAndCharacterOfPosition(node.getStart(source)).line + 1, op }
}

export const opaqueStep = (node: Node, reason: string): EffectStep => ({ kind: "unknown", ...opPosition(node, reason) })

export const refIdentity = (ctx: ExtractCtx, expr: Expression | undefined): string | undefined => (expr === undefined ? undefined : ctx.bindings.bindingIdentity(expr))

export const integer = (ctx: ExtractCtx, expression: Expression | undefined, minimum = 0): number | undefined => {
  if (expression === undefined) return undefined
  const v = ctx.bindings.constValue(expression)
  if (!ctx.bindings.program.ts.isNumericLiteral(v)) return undefined
  const n = Number(v.text)
  return Number.isSafeInteger(n) && n >= minimum ? n : undefined
}

export const concurrency = (ctx: ExtractCtx, expression: Expression | undefined): EffectConcurrency | undefined => {
  if (expression === undefined) return "sequential"
  const props = ctx.bindings.props(expression)
  if (props === undefined) return undefined
  const option = props.get("concurrency")
  if (option === undefined) return "sequential"
  const { ts } = ctx.bindings.program
  if (ts.isMethodDeclaration(option)) return undefined
  const v = option as Expression
  const str = ctx.bindings.key(v)
  if (str === "unbounded") return str
  const n = integer(ctx, v, 1)
  return n === 1 ? "sequential" : n
}

export const literalGuard = (ctx: ExtractCtx, expression: Expression): EffectGuard | undefined => {
  const { ts, checker } = ctx.bindings.program
  const expr = ctx.bindings.constValue(expression)
  if (expr.kind === ts.SyntaxKind.TrueKeyword || expr.kind === ts.SyntaxKind.FalseKeyword) {
    return { kind: "literal", value: expr.kind === ts.SyntaxKind.TrueKeyword }
  }
  if (ts.isIdentifier(expr)) {
    const symbol = ctx.bindings.program.symbolOf(expr)
    const decl = symbol?.valueDeclaration
    const name = ctx.bindings.identity(expr)
    const bound = name !== undefined ? ctx.guardValues?.get(name) : undefined
    if (bound !== undefined) return bound
    if (
      name !== undefined &&
      ctx.guardInputs.has(name) &&
      decl !== undefined &&
      ts.isParameter(decl) &&
      decl.initializer === undefined &&
      (checker.getTypeAtLocation(decl.name).flags & ts.TypeFlags.Boolean) !== 0
    )
      return { kind: "input", name }
  }
  if (ts.isPrefixUnaryExpression(expr) && expr.operator === ts.SyntaxKind.ExclamationToken) {
    const operand = literalGuard(ctx, expr.operand)
    return operand === undefined ? undefined : { kind: "not", operand }
  }
  if (ts.isBinaryExpression(expr)) {
    const op = expr.operatorToken.kind
    if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) {
      const left = literalGuard(ctx, expr.left)
      const right = literalGuard(ctx, expr.right)
      if (left !== undefined && right !== undefined) return { kind: op === ts.SyntaxKind.AmpersandAmpersandToken ? "and" : "or", left, right }
    }
  }
  return undefined
}

export const arrayElements = (ctx: ExtractCtx, expression: Expression | undefined): readonly Expression[] | undefined => {
  if (expression === undefined) return undefined
  const v = ctx.bindings.constValue(expression)
  const { ts } = ctx.bindings.program
  return ts.isArrayLiteralExpression(v) && v.elements.every((e) => !ts.isSpreadElement(e) && !ts.isOmittedExpression(e)) ? v.elements : undefined
}

export const itemError = (ctx: ExtractCtx, expression: Expression | undefined): string | undefined => {
  const value = ctx.bindings.props(expression)?.get("_tag")
  if (value !== undefined && !ctx.bindings.program.ts.isMethodDeclaration(value)) return ctx.bindings.key(value as Expression)
  if (expression === undefined) return undefined
  const { ts } = ctx.bindings.program
  const expr = ctx.bindings.constValue(expression)
  if (!ts.isNewExpression(expr)) return undefined
  const decl = ctx.bindings.program.symbolOf(expr.expression)?.valueDeclaration
  if (decl === undefined || !ts.isClassDeclaration(decl)) return undefined
  for (const heritage of decl.heritageClauses ?? []) {
    for (const spec of heritage.types) {
      if (!ts.isCallExpression(spec.expression)) continue
      const ctor = spec.expression.expression
      const p = ctx.bindings.path(ts.isCallExpression(ctor) ? ctor.expression : ctor)
      if (p === "Schema.TaggedError" || p === "Schema.TaggedErrorClass" || p === "Data.TaggedError") return ctx.bindings.key(spec.expression.arguments[0])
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

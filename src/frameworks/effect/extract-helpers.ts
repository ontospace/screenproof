import { SYNTHETIC_LIB_PATH } from "../../verify/ts-dataflow/lib-source"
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
  readonly returnErrorTag?: string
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

export interface ErrorTagInfo {
  readonly tag?: string
  readonly unresolvedExternalError?: string
}

const taggedBasePaths = new Set(["Schema.TaggedError", "Schema.TaggedErrorClass", "Data.TaggedError", "Data.TaggedClass"])

const stringLiteralFromTypeNode = (ctx: ExtractCtx, typeNode: Node | undefined): string | undefined => {
  const { ts } = ctx.bindings.program
  return typeNode !== undefined && ts.isLiteralTypeNode(typeNode) && ts.isStringLiteralLike(typeNode.literal) ? typeNode.literal.text : undefined
}

const typeNodeHasTagParam = (ts: ExtractCtx["bindings"]["program"]["ts"], node: Node | undefined, tagTypeParam: string): boolean => {
  if (node === undefined) return false
  if (ts.isTypeLiteralNode(node)) {
    return node.members.some(
      (m) =>
        ts.isPropertySignature(m) &&
        m.name !== undefined &&
        (ts.isIdentifier(m.name) || ts.isStringLiteralLike(m.name)) &&
        m.name.text === "_tag" &&
        m.type !== undefined &&
        ts.isTypeReferenceNode(m.type) &&
        ts.isIdentifier(m.type.typeName) &&
        m.type.typeName.text === tagTypeParam
    )
  }
  if (ts.isIntersectionTypeNode(node)) return node.types.some((t) => typeNodeHasTagParam(ts, t, tagTypeParam))
  if (ts.isParenthesizedTypeNode(node)) return typeNodeHasTagParam(ts, node.type, tagTypeParam)
  return false
}

const isTaggedFactorySignature = (ts: ExtractCtx["bindings"]["program"]["ts"], fnType: Node | undefined): boolean => {
  if (fnType === undefined || !ts.isFunctionTypeNode(fnType) || !fnType.typeParameters?.length || fnType.parameters.length < 1) return false
  const tagParam = fnType.parameters[0]!
  const tagTypeParam = fnType.typeParameters[0]!.name.text
  if (tagParam.type === undefined || !ts.isTypeReferenceNode(tagParam.type) || !ts.isIdentifier(tagParam.type.typeName) || tagParam.type.typeName.text !== tagTypeParam) {
    return false
  }
  const inner = fnType.type
  return ts.isConstructorTypeNode(inner) && typeNodeHasTagParam(ts, inner.type, tagTypeParam)
}

const isTaggedFactoryDecl = async (ctx: ExtractCtx, ctor: Node): Promise<boolean> => {
  const { ts } = ctx.bindings.program
  const sym = await ctx.bindings.program.symbolOf(ctor)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (decl === undefined) return false
  if (ts.isVariableDeclaration(decl)) {
    if (isTaggedFactorySignature(ts, decl.type)) return true
    const init = decl.initializer
    if (init !== undefined && (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) && init.typeParameters?.length && init.parameters.length >= 1) {
      const tagTypeParam = init.typeParameters[0]!.name.text
      const paramType = init.parameters[0]!.type
      if (paramType !== undefined && ts.isTypeReferenceNode(paramType) && ts.isIdentifier(paramType.typeName) && paramType.typeName.text === tagTypeParam) {
        return init.type !== undefined && ts.isConstructorTypeNode(init.type) && typeNodeHasTagParam(ts, init.type.type, tagTypeParam)
      }
    }
  }
  return false
}

const classTagFromDecl = async (ctx: ExtractCtx, decl: Node | undefined, seen = new Set<Node>()): Promise<string | undefined> => {
  const { ts } = ctx.bindings.program
  if (decl === undefined || seen.has(decl) || (!ts.isClassDeclaration(decl) && !ts.isClassExpression(decl))) return undefined
  seen.add(decl)
  for (const heritage of decl.heritageClauses ?? []) {
    if (heritage.token !== ts.SyntaxKind.ExtendsKeyword) continue
    for (const base of heritage.types.map(heritageExpression)) {
      if (ts.isCallExpression(base)) {
        const ctor = base.expression
        const target = ts.isCallExpression(ctor) ? ctor.expression : ctor
        const p = await ctx.bindings.path(target)
        if ((p !== undefined && taggedBasePaths.has(p)) || (await isTaggedFactoryDecl(ctx, target))) {
          const tag = await ctx.bindings.key(base.arguments[0])
          if (tag !== undefined) return tag
        }
      }
    }
  }
  for (const member of decl.members) {
    if (!ts.isPropertyDeclaration(member)) continue
    const name = member.name
    const key = ts.isIdentifier(name) || ts.isStringLiteralLike(name) ? name.text : undefined
    if (key !== "_tag") continue
    const initTag = await ctx.bindings.key(member.initializer)
    if (initTag !== undefined) return initTag
    const typeTag = stringLiteralFromTypeNode(ctx, member.type)
    if (typeTag !== undefined) return typeTag
  }
  for (const heritage of decl.heritageClauses ?? []) {
    if (heritage.token !== ts.SyntaxKind.ExtendsKeyword) continue
    for (const base of heritage.types.map(heritageExpression)) {
      if (ts.isExpression(base) && !ts.isCallExpression(base)) {
        const baseDecl = (await ctx.bindings.program.symbolOf(base))?.valueDeclaration
        const inherited = await classTagFromDecl(ctx, baseDecl, seen)
        if (inherited !== undefined) return inherited
      }
    }
  }
  return undefined
}

const tagFromType = async (ctx: ExtractCtx, node: Node): Promise<string | undefined> => {
  const { checker } = ctx.bindings.program
  const type = await checker.getTypeAtLocation(node)
  const tagProp = await type.getProperty("_tag")
  if (tagProp === undefined) return undefined
  const decl = tagProp.valueDeclaration ?? tagProp.declarations?.[0]
  if (decl === undefined) return undefined
  const propType = await checker.getTypeAtLocation(decl)
  return propType.isStringLiteral() ? propType.value : undefined
}

const entityNamePath = async (ctx: ExtractCtx, name: Node): Promise<string | undefined> => {
  const { ts } = ctx.bindings.program
  if (ts.isIdentifier(name)) return await ctx.bindings.path(name)
  if (ts.isQualifiedName(name)) {
    const left = await entityNamePath(ctx, name.left)
    return left === undefined ? undefined : `${left}.${name.right.text}`
  }
  return undefined
}

export const declaredEffectErrorTag = async (ctx: ExtractCtx, fn: FunctionLikeDeclaration): Promise<string | undefined> => {
  const { ts } = ctx.bindings.program
  if (fn.type === undefined || !ts.isTypeReferenceNode(fn.type)) return undefined
  const refPath = await entityNamePath(ctx, fn.type.typeName)
  if (refPath !== "Effect.Effect" || fn.type.typeArguments === undefined || fn.type.typeArguments.length < 2) return undefined
  const errorType = fn.type.typeArguments[1]
  if (errorType === undefined) return undefined
  if (ts.isTypeReferenceNode(errorType)) {
    const sym = await ctx.bindings.program.symbolOf(errorType.typeName)
    const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
    const fromClass = await classTagFromDecl(ctx, decl)
    if (fromClass !== undefined) return fromClass
  }
  return await tagFromType(ctx, errorType)
}

const hasUnresolvedImportedBase = async (ctx: ExtractCtx, decl: Node | undefined, seen = new Set<Node>()): Promise<boolean> => {
  const { ts } = ctx.bindings.program
  if (decl === undefined || seen.has(decl) || (!ts.isClassDeclaration(decl) && !ts.isClassExpression(decl))) return false
  seen.add(decl)
  for (const heritage of decl.heritageClauses ?? []) {
    if (heritage.token !== ts.SyntaxKind.ExtendsKeyword) continue
    for (const typeNode of heritage.types) {
      const rawBase = heritageExpression(typeNode)
      const isCallBase = ts.isCallExpression(rawBase)
      let cur: Node = rawBase
      while (
        ts.isCallExpression(cur) ||
        ts.isPropertyAccessExpression(cur) ||
        ts.isElementAccessExpression(cur) ||
        ts.isParenthesizedExpression(cur) ||
        ts.isNonNullExpression(cur) ||
        ts.isAsExpression(cur)
      ) {
        cur = cur.expression
      }
      if (!ts.isIdentifier(cur)) continue
      const baseSym = await ctx.bindings.program.symbolOf(cur)
      const baseDecl = baseSym?.valueDeclaration ?? baseSym?.declarations?.[0]
      if (baseDecl !== undefined && (ts.isImportSpecifier(baseDecl) || ts.isNamespaceImport(baseDecl) || ts.isImportClause(baseDecl))) return true
      if (baseDecl !== undefined && ts.isSourceFile(baseDecl) && isCallBase) return true
      if (baseDecl !== undefined && (ts.isClassDeclaration(baseDecl) || ts.isClassExpression(baseDecl)) && (await hasUnresolvedImportedBase(ctx, baseDecl, seen))) return true
    }
  }
  return false
}

const isSyntheticLibNode = (decl: Node | undefined): boolean => decl?.getSourceFile()?.fileName === SYNTHETIC_LIB_PATH

const isConcreteUntaggedExpr = async (ctx: ExtractCtx, expression: Expression): Promise<boolean> => {
  const { ts } = ctx.bindings.program
  const expr = await ctx.bindings.constValue(expression)
  if (
    ts.isStringLiteralLike(expr) ||
    ts.isNumericLiteral(expr) ||
    ts.isBigIntLiteral(expr) ||
    expr.kind === ts.SyntaxKind.TrueKeyword ||
    expr.kind === ts.SyntaxKind.FalseKeyword ||
    expr.kind === ts.SyntaxKind.NullKeyword ||
    (ts.isIdentifier(expr) && expr.text === "undefined") ||
    ts.isTemplateExpression(expr)
  ) {
    return true
  }
  if (ts.isObjectLiteralExpression(expr)) {
    return expr.properties.every((p) => {
      if (ts.isSpreadAssignment(p) || ts.isGetAccessorDeclaration(p) || ts.isSetAccessorDeclaration(p)) return false
      const key = ts.isIdentifier(p.name) || ts.isStringLiteralLike(p.name) || ts.isNumericLiteral(p.name) ? p.name.text : undefined
      return key !== undefined && key !== "_tag"
    })
  }
  if (ts.isNewExpression(expr)) {
    const sym = await ctx.bindings.program.symbolOf(expr.expression)
    const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
    if (isSyntheticLibNode(decl)) return true
    if (decl !== undefined && (ts.isClassDeclaration(decl) || ts.isClassExpression(decl))) {
      return (await classTagFromDecl(ctx, decl)) === undefined && !(await hasUnresolvedImportedBase(ctx, decl))
    }
  }
  return false
}

const collectReturnExprs = (ts: ExtractCtx["bindings"]["program"]["ts"], node: Node): readonly Expression[] | undefined => {
  const returns: Expression[] = []
  let opaque = false
  const definitelyReturns = (stmt: Node): boolean => {
    if (ts.isReturnStatement(stmt)) return true
    if (ts.isBlock(stmt)) return stmt.statements.some(definitelyReturns)
    if (ts.isIfStatement(stmt)) return stmt.elseStatement !== undefined && definitelyReturns(stmt.thenStatement) && definitelyReturns(stmt.elseStatement)
    return false
  }
  const walk = (n: Node): void => {
    if (opaque) return
    if (n !== node && (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isClassDeclaration(n) || ts.isMethodDeclaration(n))) return
    if (ts.isThrowStatement(n)) {
      opaque = true
      return
    }
    if (ts.isReturnStatement(n)) {
      if (n.expression === undefined) {
        opaque = true
        return
      }
      returns.push(n.expression)
      return
    }
    ts.forEachChild(n, walk)
  }
  if (!ts.isBlock(node)) return [node as Expression]
  walk(node)
  if (opaque || returns.length === 0 || !definitelyReturns(node)) return undefined
  return returns
}

const describeErrorExpr = async (ctx: ExtractCtx, expr: Expression): Promise<string> => {
  const { ts } = ctx.bindings.program
  if (ts.isCallExpression(expr)) return (await ctx.bindings.path(expr.expression)) ?? expr.expression.getText()
  return (await ctx.bindings.path(expr)) ?? expr.getText()
}

export const resolveStreamSourceError = async (ctx: ExtractCtx, onError: Expression | FunctionLikeDeclaration | undefined): Promise<ErrorTagInfo> => {
  const fallback: ErrorTagInfo = { unresolvedExternalError: "Stream.fromReadableStream onError" }
  if (onError === undefined) return fallback
  const { ts } = ctx.bindings.program
  const fn = ts.isMethodDeclaration(onError) ? onError : ts.isExpression(onError) ? await ctx.bindings.functionOf(onError) : undefined
  if (fn?.body === undefined) return fallback
  const returns = collectReturnExprs(ts, fn.body)
  if (returns === undefined) return fallback
  const tags = new Set<string>()
  let sawUntagged = false
  for (const ret of returns) {
    const info = await resolveErrorTag(ctx, ret)
    if (info.unresolvedExternalError !== undefined) return { unresolvedExternalError: info.unresolvedExternalError }
    if (info.tag !== undefined) tags.add(info.tag)
    else if (await isConcreteUntaggedExpr(ctx, ret)) sawUntagged = true
    else return { unresolvedExternalError: await describeErrorExpr(ctx, ret) }
  }
  if (tags.size === 1 && !sawUntagged) return { tag: [...tags][0]! }
  if (tags.size === 0 && sawUntagged) return {}
  return fallback
}

export const resolveErrorTag = async (ctx: ExtractCtx, expression: Expression | undefined): Promise<ErrorTagInfo> => {
  const value = (await ctx.bindings.props(expression))?.get("_tag")
  if (value !== undefined && !ctx.bindings.program.ts.isMethodDeclaration(value)) {
    const tag = await ctx.bindings.key(value as Expression)
    if (tag !== undefined) return { tag }
  }
  if (expression === undefined) return {}
  const { ts } = ctx.bindings.program
  const expr = await ctx.bindings.constValue(expression)
  if (!ts.isNewExpression(expr)) return {}
  const sym = await ctx.bindings.program.symbolOf(expr.expression)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  const fromClass = await classTagFromDecl(ctx, decl)
  if (fromClass !== undefined) return { tag: fromClass }
  const fromType = await tagFromType(ctx, expr)
  if (fromType !== undefined) return { tag: fromType }
  const external = decl === undefined || ts.isImportSpecifier(decl) || ts.isNamespaceImport(decl) || ts.isImportClause(decl)
  if (external) {
    const ctorPath = await ctx.bindings.path(expr.expression)
    if (ctorPath !== undefined) {
      return ctx.returnErrorTag !== undefined ? { tag: ctx.returnErrorTag } : { unresolvedExternalError: ctorPath }
    }
  }
  if (await hasUnresolvedImportedBase(ctx, decl)) {
    const ctorName = (await ctx.bindings.path(expr.expression)) ?? expr.expression.getText()
    return ctx.returnErrorTag !== undefined ? { tag: ctx.returnErrorTag } : { unresolvedExternalError: ctorName }
  }
  return {}
}

export const clearVoidBoolean = (steps: readonly EffectStep[]): readonly EffectStep[] => {
  const last = steps.at(-1)
  return last?.kind === "effectValue" && last.booleanResult !== undefined
    ? [...steps.slice(0, -1), { kind: "effectValue", line: last.line, op: last.op, ...(last.file !== undefined ? { file: last.file } : {}) }]
    : steps
}

export const itemError = async (ctx: ExtractCtx, expression: Expression | undefined): Promise<string | undefined> => (await resolveErrorTag(ctx, expression)).tag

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

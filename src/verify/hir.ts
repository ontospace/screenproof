// Zero-lsc TypeScript AST to SSA-HIR lowering with optional dynamic typescript import.

import { parseSource } from "../lang/ts/client"
import { questionTokenOf } from "../lang/ts/compat"
import type { HirBinOp, HirComponentSkeleton, HirExpr, HirFunction, HirMachineInfo, HirModule, HirParam, HirType, HirTypeDecl } from "./hir-types"

export type { HirBinOp, HirComponentSkeleton, HirExpr, HirFunction, HirMachineInfo, HirModule, HirParam, HirType, HirTypeDecl, HirUnOp } from "./hir-types"

type TsModule = typeof import("../lang/ts")
type TsNode = import("../lang/ts").Node
type TsTypeNode = import("../lang/ts").TypeNode
type TsExpression = import("../lang/ts").Expression
type TsStatement = import("../lang/ts").Statement
type TsSourceFile = import("../lang/ts").SourceFile
type TsParam = import("../lang/ts").ParameterDeclaration

let cachedTs: TsModule | null | undefined

/** Load the compiler on first use. */
export const loadTypeScript = async (): Promise<TsModule | undefined> => {
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const [ast, compiler] = await Promise.all([import("tsrs/ast"), import("../lang/ts")])
    const merged: TsModule = { ...ast, ...compiler }
    // The module loads without the native compiler. Start it here, so that a missing binary is reported once.
    await merged.compilerApi()
    cachedTs = merged
    return merged
  } catch {
    cachedTs = null
    return undefined
  }
}

/** Return true only when HIR lowering completed without any unsupported constructs. */
export const isHirLoweringSupported = (hir: HirModule): boolean => hir.unsupported.length === 0

interface LowerCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly unsupported: string[]
  readonly types: Map<string, HirType>
  readonly ssaCounter: Map<string, number>
  scope: Map<string, string>
}

const lineOf = (ctx: LowerCtx, node: TsNode): number => ctx.sf.getLineAndCharacterOfPosition(node.getStart(ctx.sf)).line + 1
const fail = (ctx: LowerCtx, node: TsNode, reason: string): HirExpr => {
  ctx.unsupported.push(`line ${lineOf(ctx, node)}: ${reason}`)
  return { kind: "bool", value: false }
}
const bindSsa = (ctx: LowerCtx, base: string): string => {
  const n = ctx.ssaCounter.get(base) ?? 0
  ctx.ssaCounter.set(base, n + 1)
  const name = `${base}_${n}`
  ctx.scope.set(base, name)
  return name
}

const lowerTypeNode = (ctx: LowerCtx, node: TsTypeNode | undefined): HirType => {
  const { ts } = ctx
  if (node === undefined) return { kind: "unknown" }
  if (node.kind === ts.SyntaxKind.NumberKeyword) return { kind: "int" }
  if (node.kind === ts.SyntaxKind.BooleanKeyword) return { kind: "bool" }
  if (node.kind === ts.SyntaxKind.StringKeyword) return { kind: "string" }
  if (node.kind === ts.SyntaxKind.VoidKeyword) return { kind: "void" }
  if (node.kind === ts.SyntaxKind.AnyKeyword || node.kind === ts.SyntaxKind.UnknownKeyword) {
    ctx.unsupported.push(`line ${lineOf(ctx, node)}: unsupported type 'any'/'unknown'`)
    return { kind: "unknown" }
  }
  if (ts.isParenthesizedTypeNode(node)) return lowerTypeNode(ctx, node.type)
  if (ts.isArrayTypeNode(node)) return { kind: "array", element: lowerTypeNode(ctx, node.elementType) }
  if (ts.isTypeReferenceNode(node)) {
    const name = node.typeName.getText(ctx.sf)
    if (name === "Readonly" && node.typeArguments?.[0]) return lowerTypeNode(ctx, node.typeArguments[0])
    if ((name === "ReadonlyArray" || name === "Array") && node.typeArguments?.[0]) return { kind: "array", element: lowerTypeNode(ctx, node.typeArguments[0]) }
    return { kind: "ref", name }
  }
  if (ts.isTypeLiteralNode(node)) {
    const fields: { name: string; type: HirType; optional?: boolean }[] = []
    let tagField: string | undefined
    let tagValue: string | undefined
    let tagCount = 0
    for (const m of node.members) {
      if (ts.isPropertySignature(m) && m.name) {
        const mName = m.name.getText(ctx.sf)
        if (m.type && ts.isLiteralTypeNode(m.type) && ts.isStringLiteral(m.type.literal)) {
          tagCount += 1
          if (tagField === undefined || mName === "kind" || mName === "type" || mName === "tag") {
            if (tagField !== undefined && tagField !== mName && tagValue !== undefined) fields.push({ name: tagField, type: { kind: "string" } })
            tagField = mName
            tagValue = m.type.literal.text
            continue
          }
        }
        fields.push({ name: mName, type: lowerTypeNode(ctx, m.type), ...(questionTokenOf(m) ? { optional: true } : {}) })
      } else ctx.unsupported.push(`line ${lineOf(ctx, m)}: unsupported object type member`)
    }
    if (tagCount === 1 && tagField !== undefined && tagValue !== undefined && fields.every((f) => !f.optional)) {
      return { kind: "union", tagField, variants: [{ tag: tagValue, fields: fields.map((f) => ({ name: f.name, type: f.type })) }] }
    }
    return { kind: "record", fields }
  }
  if (ts.isUnionTypeNode(node)) {
    const variants: { tag: string; fields: { name: string; type: HirType }[] }[] = []
    let tagField: string | undefined
    for (const part of node.types) {
      if (!ts.isTypeLiteralNode(part)) return (ctx.unsupported.push(`line ${lineOf(ctx, part)}: union variant must be an object literal type`), { kind: "unknown" })
      let tag: string | undefined
      const fields: { name: string; type: HirType }[] = []
      for (const m of part.members) {
        if (!ts.isPropertySignature(m) || !m.name) continue
        const mName = m.name.getText(ctx.sf)
        if (m.type && ts.isLiteralTypeNode(m.type) && ts.isStringLiteral(m.type.literal) && (tagField === undefined || mName === tagField)) {
          tagField = mName
          tag = m.type.literal.text
        } else fields.push({ name: mName, type: lowerTypeNode(ctx, m.type) })
      }
      if (tag === undefined) return (ctx.unsupported.push(`line ${lineOf(ctx, part)}: union variant missing string literal tag`), { kind: "unknown" })
      variants.push({ tag, fields })
    }
    if (tagField !== undefined) return { kind: "union", tagField, variants }
  }
  ctx.unsupported.push(`line ${lineOf(ctx, node)}: unsupported type syntax '${node.getText(ctx.sf).slice(0, 40)}'`)
  return { kind: "unknown" }
}

const mapBinOp = (ts: TsModule, kind: number): HirBinOp | undefined => {
  const table: Readonly<Record<number, HirBinOp>> = {
    [ts.SyntaxKind.PlusToken]: "+",
    [ts.SyntaxKind.MinusToken]: "-",
    [ts.SyntaxKind.AsteriskToken]: "*",
    [ts.SyntaxKind.EqualsEqualsEqualsToken]: "==",
    [ts.SyntaxKind.EqualsEqualsToken]: "==",
    [ts.SyntaxKind.ExclamationEqualsEqualsToken]: "!=",
    [ts.SyntaxKind.ExclamationEqualsToken]: "!=",
    [ts.SyntaxKind.LessThanToken]: "<",
    [ts.SyntaxKind.LessThanEqualsToken]: "<=",
    [ts.SyntaxKind.GreaterThanToken]: ">",
    [ts.SyntaxKind.GreaterThanEqualsToken]: ">=",
    [ts.SyntaxKind.AmpersandAmpersandToken]: "&&",
    [ts.SyntaxKind.BarBarToken]: "||",
  }
  return table[kind]
}

const lowerCall = (ctx: LowerCtx, node: import("../lang/ts").CallExpression): HirExpr => {
  const { ts } = ctx
  if (ts.isPropertyAccessExpression(node.expression)) {
    const callee = node.expression.expression.getText(ctx.sf)
    const method = node.expression.name.text
    if (callee === "Math" && (method === "min" || method === "max" || method === "abs"))
      return { kind: "call", name: `Math.${method}`, args: node.arguments.map((a) => lowerExpr(ctx, a)) }
    if (callee === "Number" && method === "isSafeInteger" && node.arguments.length === 1)
      return { kind: "call", name: "Number.isSafeInteger", args: [lowerExpr(ctx, node.arguments[0]!)] }
    if (callee === "Math" && method === "random") return fail(ctx, node, "nondeterministic Math.random()")
    if (callee === "Date" && method === "now") return fail(ctx, node, "nondeterministic Date.now()")
    if (callee === "Reflect") return fail(ctx, node, "unsupported Reflect call")
    if ((method === "every" || method === "some") && node.arguments.length === 1) {
      const cb = node.arguments[0]!
      if (ts.isArrowFunction(cb) && cb.parameters.length === 1) {
        const saved = new Map(ctx.scope)
        const ssaParam = bindSsa(ctx, cb.parameters[0]!.name.getText(ctx.sf))
        const body = ts.isBlock(cb.body) ? lowerStmts(ctx, cb.body.statements) : lowerExpr(ctx, cb.body)
        ctx.scope = saved
        return { kind: "quant", quantifier: method === "every" ? "forall" : "exists", param: ssaParam, source: lowerExpr(ctx, node.expression.expression), body }
      }
    }
    return fail(ctx, node, `unsupported method call '${callee}.${method}'`)
  }
  const name = node.expression.getText(ctx.sf)
  if (name === "eval" || name === "Function") return fail(ctx, node, `unsupported dynamic call '${name}'`)
  return { kind: "call", name, args: node.arguments.map((a) => lowerExpr(ctx, a)) }
}

const lowerObjectLiteral = (ctx: LowerCtx, node: import("../lang/ts").ObjectLiteralExpression): HirExpr => {
  const { ts } = ctx
  let base: HirExpr | undefined
  const fields: { name: string; value: HirExpr }[] = []
  const put = (name: string, value: HirExpr): void => {
    const idx = fields.findIndex((f) => f.name === name)
    if (idx >= 0) fields[idx] = { name, value }
    else fields.push({ name, value })
  }
  const apply = (props: readonly import("../lang/ts").ObjectLiteralElementLike[]): HirExpr | undefined => {
    for (const p of props) {
      if (ts.isSpreadAssignment(p)) {
        const inner = ts.isParenthesizedExpression(p.expression) ? p.expression.expression : p.expression
        if (ts.isObjectLiteralExpression(inner)) {
          const err = apply(inner.properties)
          if (err !== undefined) return err
        } else if (base === undefined && fields.length === 0) base = lowerExpr(ctx, p.expression)
        else return fail(ctx, p, "spread overriding earlier fields or multiple non-literal spreads cannot be lowered faithfully")
      } else if (ts.isPropertyAssignment(p)) put(p.name.getText(ctx.sf), lowerExpr(ctx, p.initializer))
      else if (ts.isShorthandPropertyAssignment(p)) put(p.name.text, { kind: "var", name: ctx.scope.get(p.name.text) ?? p.name.text })
      else return fail(ctx, p, "unsupported object literal member")
    }
    return undefined
  }
  const err = apply(node.properties)
  return err ?? (base !== undefined ? { kind: "update", base, updates: fields } : { kind: "record", fields })
}

const isUnsafeCast = (ts: TsModule, node: import("../lang/ts").AsExpression | import("../lang/ts").TypeAssertion): boolean => {
  if (node.type.kind === ts.SyntaxKind.AnyKeyword) return true
  const inner = ts.isParenthesizedExpression(node.expression) ? node.expression.expression : node.expression
  if (ts.isAsExpression(inner) || ts.isTypeAssertionExpression(inner)) {
    if (inner.type.kind === ts.SyntaxKind.UnknownKeyword || inner.type.kind === ts.SyntaxKind.AnyKeyword) return true
  }
  return false
}

const lowerExpr = (ctx: LowerCtx, node: TsExpression): HirExpr => {
  const { ts } = ctx
  if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node)) {
    if ((ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) && isUnsafeCast(ts, node)) {
      return fail(ctx, node, "unsafe 'as any' or double cast ('as unknown as T')")
    }
    return lowerExpr(ctx, node.expression)
  }
  if (ts.isNumericLiteral(node)) {
    const val = Number(node.text)
    if (!Number.isFinite(val)) return fail(ctx, node, `non-finite numeric literal '${node.text}'`)
    if (Number.isInteger(val) && !node.text.includes(".") && !/[eE]/.test(node.text)) {
      if (!Number.isSafeInteger(val)) return fail(ctx, node, `numeric literal '${node.text}' is outside IEEE-754 safe integer range`)
      return { kind: "int", value: val }
    }
    return { kind: "real", value: val }
  }
  if (node.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true }
  if (node.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false }
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return { kind: "string", value: node.text }
  if (ts.isIdentifier(node)) return { kind: "var", name: ctx.scope.get(node.text) ?? node.text }
  if (ts.isPropertyAccessExpression(node))
    return node.name.text === "length"
      ? { kind: "len", target: lowerExpr(ctx, node.expression) }
      : { kind: "field", target: lowerExpr(ctx, node.expression), field: node.name.text }
  if (ts.isElementAccessExpression(node)) return { kind: "index", target: lowerExpr(ctx, node.expression), index: lowerExpr(ctx, node.argumentExpression) }
  if (ts.isPrefixUnaryExpression(node)) {
    if (node.operator === ts.SyntaxKind.ExclamationToken) return { kind: "unop", op: "!", expr: lowerExpr(ctx, node.operand) }
    if (node.operator === ts.SyntaxKind.MinusToken) return { kind: "unop", op: "-", expr: lowerExpr(ctx, node.operand) }
    return fail(ctx, node, "unsupported unary operator")
  }
  if (ts.isBinaryExpression(node)) {
    if (node.operatorToken.kind === ts.SyntaxKind.SlashToken || node.operatorToken.kind === ts.SyntaxKind.PercentToken) {
      return fail(ctx, node, `unsupported binary operator '${node.operatorToken.getText(ctx.sf)}' (JS float/truncating semantics diverge from Dafny integer arithmetic)`)
    }
    const op = mapBinOp(ts, node.operatorToken.kind)
    return op !== undefined
      ? { kind: "binop", op, left: lowerExpr(ctx, node.left), right: lowerExpr(ctx, node.right) }
      : fail(ctx, node, `unsupported binary operator '${node.operatorToken.getText(ctx.sf)}'`)
  }
  if (ts.isConditionalExpression(node))
    return { kind: "if", cond: lowerExpr(ctx, node.condition), thenExpr: lowerExpr(ctx, node.whenTrue), elseExpr: lowerExpr(ctx, node.whenFalse) }
  if (ts.isObjectLiteralExpression(node)) return lowerObjectLiteral(ctx, node)
  if (ts.isArrayLiteralExpression(node)) return { kind: "array", items: node.elements.map((e) => lowerExpr(ctx, e)) }
  if (ts.isCallExpression(node)) return lowerCall(ctx, node)
  if (ts.isNewExpression(node)) return fail(ctx, node, `unsupported constructor 'new ${node.expression.getText(ctx.sf)}'`)
  if (ts.isAwaitExpression(node)) return fail(ctx, node, "unsupported async/await expression")
  if (ts.isYieldExpression(node)) return fail(ctx, node, "unsupported yield expression")
  return fail(ctx, node, `unsupported expression syntax '${ts.SyntaxKind[node.kind]}'`)
}

const lowerStmts = (ctx: LowerCtx, stmts: readonly TsStatement[], cont: readonly TsStatement[] = []): HirExpr => {
  const { ts } = ctx
  const [head, ...rest] = stmts
  if (head === undefined) return cont.length > 0 ? lowerStmts(ctx, cont, []) : fail(ctx, ctx.sf, "missing return statement in verifiable function")
  if (ts.isReturnStatement(head)) return head.expression ? lowerExpr(ctx, head.expression) : fail(ctx, head, "return statement without expression")
  if (ts.isVariableStatement(head)) {
    const decls = head.declarationList.declarations
    if (decls.length === 0) return fail(ctx, head, "empty variable declaration")
    const lowered: { name: string; value: HirExpr; valueType?: HirType }[] = []
    for (const d of decls) {
      if (!ts.isIdentifier(d.name) || d.initializer === undefined) return fail(ctx, d, "unsupported variable declaration")
      const valueType = d.type !== undefined ? lowerTypeNode(ctx, d.type) : undefined
      lowered.push({ name: bindSsa(ctx, d.name.text), value: lowerExpr(ctx, d.initializer), ...(valueType !== undefined ? { valueType } : {}) })
    }
    let body = lowerStmts(ctx, rest, cont)
    for (let i = lowered.length - 1; i >= 0; i -= 1) {
      const entry = lowered[i]!
      body = { kind: "let", name: entry.name, value: entry.value, ...(entry.valueType !== undefined ? { valueType: entry.valueType } : {}), body }
    }
    return body
  }
  if (ts.isIfStatement(head)) {
    const cond = lowerExpr(ctx, head.expression)
    const after = [...rest, ...cont]
    const saved = new Map(ctx.scope)
    const thenExpr = lowerStmts(ctx, ts.isBlock(head.thenStatement) ? head.thenStatement.statements : [head.thenStatement], after)
    ctx.scope = saved
    const elseExpr = head.elseStatement ? lowerStmts(ctx, ts.isBlock(head.elseStatement) ? head.elseStatement.statements : [head.elseStatement], after) : lowerStmts(ctx, after, [])
    ctx.scope = saved
    return { kind: "if", cond, thenExpr, elseExpr }
  }
  if (ts.isSwitchStatement(head)) {
    const disc = lowerExpr(ctx, head.expression)
    const after = [...rest, ...cont]
    let acc: HirExpr | undefined
    let fallthrough: HirExpr | undefined
    for (let i = head.caseBlock.clauses.length - 1; i >= 0; i -= 1) {
      const clause = head.caseBlock.clauses[i]!
      const saved = new Map(ctx.scope)
      const last = clause.statements[clause.statements.length - 1]
      const body =
        clause.statements.length === 0
          ? (fallthrough ?? fail(ctx, clause, "empty switch fallthrough clause"))
          : last !== undefined && ts.isBreakStatement(last)
            ? lowerStmts(ctx, clause.statements.slice(0, -1), after)
            : lowerStmts(ctx, clause.statements, [])
      ctx.scope = saved
      fallthrough = body
      acc = ts.isDefaultClause(clause)
        ? body
        : {
            kind: "if",
            cond: { kind: "binop", op: "==", left: disc, right: lowerExpr(ctx, clause.expression) },
            thenExpr: body,
            elseExpr: acc ?? fail(ctx, head, "non-exhaustive switch statement"),
          }
    }
    return acc ?? fail(ctx, head, "empty switch statement")
  }
  if (ts.isBreakStatement(head)) return lowerStmts(ctx, cont, [])
  if (ts.isTryStatement(head)) return fail(ctx, head, "unsupported try/catch statement")
  if (ts.isThrowStatement(head)) return fail(ctx, head, "unsupported throw statement")
  if (ts.isWhileStatement(head) || ts.isForStatement(head) || ts.isForOfStatement(head) || ts.isForInStatement(head)) return fail(ctx, head, "unsupported imperative loop")
  return fail(ctx, head, `unsupported statement syntax '${ts.SyntaxKind[head.kind]}'`)
}

const isExported = (ts: TsModule, node: TsNode): boolean => ts.canHaveModifiers(node) && (ts.getModifiers(node)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false)

const collectComponentSkeleton = (ctx: LowerCtx, name: string, params: readonly TsParam[], body: TsNode): HirComponentSkeleton | undefined => {
  const { ts } = ctx
  let hasJsx = false
  const hooks = new Set<string>()
  const jsxTags = new Set<string>()
  const eventHandlers = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
      hasJsx = true
      jsxTags.add(n.tagName.getText(ctx.sf))
      for (const attr of n.attributes.properties) {
        if (ts.isJsxAttribute(attr) && /^on[A-Z]/.test(attr.name.getText(ctx.sf))) eventHandlers.add(attr.name.getText(ctx.sf))
      }
    }
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && /^use[A-Z]/.test(n.expression.text)) hooks.add(n.expression.text)
    ts.forEachChild(n, visit)
  }
  visit(body)
  if (!hasJsx) return undefined
  const props = params.flatMap((p) => (ts.isObjectBindingPattern(p.name) ? p.name.elements.map((el) => el.name!.getText(ctx.sf)) : [p.name.getText(ctx.sf)]))
  return { name, props, hooks: [...hooks], jsxTags: [...jsxTags], eventHandlers: [...eventHandlers] }
}

const lowerFunctionBody = (
  ctx: LowerCtx,
  name: string,
  exported: boolean,
  params: readonly TsParam[],
  retType: TsTypeNode | undefined,
  body: TsExpression | import("../lang/ts").Block,
  isAsync: boolean
): HirFunction => {
  if (isAsync) ctx.unsupported.push(`line ${lineOf(ctx, body)}: async function '${name}' is not verifiable`)
  const saved = new Map(ctx.scope)
  const hirParams: HirParam[] = params.map((p) => ({ name: p.name.getText(ctx.sf), type: lowerTypeNode(ctx, p.type) }))
  const hirRet = lowerTypeNode(ctx, retType)
  const hirBody = ctx.ts.isBlock(body) ? lowerStmts(ctx, body.statements) : lowerExpr(ctx, body)
  ctx.scope = saved
  return { name, exported, params: hirParams, returnType: hirRet, body: hirBody, isLaw: name.startsWith("law_") || (name.startsWith("law") && exported && hirRet.kind === "bool") }
}

const exprReturnsWrappedState = (expr: HirExpr): boolean =>
  expr.kind === "record"
    ? expr.fields.some((f) => f.name === "state")
    : expr.kind === "if"
      ? exprReturnsWrappedState(expr.thenExpr) || exprReturnsWrappedState(expr.elseExpr)
      : expr.kind === "let" && exprReturnsWrappedState(expr.body)

const detectMachine = (types: readonly HirTypeDecl[], fns: readonly HirFunction[], unsupported: string[]): HirMachineInfo | undefined => {
  const initFn = fns.find((f) => f.exported && f.name === "init")
  const updateFn = fns.find((f) => f.exported && f.name === "update")
  const invFn = fns.find((f) => f.exported && f.name === "invariant")
  if (!initFn || !updateFn || !invFn) return undefined
  if (updateFn.params.length < 2) {
    unsupported.push("update function must declare at least 2 parameters (state, msg) for machine verification")
    return undefined
  }
  const msgParamType = updateFn.params[1]!.type
  if (msgParamType.kind === "unknown") {
    unsupported.push("update message parameter type is unknown or unlowerable")
    return undefined
  }
  const stateTypeName = invFn.params[0]?.type.kind === "ref" ? invFn.params[0].type.name : initFn.returnType.kind === "ref" ? initFn.returnType.name : (types[0]?.name ?? "State")
  const messageTypeName = msgParamType.kind === "ref" ? msgParamType.name : undefined
  const updateWrapsState =
    exprReturnsWrappedState(updateFn.body) ||
    (updateFn.returnType.kind === "record"
      ? updateFn.returnType.fields.some((f) => f.name === "state")
      : updateFn.returnType.kind === "ref" && updateFn.returnType.name !== stateTypeName)
  return {
    stateTypeName,
    ...(messageTypeName !== undefined ? { messageTypeName } : {}),
    messageType: msgParamType,
    initName: initFn.name,
    updateName: updateFn.name,
    invariantName: invFn.name,
    updateWrapsState,
  }
}

/** Lower a TypeScript/TSX source string into a fail-closed SSA-HIR module (zero `lsc` dependency). */
export const lowerTypeScriptToHir = async (source: string, fileName = "module.ts", sourceFile?: TsSourceFile): Promise<HirModule> => {
  const ts = await loadTypeScript()
  if (ts === undefined) return { file: fileName, types: [], functions: [], components: [], unsupported: ["TypeScript compiler package is not installed"] }
  const sf = sourceFile ?? (await parseSource(fileName, source))
  const ctx: LowerCtx = { ts, sf, unsupported: [], types: new Map(), ssaCounter: new Map(), scope: new Map() }
  const types: HirTypeDecl[] = []
  const functions: HirFunction[] = []
  const components: HirComponentSkeleton[] = []
  const registerFn = (
    name: string,
    exp: boolean,
    params: readonly TsParam[],
    ret: TsTypeNode | undefined,
    body: TsExpression | import("../lang/ts").Block,
    asyncFlag: boolean
  ): void => {
    const comp = collectComponentSkeleton(ctx, name, params, body)
    if (comp !== undefined) components.push(comp)
    else functions.push(lowerFunctionBody(ctx, name, exp, params, ret, body, asyncFlag))
  }
  for (const stmt of sf.statements) {
    if (ts.isTypeAliasDeclaration(stmt)) {
      const lowered = lowerTypeNode(ctx, stmt.type)
      types.push({ name: stmt.name.text, type: lowered })
      ctx.types.set(stmt.name.text, lowered)
    } else if (ts.isInterfaceDeclaration(stmt)) {
      const fields = stmt.members.flatMap((m) =>
        ts.isPropertySignature(m) && m.name ? [{ name: m.name.getText(sf), type: lowerTypeNode(ctx, m.type), ...(questionTokenOf(m) ? { optional: true } : {}) }] : []
      )
      const lowered: HirType = { kind: "record", fields }
      types.push({ name: stmt.name.text, type: lowered })
      ctx.types.set(stmt.name.text, lowered)
    } else if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      registerFn(stmt.name.text, isExported(ts, stmt), stmt.parameters, stmt.type, stmt.body, ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false)
    } else if (ts.isVariableStatement(stmt)) {
      const exp = isExported(ts, stmt)
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
          registerFn(
            decl.name.text,
            exp,
            decl.initializer.parameters,
            decl.initializer.type,
            decl.initializer.body,
            ts.getModifiers(decl.initializer)?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ?? false
          )
        }
      }
    } else if (ts.isClassDeclaration(stmt)) ctx.unsupported.push(`line ${lineOf(ctx, stmt)}: class declarations are not supported in HIR lowering`)
  }
  const machine = detectMachine(types, functions, ctx.unsupported)
  return { file: fileName, types, functions, ...(machine !== undefined ? { machine } : {}), components, unsupported: ctx.unsupported }
}

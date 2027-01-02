import type { FunctionLikeDeclaration, Node, Symbol as TsSymbol, TypeNode } from "../../../lang/ts"
import { isBody, type SourceModel } from "./source"

export const insideFinally = function (model: SourceModel, node: Node): boolean {
  let child = node
  let parent = node.parent
  while (parent && !isBody(model.ts, parent)) {
    if (model.ts.isTryStatement(parent) && parent.finallyBlock === child) return true
    child = parent
    parent = parent.parent
  }
  if (parent && isBody(model.ts, parent) && model.ts.isCallExpression(parent.parent) && model.ts.isPropertyAccessExpression(parent.parent.expression)) {
    return parent.parent.expression.name.text === "finally" && parent.parent.arguments[0] === parent
  }
  return false
}

export const insideCatch = function (model: SourceModel, node: Node): boolean {
  let parent = node.parent
  while (parent && !isBody(model.ts, parent)) {
    if (model.ts.isCatchClause(parent)) return true
    parent = parent.parent
  }
  return false
}

export const isVoidExternalCall = (model: SourceModel, node: Node): boolean => {
  const { ts } = model
  if (!ts.isCallExpression(node)) return false
  let cur: Node = node
  while (cur.parent && (ts.isAwaitExpression(cur.parent) || ts.isParenthesizedExpression(cur.parent))) {
    if (ts.isAwaitExpression(cur.parent)) return false
    cur = cur.parent
  }
  return cur.parent !== undefined && ts.isExpressionStatement(cur.parent)
}

export const isAwaitedCall = (model: SourceModel, node: Node): boolean => {
  let cur: Node = node
  while (cur.parent && (model.ts.isParenthesizedExpression(cur.parent) || model.ts.isNonNullExpression(cur.parent) || model.ts.isAsExpression(cur.parent))) cur = cur.parent
  return cur.parent !== undefined && model.ts.isAwaitExpression(cur.parent)
}

export const isIdScopedUpdater = async (model: SourceModel, fn: FunctionLikeDeclaration, localParamSyms: ReadonlySet<TsSymbol>): Promise<boolean> => {
  const { ts } = model
  if (localParamSyms.size === 0) return false
  const param = fn.parameters[0]?.name
  if (!param || !ts.isIdentifier(param) || !fn.body) return false
  const paramSym = await model.program.symbolOf(param)
  if (!paramSym) return false
  const body = ts.isBlock(fn.body) ? (fn.body.statements.length === 1 && ts.isReturnStatement(fn.body.statements[0]!) ? fn.body.statements[0]!.expression : undefined) : fn.body
  if (!body) return false
  let e = body
  while (ts.isParenthesizedExpression(e)) e = e.expression
  const isLocalParam = async (expr: Node): Promise<boolean> => {
    let cur = expr
    while (ts.isParenthesizedExpression(cur) || ts.isNonNullExpression(cur) || ts.isAsExpression(cur)) cur = cur.expression
    if (ts.isIdentifier(cur)) {
      const sym = await model.program.symbolOf(cur)
      return sym !== undefined && localParamSyms.has(sym)
    }
    return false
  }
  if (ts.isObjectLiteralExpression(e)) {
    const spreads = e.properties.filter((p) => ts.isSpreadAssignment(p))
    const others = e.properties.filter((p) => !ts.isSpreadAssignment(p))
    if (spreads.length === 1 && others.length > 0) {
      const spread = spreads[0]!
      if (ts.isIdentifier(spread.expression) && (await model.program.symbolOf(spread.expression)) === paramSym) {
        let allLocalComputed = true
        for (const p of others) {
          if (!ts.isPropertyAssignment(p) || !ts.isComputedPropertyName(p.name) || !(await isLocalParam(p.name.expression))) {
            allLocalComputed = false
            break
          }
        }
        if (allLocalComputed) return true
      }
    }
  }
  if (
    ts.isCallExpression(e) &&
    ts.isPropertyAccessExpression(e.expression) &&
    ts.isIdentifier(e.expression.expression) &&
    (await model.program.symbolOf(e.expression.expression)) === paramSym &&
    e.expression.name.text === "map" &&
    e.arguments.length === 1
  ) {
    const cb = e.arguments[0]!
    if ((ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) && cb.parameters.length >= 1 && ts.isIdentifier(cb.parameters[0]!.name)) {
      const itemSym = await model.program.symbolOf(cb.parameters[0]!.name)
      const ret = ts.isBlock(cb.body) ? (cb.body.statements.length === 1 && ts.isReturnStatement(cb.body.statements[0]!) ? cb.body.statements[0]!.expression : undefined) : cb.body
      if (itemSym && ret && ts.isConditionalExpression(ret)) {
        const cond = ret.condition
        const keepsOther = ts.isIdentifier(ret.whenFalse) && (await model.program.symbolOf(ret.whenFalse)) === itemSym
        if (
          keepsOther &&
          ts.isBinaryExpression(cond) &&
          (cond.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken || cond.operatorToken.kind === ts.SyntaxKind.EqualsEqualsToken)
        ) {
          const leftIsItemField =
            ts.isPropertyAccessExpression(cond.left) && ts.isIdentifier(cond.left.expression) && (await model.program.symbolOf(cond.left.expression)) === itemSym
          const rightIsItemField =
            ts.isPropertyAccessExpression(cond.right) && ts.isIdentifier(cond.right.expression) && (await model.program.symbolOf(cond.right.expression)) === itemSym
          if (leftIsItemField && (await isLocalParam(cond.right))) return true
          if (rightIsItemField && (await isLocalParam(cond.left))) return true
        }
      }
    }
  }
  return false
}

const returnsPromiseType = (ts: typeof import("../../../lang/ts"), t: TypeNode | undefined): boolean => {
  if (!t) return false
  if (ts.isParenthesizedTypeNode(t)) return returnsPromiseType(ts, t.type)
  if (ts.isUnionTypeNode(t)) return t.types.some((part) => returnsPromiseType(ts, part))
  if (ts.isFunctionTypeNode(t)) return returnsPromiseType(ts, t.type)
  if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName)) {
    return t.typeName.text === "Promise" || t.typeName.text === "PromiseLike"
  }
  return false
}

export const isComponentPropPromiseCallback = async (model: SourceModel, node: Node): Promise<boolean> => {
  const { ts } = model
  const sym = await model.program.symbolOf(node)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (!decl) return false
  if (ts.isBindingElement(decl) && ts.isObjectBindingPattern(decl.parent) && ts.isParameter(decl.parent.parent)) {
    const param = decl.parent.parent
    const key = decl.propertyName && ts.isIdentifier(decl.propertyName) ? decl.propertyName.text : decl.name && ts.isIdentifier(decl.name) ? decl.name.text : undefined
    if (!key) return false
    const paramType = await model.program.checker.getTypeAtLocation(param)
    const prop = await paramType.getProperty(key)
    const propDecl = prop?.valueDeclaration ?? prop?.declarations?.[0]
    const propTypeNode = propDecl && ts.isPropertySignature(propDecl) ? propDecl.type : undefined
    if (returnsPromiseType(ts, propTypeNode)) return true
    if (prop) {
      const propType = await model.program.checker.getTypeOfSymbolAtLocation(prop, param)
      for (const sig of (await propType.getCallSignatures?.()) ?? []) {
        const retType = await sig.getReturnType?.()
        const retName = retType?.symbol?.name
        if (retName === "Promise" || retName === "PromiseLike") return true
      }
    }
  }
  return false
}

export const getPropDefaultValue = async (model: SourceModel, node: Node): Promise<{ readonly found: true; readonly value: unknown } | { readonly found: false }> => {
  const { ts } = model
  const sym = await model.program.symbolOf(node)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (!decl || !ts.isBindingElement(decl) || !ts.isObjectBindingPattern(decl.parent) || !ts.isParameter(decl.parent.parent) || !decl.initializer) {
    return { found: false }
  }
  const init = decl.initializer
  if (init.kind === ts.SyntaxKind.TrueKeyword) return { found: true, value: true }
  if (init.kind === ts.SyntaxKind.FalseKeyword) return { found: true, value: false }
  if (init.kind === ts.SyntaxKind.NullKeyword) return { found: true, value: null }
  if (ts.isStringLiteralLike(init)) return { found: true, value: init.text }
  if (ts.isNumericLiteral(init)) return { found: true, value: Number(init.text) }
  if (ts.isArrayLiteralExpression(init) && init.elements.length === 0) return { found: true, value: [] }
  if (ts.isObjectLiteralExpression(init) && init.properties.length === 0) return { found: true, value: {} }
  return { found: false }
}

export const isOptionalPropWithoutCallback = async (model: SourceModel, node: Node): Promise<boolean> => {
  const { ts } = model
  const sym = await model.program.symbolOf(node)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (!decl || !ts.isBindingElement(decl) || !ts.isObjectBindingPattern(decl.parent) || !ts.isParameter(decl.parent.parent)) return false
  if (decl.initializer) return false
  const param = decl.parent.parent
  const key = decl.propertyName && ts.isIdentifier(decl.propertyName) ? decl.propertyName.text : decl.name && ts.isIdentifier(decl.name) ? decl.name.text : undefined
  if (!key) return false
  const paramType = await model.program.checker.getTypeAtLocation(param)
  const prop = await paramType.getProperty(key)
  if (!prop) return false
  return Boolean(prop.flags & ts.SymbolFlags.Optional)
}

export const isImportedOrPropBinding = async (model: SourceModel, node: Node): Promise<"prop" | "import" | undefined> => {
  const { ts } = model
  const sym = await model.program.symbolOf(node)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (!decl) return undefined
  if (ts.isBindingElement(decl) && ts.isObjectBindingPattern(decl.parent) && ts.isParameter(decl.parent.parent)) return "prop"
  if (ts.isImportSpecifier(decl) || ts.isImportClause(decl) || ts.isNamespaceImport(decl)) return "import"
  return undefined
}

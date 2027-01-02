import { forEachChildAsync } from "../../lang/ts/async"
import type { ClassLikeDeclaration } from "../../lang/ts"
import type { TsNode } from "../ast-utils"
import { symbolCell, type FloatModel, type FlowState, type Value } from "./float-model"

export interface ClassScope {
  readonly brand: number
  readonly bindings: ReadonlyMap<string, Value | null>
  readonly privateBrands: ReadonlyMap<string, number>
  readonly deferredAlias?: string
}
export interface ClassLexical {
  readonly receiver: Value
  readonly scope: ClassScope
}

export const contains = (n: TsNode, owner: TsNode): boolean => n.getSourceFile() === owner.getSourceFile() && n.pos >= owner.pos && n.end <= owner.end

const surroundingExpression = (m: FloatModel, node: ClassLikeDeclaration): TsNode => {
  const { ts } = m
  let expr: TsNode = node
  while (ts.isParenthesizedExpression(expr.parent) || ts.isAsExpression(expr.parent) || ts.isSatisfiesExpression(expr.parent) || ts.isNonNullExpression(expr.parent))
    expr = expr.parent
  return expr
}

export const inferredClassName = (m: FloatModel, node: ClassLikeDeclaration): string | undefined => {
  if (node.name) return node.name.text
  const { ts } = m
  const expr = surroundingExpression(m, node)
  const parent = expr.parent
  if (ts.isClassDeclaration(node) || ts.isExportAssignment(parent)) return "default"
  if (ts.isBinaryExpression(parent) && parent.right === expr && ts.isIdentifier(parent.left) && parent.operatorToken.kind === ts.SyntaxKind.EqualsToken) return parent.left.text
  if (ts.isVariableDeclaration(parent) || ts.isParameter(parent) || ts.isPropertyAssignment(parent) || ts.isPropertyDeclaration(parent)) {
    const { name } = parent
    if (ts.isIdentifier(name) || ts.isStringLiteralLike(name) || ts.isPrivateIdentifier(name)) return name.text
    if (ts.isNumericLiteral(name)) return String(Number(name.text))
    if (ts.isComputedPropertyName(name)) {
      const key = name.expression
      if (ts.isStringLiteralLike(key)) return key.text
      if (ts.isNumericLiteral(key)) return String(Number(key.text))
      return
    }
  }
  return ""
}

export const classScope = async (m: FloatModel, s: FlowState, node: ClassLikeDeclaration, self: Value, brand: number, outer?: ClassScope): Promise<ClassScope> => {
  const { ts } = m
  const scope = new Map<string, Value | null>()
  const privateBrands = new Map(outer?.privateBrands)
  const name = node.name && (await symbolCell(m, node.name))
  if (name !== undefined) scope.set(name, self)
  const wrapper = surroundingExpression(m, node)
  const decl = wrapper.parent
  const deferredAlias =
    ts.isVariableDeclaration(decl) && decl.initializer === wrapper && ts.isIdentifier(decl.name) && (decl.parent.flags & ts.NodeFlags.Const) !== 0
      ? await symbolCell(m, decl.name)
      : undefined
  if (deferredAlias !== undefined) scope.set(deferredAlias, self)
  for (const member of node.members) {
    if (!member.name || !ts.isPrivateIdentifier(member.name)) continue
    const id = await m.prog.symbolId(member.name)
    if (id !== undefined) privateBrands.set(id, brand)
  }
  const visit = async (n: TsNode) => {
    if (ts.isTypeNode(n)) return
    if (ts.isIdentifier(n)) {
      const id = await symbolCell(m, n)
      if (id !== undefined && !scope.has(id)) {
        const decl = (await m.prog.symbolOf(n))?.valueDeclaration
        if (decl && !contains(decl, node)) {
          // The value declaration of an imported namespace is the module's
          // SourceFile itself. It belongs to the module environment.
          let parent: TsNode | undefined = ts.isSourceFile(decl) ? decl : decl.parent
          while (parent && !ts.isSourceFile(parent) && !ts.isFunctionLike(parent)) parent = parent.parent
          if (!parent) {
            scope.set(id, null)
          } else if (ts.isFunctionLike(parent)) {
            const stable = ts.isVariableDeclaration(decl) && (decl.parent.flags & ts.NodeFlags.Const) !== 0
            const parameter = ts.isParameter(decl) && ![...m.writes.values()].some((writes) => writes.has(id))
            const prior = outer?.bindings.get(id)
            scope.set(id, prior !== undefined ? prior : stable || parameter ? (s.cells.get(id) ?? null) : null)
          }
        }
      }
    }
    await forEachChildAsync(n, visit)
  }
  if (!ts.isSourceFile(node.parent)) await visit(node)
  return { brand, bindings: scope, privateBrands, deferredAlias }
}

export const capturedValue = (m: FloatModel, s: FlowState, scope: ClassScope | undefined, key: string): Value | undefined => {
  if (scope?.deferredAlias === key && s.heap.get(scope.brand)?.classInitializing) {
    s.gaps.add("class alias was read before its binding initialized")
    return m.unknown("uninitialized class alias")
  }
  const v = scope?.bindings.get(key)
  if (v !== null) return v
  s.gaps.add("class captures a mutable or uninitialized local binding")
  return m.unknown("class lexical capture")
}

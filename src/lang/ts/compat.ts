// Names that the verifiers use and tsrs spells differently. Everything here is pure syntax.
import * as ast from "tsrs/ast"
import { ElementFlags, IndexKind, JsxEmit, ModuleKind, ModuleResolutionKind, SignatureKind, SymbolFlags, TypeFlags } from "tsrs/async"

export { ElementFlags, IndexKind, JsxEmit, ModuleKind, ModuleResolutionKind, SignatureKind, SymbolFlags, TypeFlags }

export type StringLiteralLike = ast.StringLiteral | ast.NoSubstitutionTemplateLiteral
export type PropertySignature = ast.PropertySignatureDeclaration
export type IterationStatement = ast.DoStatement | ast.WhileStatement | ast.ForStatement | ast.ForInOrOfStatement
export type FunctionLikeDeclarationBase = ast.FunctionLikeDeclaration
export type ClassLike = ast.ClassLikeDeclaration
type Visit<T> = (node: ast.Node) => T | undefined

export const forEachChild = <T>(node: ast.Node, visit: Visit<T>, visitNodes?: (nodes: ast.NodeArray<ast.Node>) => T | undefined): T | undefined =>
  node.forEachChild(visit, visitNodes)

export const isParameter = ast.isParameterDeclaration
export const isPropertySignature = ast.isPropertySignatureDeclaration
export const isTypeAssertionExpression = ast.isTypeAssertion
export const isGetAccessor = ast.isGetAccessorDeclaration
export const isSetAccessor = ast.isSetAccessorDeclaration
export const isStringLiteralLike = (node: ast.Node): node is StringLiteralLike => ast.isStringLiteral(node) || ast.isNoSubstitutionTemplateLiteral(node)
export const isClassLike = (node: ast.Node): node is ClassLike => ast.isClassDeclaration(node) || ast.isClassExpression(node)

const modifiersOf = (node: ast.Node): readonly ast.ModifierLike[] => (node as ast.Node & { readonly modifiers?: readonly ast.ModifierLike[] }).modifiers ?? []
export const getModifiers = (node: ast.Node): readonly ast.Modifier[] | undefined => {
  const found = modifiersOf(node).filter((item): item is ast.Modifier => !ast.isDecorator(item))
  return found.length === 0 ? undefined : found
}
export const getDecorators = (node: ast.Node): readonly ast.Decorator[] | undefined => {
  const found = modifiersOf(node).filter(ast.isDecorator)
  return found.length === 0 ? undefined : found
}

export const Extension = {
  Ts: ".ts",
  Tsx: ".tsx",
  Dts: ".d.ts",
  Js: ".js",
  Jsx: ".jsx",
  Json: ".json",
  Mjs: ".mjs",
  Mts: ".mts",
  Dmts: ".d.mts",
  Cjs: ".cjs",
  Cts: ".cts",
  Dcts: ".d.cts",
} as const

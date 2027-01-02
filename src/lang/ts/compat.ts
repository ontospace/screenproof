// Names that the verifiers use and tsrs spells differently. Everything here is pure syntax.
import * as ast from "tsrs/ast"
import type {} from "./augment"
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

/** `import type x`. tsrs stores the phase keyword instead of a flag. */
export const isTypeOnlyImport = (clause: ast.ImportClause | undefined): boolean => clause?.phaseModifier === ast.SyntaxKind.TypeKeyword

/** The `?` of an optional member. tsrs stores `?` and `!` of a member in one field. */
export const questionTokenOf = (node: ast.Node): ast.Node | undefined => {
  const { questionToken, postfixToken } = node as ast.Node & { readonly questionToken?: ast.Node; readonly postfixToken?: ast.Node }
  return questionToken ?? (postfixToken?.kind === ast.SyntaxKind.QuestionToken ? postfixToken : undefined)
}

/** A binding with a name. tsrs also uses this node kind, without a name, for a hole in an array pattern. */
export type BindingElement = ast.BindingElement & { readonly name: ast.BindingName }
export const isBindingElement = (node: ast.Node): node is BindingElement => ast.isBindingElement(node) && node.name !== undefined
export const isOmittedExpression = (node: ast.Node): node is ast.OmittedExpression => ast.isOmittedExpression(node) || (ast.isBindingElement(node) && node.name === undefined)

/** What a class or interface extends. tsrs gives a type reference for `implements` and for interface bases. */
export const heritageExpression = (element: ast.HeritageClauseElement): ast.Expression | ast.EntityName =>
  ast.isTypeReferenceNode(element) ? element.typeName : element.expression

/** The tsrs version is a type guard, which makes the file `never` when the answer is no. */
export const isExternalModule = (file: ast.SourceFile): boolean => ast.isExternalModule(file)

const BLOCK_BODY_KINDS = new Set<ast.SyntaxKind>([
  ast.SyntaxKind.FunctionDeclaration,
  ast.SyntaxKind.MethodDeclaration,
  ast.SyntaxKind.GetAccessor,
  ast.SyntaxKind.SetAccessor,
  ast.SyntaxKind.Constructor,
  ast.SyntaxKind.FunctionExpression,
])

const isTypeLikeKind = (kind: ast.SyntaxKind): boolean => kind >= ast.SyntaxKind.FirstTypeNode && kind <= ast.SyntaxKind.LastTypeNode

const patchedBodyPrototypes = new WeakSet<object>()

const findBlockChild = (node: ast.Node): ast.Node | undefined => {
  let found: ast.Node | undefined
  node.forEachChild((child) => {
    if (found === undefined && child.kind === ast.SyntaxKind.Block) found = child
  })
  return found
}

const findArrowBodyChild = (node: ast.Node): ast.Node | undefined => {
  let seenArrow = false
  let found: ast.Node | undefined
  node.forEachChild((child) => {
    if (found !== undefined) return
    if (seenArrow) found = child
    else if (child.kind === ast.SyntaxKind.EqualsGreaterThanToken) seenArrow = true
  })
  return found
}

/**
 * In tsrs@7.1.2, a leading JSDoc `@type {T}` in JS/JSX inserts the type node before a
 * function-like declaration's body, shifting `RemoteNode.prototype.body` onto that type
 * node (or onto `=>` for arrows). Recover the real body child once on the prototype.
 */
export const installBodyGetterFix = (sourceFile: ast.SourceFile): void => {
  const sample = sourceFile.statements[0] ?? sourceFile
  let proto: object | null = Object.getPrototypeOf(sample)
  while (proto !== null) {
    const desc = Object.getOwnPropertyDescriptor(proto, "body")
    if (desc !== undefined) {
      if (patchedBodyPrototypes.has(proto) || desc.get === undefined || !desc.configurable) return
      const originalGet = desc.get
      Object.defineProperty(proto, "body", {
        ...desc,
        get(this: ast.Node): unknown {
          const raw = originalGet.call(this) as ast.Node | undefined
          if (raw === undefined) return undefined
          const kind = this.kind
          if (BLOCK_BODY_KINDS.has(kind)) return raw.kind === ast.SyntaxKind.Block ? raw : findBlockChild(this)
          if (kind === ast.SyntaxKind.ArrowFunction) return raw.kind === ast.SyntaxKind.EqualsGreaterThanToken || isTypeLikeKind(raw.kind) ? findArrowBodyChild(this) : raw
          return raw
        },
      })
      patchedBodyPrototypes.add(proto)
      return
    }
    proto = Object.getPrototypeOf(proto)
  }
}

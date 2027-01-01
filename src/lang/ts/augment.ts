// Facts about tsrs trees that its declarations leave out. Types only: each one holds for every parsed tree.
import type * as ast from "tsrs/ast"

declare module "tsrs/ast" {
  interface ArrowFunction {
    readonly name?: undefined
  }
  interface SpreadAssignment {
    readonly name?: undefined
  }
  interface ClassElementBase {
    readonly name?: ast.PropertyName
  }
  interface ShorthandPropertyAssignment {
    readonly name: ast.Identifier
  }
  interface ImportClause {
    readonly parent: ast.ImportDeclaration
  }
  interface NamespaceImport {
    readonly parent: ast.ImportClause
  }
  interface NamedImports {
    readonly parent: ast.ImportClause
  }
  interface ImportSpecifier {
    readonly parent: ast.NamedImports
  }
  interface NamedExports {
    readonly parent: ast.ExportDeclaration
  }
  interface ExportSpecifier {
    readonly parent: ast.NamedExports
  }
  interface NamespaceExport {
    readonly parent: ast.ExportDeclaration
  }
  interface BindingElement {
    readonly parent: ast.BindingPattern
  }
  interface ParameterDeclaration {
    readonly parent: ast.SignatureDeclaration
  }
  interface JsxAttribute {
    readonly parent: ast.JsxAttributes
  }
  interface JsxSpreadAttribute {
    readonly parent: ast.JsxAttributes
  }
  interface JsxAttributes {
    readonly parent: ast.JsxOpeningElement | ast.JsxSelfClosingElement
  }
  interface JsxOpeningElement {
    readonly parent: ast.JsxElement
  }
  interface TypeElementBase {
    readonly name?: ast.PropertyName
  }
  // A module symbol declares its source file.
  interface SourceFile {
    readonly _declarationBrand: ast.Declaration["_declarationBrand"]
  }
}

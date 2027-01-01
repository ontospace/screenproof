import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow/program"
import type { FnNode } from "./lower-stmt-decls"
import { PRIM_BIGINT, PRIM_BOOL, PRIM_INT, PRIM_REAL, PRIM_STRING, UNKNOWN_TYPE } from "./lower-types"
import { hasOpaqueBigIntCarrier } from "./opaque-bigint"
import type { IrType } from "./types"

type Symbol = import("typescript").Symbol
type Declaration = import("typescript").Declaration
type Type = import("typescript").Type
export type EnumMemberSite = { readonly declaration: string; readonly member: string }
export interface CheckerIndex {
  readonly program: DataflowProgram
  readonly nodes: ReadonlyMap<string, ReadonlyMap<number, TsNode>>
  readonly originals: ReadonlyMap<string, TsSourceFile>
}

export const declarationKey = (node: TsNode): string => node.getSourceFile().fileName + ":" + node.getStart()

/** Every lookup is made in the same checker as the intrinsic lookup. Use the
 * declaration site, never the local spelling, as the cross-module identity. */
export const createModuleSymbols = (ts: TsModule, ast: () => CheckerIndex) => {
  const site = (scope: TsNode) =>
    ast()
      .nodes.get(scope.getSourceFile().fileName)
      ?.get(-1 - scope.getStart())
  const source = (sf: TsSourceFile) => ast().program.getSourceFile(sf.fileName)
  const key = (decl: Declaration | undefined) => {
    if (decl === undefined) return undefined
    const original = ast().originals.get(decl.getSourceFile().fileName)
    return original === undefined ? undefined : original.fileName + ":" + decl.getStart()
  }
  const deref = (sym: Symbol | undefined, type = false): Symbol | undefined => {
    const { checker } = ast().program
    const visited = new Set<Symbol>()
    while (sym && sym.flags & ts.SymbolFlags.Alias) {
      if (visited.has(sym) || (!type && sym.declarations?.some((d) => ts.isTypeOnlyImportOrExportDeclaration(d)))) return undefined
      visited.add(sym)
      sym = checker.getImmediateAliasedSymbol(sym)
    }
    return sym
  }
  const visible = (name: string, at: TsNode, type = false) =>
    deref(ast().program.checker.resolveName(name, at, (type ? ts.SymbolFlags.Type : ts.SymbolFlags.Value) | ts.SymbolFlags.Namespace | ts.SymbolFlags.Alias, false), type)
  const exported = (sym: Symbol | undefined, name: string, type = false): Symbol | undefined => {
    if (!sym || !(sym.flags & ts.SymbolFlags.Module)) return undefined
    return deref(
      ast()
        .program.checker.getExportsOfModule(sym)
        .find((s) => s.getName() === name),
      type
    )
  }
  const value = (sym: Symbol | undefined) => {
    let decl = sym?.valueDeclaration
    const seen = new Set<Declaration>()
    while (decl && ts.isVariableDeclaration(decl) && decl.initializer) {
      if (seen.has(decl) || !ts.isVariableDeclarationList(decl.parent) || !(decl.parent.flags & ts.NodeFlags.Const)) return undefined
      seen.add(decl)
      const init = unwrapExpr(ts, decl.initializer)
      if (!ts.isIdentifier(init) && !ts.isPropertyAccessExpression(init)) break
      const binding = ast().program.checker.getSymbolAtLocation(ts.isIdentifier(init) ? init : init.name)
      const next = deref(binding)?.valueDeclaration
      if (!next || (!ts.isVariableDeclaration(next) && !ts.isFunctionDeclaration(next))) break
      decl = next
    }
    return key(decl)
  }
  const expression = (expr: TsExpression): string | undefined => {
    const e = unwrapExpr(ts, expr)
    if (ts.isElementAccessExpression(e) && ts.isIdentifier(e.expression) && ts.isStringLiteral(e.argumentExpression)) {
      const root = ast().nodes.get(e.getSourceFile().fileName)?.get(e.expression.getStart())
      return root ? value(exported(deref(ast().program.checker.getSymbolAtLocation(root)), e.argumentExpression.text)) : undefined
    }
    const id = ts.isPropertyAccessExpression(e) ? e.name : e
    if (!ts.isIdentifier(id)) return undefined
    const node = ast().nodes.get(id.getSourceFile().fileName)?.get(id.getStart())
    return node ? value(deref(ast().program.checker.getSymbolAtLocation(node))) : undefined
  }
  const contract = (scope: TsNode, name: string, member?: string) => {
    const at = site(scope)
    if (!at) return undefined
    const sym = visible(name, at)
    return value(member === undefined ? sym : exported(sym, member))
  }
  const enumDeclaration = (sym: Symbol | undefined): string | undefined => {
    if (sym?.declarations?.length !== 1) return undefined
    const d = sym.declarations[0]!
    return ts.isEnumDeclaration(d) && ts.isSourceFile(d.parent) ? key(d) : undefined
  }
  const memberRead = (node: TsExpression): { readonly owner: TsExpression; readonly member: string } | undefined => {
    if (ts.isPropertyAccessExpression(node)) return { owner: node.expression, member: node.name.text }
    if (ts.isElementAccessExpression(node) && ts.isStringLiteralLike(node.argumentExpression)) return { owner: node.expression, member: node.argumentExpression.text }
    return undefined
  }
  const valueSymbol = (expr: TsExpression): Symbol | undefined => {
    const node = unwrapExpr(ts, expr)
    const read = memberRead(node)
    if (read) return exported(valueSymbol(read.owner), read.member)
    if (!ts.isIdentifier(node)) return undefined
    const copied = ast().nodes.get(node.getSourceFile().fileName)?.get(node.getStart())
    return copied && deref(ast().program.checker.getSymbolAtLocation(copied))
  }
  const enumObject = (expr: TsExpression): string | undefined => enumDeclaration(valueSymbol(expr))
  const enumMember = (expr: TsExpression): EnumMemberSite | undefined => {
    const read = memberRead(unwrapExpr(ts, expr))
    const declaration = read && enumObject(read.owner)
    return declaration ? { declaration, member: read.member } : undefined
  }
  const enumContract = (scope: TsNode, name: string, member: string): EnumMemberSite | undefined => {
    const at = site(scope)
    const declaration = at && enumDeclaration(visible(name, at))
    return declaration ? { declaration, member } : undefined
  }
  const typeSite = (sf: TsSourceFile, scope?: TsNode): TsNode | undefined => {
    const copy = source(sf)
    if (copy === undefined) return undefined
    let at: TsNode = copy
    if (scope && scope.getSourceFile() === sf) {
      const pos = scope.getStart(sf)
      const id = ast().nodes.get(sf.fileName)?.get(pos)
      if (id) at = id
      else {
        while (at.end > pos) {
          const child: TsNode | undefined = ts.forEachChild(at, (n) => (n.pos <= pos && n.end > pos ? n : undefined))
          if (!child) break
          at = child
        }
      }
    }
    return at
  }
  const typeDeclaration = (sf: TsSourceFile, raw: string, scope?: TsNode): string | undefined => {
    const at = typeSite(sf, scope)
    if (!at) return undefined
    const [head, ...path] = raw.split(".")
    let sym = visible(head!, at, true)
    for (const part of path) sym = exported(sym, part, true)
    return key(sym?.declarations?.find((d) => ts.isTypeAliasDeclaration(d) || ts.isInterfaceDeclaration(d) || ts.isEnumDeclaration(d)))
  }
  const typeImport = (sf: TsSourceFile, raw: string, scope?: TsNode): { packageName: string; exportName: string } | undefined => {
    const at = typeSite(sf, scope)
    if (!at || raw.includes(".")) return undefined
    const { checker } = ast().program
    const sym = checker.resolveName(raw, at, ts.SymbolFlags.Type | ts.SymbolFlags.Alias, false)
    if (sym?.declarations?.length !== 1) return undefined
    const d = sym.declarations[0]!
    if (!ts.isImportSpecifier(d)) return undefined
    const imported = d.parent.parent.parent
    if (!ts.isStringLiteral(imported.moduleSpecifier)) return undefined
    return { packageName: imported.moduleSpecifier.text, exportName: (d.propertyName ?? d.name).text }
  }
  const declaredBrand = (node: TsNode): string | undefined => {
    if (!ts.isIdentifier(node)) return undefined
    const original = ast().nodes.get(node.getSourceFile().fileName)?.get(node.getStart())
    const declaration = original && deref(ast().program.checker.getSymbolAtLocation(original))?.valueDeclaration
    if (!declaration || !ts.isVariableDeclaration(declaration) || declaration.initializer || !declaration.type) return undefined
    if (!ts.isTypeOperatorNode(declaration.type) || declaration.type.operator !== ts.SyntaxKind.UniqueKeyword || declaration.type.type.kind !== ts.SyntaxKind.SymbolKeyword)
      return undefined
    const list = declaration.parent
    if (!ts.isVariableDeclarationList(list) || !(list.flags & ts.NodeFlags.Const) || !ts.isVariableStatement(list.parent)) return undefined
    return list.parent.modifiers?.some((modifier) => modifier.kind === ts.SyntaxKind.DeclareKeyword) ? key(declaration) : undefined
  }
  const scalar = (type: Type, preferReal: boolean): IrType => {
    const flag = ts.TypeFlags
    const all = (f: number) => (type.isUnion() ? type.types : [type]).every((t) => !!(t.flags & f))
    if (all(flag.Number | flag.NumberLiteral)) return preferReal ? PRIM_REAL : PRIM_INT
    if (all(flag.Boolean | flag.BooleanLiteral)) return PRIM_BOOL
    if (all(flag.BigInt | flag.BigIntLiteral)) return PRIM_BIGINT
    if (all(flag.String | flag.StringLiteral | flag.TemplateLiteral)) return PRIM_STRING
    return UNKNOWN_TYPE
  }
  const returnType = (fn: FnNode, preferReal: boolean): IrType => {
    const copy = site(fn)
    if (!copy || !ts.isFunctionLike(copy)) return UNKNOWN_TYPE
    const { checker } = ast().program
    const sig = checker.getSignatureFromDeclaration(copy)
    return sig ? scalar(checker.getReturnTypeOfSignature(sig), preferReal) : UNKNOWN_TYPE
  }
  const opaqueBigInt = (node: import("typescript").TypeAliasDeclaration) => hasOpaqueBigIntCarrier(ts, node, ast())
  return { opaqueBigInt, expression, contract, enumObject, enumMember, enumContract, typeDeclaration, typeImport, declaredBrand, returnType }
}

import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow/program"
import { isExportLiteral } from "./commonjs-exports"
import type { FnNode } from "./lower-stmt-decls"
import { PRIM_BIGINT, PRIM_BOOL, PRIM_INT, PRIM_REAL, PRIM_STRING, UNKNOWN_TYPE } from "./lower-types"
import { hasOpaqueBigIntCarrier } from "./opaque-bigint"
import type { IrType } from "./types"

type Symbol = import("../../lang/ts").Symbol
type Declaration = import("../../lang/ts").Declaration
type Type = import("../../lang/ts").Type
export type EnumMemberSite = { readonly declaration: string; readonly member: string }
export interface CheckerIndex {
  readonly program: DataflowProgram
  readonly nodes: ReadonlyMap<string, ReadonlyMap<number, TsNode>>
  readonly originals: ReadonlyMap<string, TsSourceFile>
}

export const declarationKey = (node: TsNode): string => node.getSourceFile().fileName + ":" + node.getStart()

/** Every lookup is made in the same checker as the intrinsic lookup. Use the
 * declaration site, never the local spelling, as the cross-module identity. */
export const createModuleSymbols = (ts: TsModule, ast: () => CheckerIndex | Promise<CheckerIndex>) => {
  const site = async (scope: TsNode) => (await ast()).nodes.get(scope.getSourceFile().fileName)?.get(-1 - scope.getStart())
  const source = async (sf: TsSourceFile) => (await ast()).program.getSourceFile(sf.fileName)
  const key = async (decl: Declaration | undefined) => {
    if (decl === undefined) return undefined
    const original = (await ast()).originals.get(decl.getSourceFile().fileName)
    return original === undefined ? undefined : original.fileName + ":" + decl.getStart()
  }
  const deref = async (sym: Symbol | undefined, type = false): Promise<Symbol | undefined> => {
    const { checker } = (await ast()).program
    const visited = new Set<Symbol>()
    while (sym && sym.flags & ts.SymbolFlags.Alias) {
      if (visited.has(sym) || (!type && sym.declarations?.some((d) => ts.isTypeOnlyImportOrExportDeclaration(d)))) return undefined
      // A `require` result in a `let` or `var` binding can change.
      const binding = sym.declarations?.[0]
      if (binding && (ts.isVariableDeclaration(binding) || ts.isBindingElement(binding)) && !(ts.getCombinedNodeFlags(binding) & ts.NodeFlags.Const)) return undefined
      visited.add(sym)
      sym = await checker.getImmediateAliasedSymbol(sym)
    }
    return sym
  }
  const visible = async (name: string, at: TsNode, type = false) =>
    await deref(
      await (await ast()).program.checker.resolveName(name, at, (type ? ts.SymbolFlags.Type : ts.SymbolFlags.Value) | ts.SymbolFlags.Namespace | ts.SymbolFlags.Alias, false),
      type
    )
  const exported = async (sym: Symbol | undefined, name: string, type = false): Promise<Symbol | undefined> => {
    if (!sym || !(sym.flags & ts.SymbolFlags.Module)) return undefined
    return await deref(
      (await (await ast()).program.checker.getExportsOfModule(sym)).find((s) => s.getName() === name),
      type
    )
  }
  const value = async (sym: Symbol | undefined) => {
    let decl = sym?.valueDeclaration
    if (decl && (ts.isShorthandPropertyAssignment(decl) || ts.isPropertyAssignment(decl)) && isExportLiteral(ts, decl.parent)) {
      const { checker } = (await ast()).program
      const local = ts.isShorthandPropertyAssignment(decl)
        ? await checker.getShorthandAssignmentValueSymbol(decl)
        : ts.isIdentifier(decl.initializer)
          ? await checker.getSymbolAtLocation(decl.initializer)
          : undefined
      decl = (await deref(local))?.valueDeclaration
    }
    const seen = new Set<Declaration>()
    while (decl && ts.isVariableDeclaration(decl) && decl.initializer) {
      if (seen.has(decl) || !ts.isVariableDeclarationList(decl.parent) || !(decl.parent.flags & ts.NodeFlags.Const)) return undefined
      seen.add(decl)
      const init = unwrapExpr(ts, decl.initializer)
      if (!ts.isIdentifier(init) && !ts.isPropertyAccessExpression(init)) break
      const binding = await (await ast()).program.checker.getSymbolAtLocation(ts.isIdentifier(init) ? init : init.name)
      const next = (await deref(binding))?.valueDeclaration
      if (!next || (!ts.isVariableDeclaration(next) && !ts.isFunctionDeclaration(next))) break
      decl = next
    }
    return await key(decl)
  }
  const expression = async (expr: TsExpression): Promise<string | undefined> => {
    const e = unwrapExpr(ts, expr)
    if (ts.isElementAccessExpression(e) && ts.isIdentifier(e.expression) && ts.isStringLiteral(e.argumentExpression)) {
      const root = (await ast()).nodes.get(e.getSourceFile().fileName)?.get(e.expression.getStart())
      return root ? await value(await exported(await deref(await (await ast()).program.checker.getSymbolAtLocation(root)), e.argumentExpression.text)) : undefined
    }
    const id = ts.isPropertyAccessExpression(e) ? e.name : e
    if (!ts.isIdentifier(id)) return undefined
    const node = (await ast()).nodes.get(id.getSourceFile().fileName)?.get(id.getStart())
    return node ? await value(await deref(await (await ast()).program.checker.getSymbolAtLocation(node))) : undefined
  }
  const contract = async (scope: TsNode, name: string, member?: string) => {
    const at = await site(scope)
    if (!at) return undefined
    const sym = await visible(name, at)
    return await value(member === undefined ? sym : await exported(sym, member))
  }
  const enumDeclaration = async (sym: Symbol | undefined): Promise<string | undefined> => {
    if (sym?.declarations?.length !== 1) return undefined
    const d = sym.declarations[0]!
    return ts.isEnumDeclaration(d) && ts.isSourceFile(d.parent) ? await key(d) : undefined
  }
  const memberRead = (node: TsExpression): { readonly owner: TsExpression; readonly member: string } | undefined => {
    if (ts.isPropertyAccessExpression(node)) return { owner: node.expression, member: node.name.text }
    if (ts.isElementAccessExpression(node) && ts.isStringLiteralLike(node.argumentExpression)) return { owner: node.expression, member: node.argumentExpression.text }
    return undefined
  }
  const valueSymbol = async (expr: TsExpression): Promise<Symbol | undefined> => {
    const node = unwrapExpr(ts, expr)
    const read = memberRead(node)
    if (read) return await exported(await valueSymbol(read.owner), read.member)
    if (!ts.isIdentifier(node)) return undefined
    const copied = (await ast()).nodes.get(node.getSourceFile().fileName)?.get(node.getStart())
    return copied && (await deref(await (await ast()).program.checker.getSymbolAtLocation(copied)))
  }
  const enumObject = async (expr: TsExpression): Promise<string | undefined> => await enumDeclaration(await valueSymbol(expr))
  const enumMember = async (expr: TsExpression): Promise<EnumMemberSite | undefined> => {
    const read = memberRead(unwrapExpr(ts, expr))
    const declaration = read && (await enumObject(read.owner))
    return declaration ? { declaration, member: read.member } : undefined
  }
  const enumContract = async (scope: TsNode, name: string, member: string): Promise<EnumMemberSite | undefined> => {
    const at = await site(scope)
    const declaration = at && (await enumDeclaration(await visible(name, at)))
    return declaration ? { declaration, member } : undefined
  }
  const typeSite = async (sf: TsSourceFile, scope?: TsNode): Promise<TsNode | undefined> => {
    const copy = await source(sf)
    if (copy === undefined) return undefined
    let at: TsNode = copy
    if (scope && scope.getSourceFile() === sf) {
      const pos = scope.getStart(sf)
      const id = (await ast()).nodes.get(sf.fileName)?.get(pos)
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
  const typeDeclaration = async (sf: TsSourceFile, raw: string, scope?: TsNode): Promise<string | undefined> => {
    const at = await typeSite(sf, scope)
    if (!at) return undefined
    const [head, ...path] = raw.split(".")
    let sym = await visible(head!, at, true)
    for (const part of path) sym = await exported(sym, part, true)
    return await key(sym?.declarations?.find((d) => ts.isTypeAliasDeclaration(d) || ts.isInterfaceDeclaration(d) || ts.isEnumDeclaration(d)))
  }
  const typeImport = async (sf: TsSourceFile, raw: string, scope?: TsNode): Promise<{ packageName: string; exportName: string } | undefined> => {
    const at = await typeSite(sf, scope)
    if (!at || raw.includes(".")) return undefined
    const { checker } = (await ast()).program
    const sym = await checker.resolveName(raw, at, ts.SymbolFlags.Type | ts.SymbolFlags.Alias, false)
    if (sym?.declarations?.length !== 1) return undefined
    const d = sym.declarations[0]!
    if (!ts.isImportSpecifier(d)) return undefined
    const imported = d.parent.parent.parent
    if (!ts.isStringLiteral(imported.moduleSpecifier)) return undefined
    return { packageName: imported.moduleSpecifier.text, exportName: (d.propertyName ?? d.name).text }
  }
  const declaredBrand = async (node: TsNode): Promise<string | undefined> => {
    if (!ts.isIdentifier(node)) return undefined
    const original = (await ast()).nodes.get(node.getSourceFile().fileName)?.get(node.getStart())
    const declaration = original && (await deref(await (await ast()).program.checker.getSymbolAtLocation(original)))?.valueDeclaration
    if (!declaration || !ts.isVariableDeclaration(declaration) || declaration.initializer || !declaration.type) return undefined
    if (!ts.isTypeOperatorNode(declaration.type) || declaration.type.operator !== ts.SyntaxKind.UniqueKeyword || declaration.type.type.kind !== ts.SyntaxKind.SymbolKeyword)
      return undefined
    const list = declaration.parent
    if (!ts.isVariableDeclarationList(list) || !(list.flags & ts.NodeFlags.Const) || !ts.isVariableStatement(list.parent)) return undefined
    return list.parent.modifiers?.some((modifier) => modifier.kind === ts.SyntaxKind.DeclareKeyword) ? await key(declaration) : undefined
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
  const returnType = async (fn: FnNode, preferReal: boolean): Promise<IrType> => {
    const copy = await site(fn)
    if (!copy || !ts.isFunctionLike(copy) || ts.isJSDocSignature(copy)) return UNKNOWN_TYPE
    const { checker } = (await ast()).program
    const sig = await checker.getSignatureFromDeclaration(copy)
    return sig ? scalar(await checker.getReturnTypeOfSignature(sig), preferReal) : UNKNOWN_TYPE
  }
  /** Scalar type of a parameter that has no annotation of its own, such as one under a JSDoc `@type`. */
  const parameterType = async (p: import("../../lang/ts").ParameterDeclaration, preferReal: boolean): Promise<IrType> => {
    const copy = (await ast()).nodes.get(p.getSourceFile().fileName)?.get(p.name.getStart())
    return copy ? scalar(await (await ast()).program.checker.getTypeAtLocation(copy), preferReal) : UNKNOWN_TYPE
  }
  const opaqueBigInt = async (node: import("../../lang/ts").TypeAliasDeclaration) => await hasOpaqueBigIntCarrier(ts, node, await ast())
  return { opaqueBigInt, expression, contract, enumObject, enumMember, enumContract, typeDeclaration, typeImport, declaredBrand, returnType, parameterType }
}

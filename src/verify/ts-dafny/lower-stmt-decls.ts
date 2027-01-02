// Variable declaration lowering and block-level context tracking helpers for Dafny IR lowering.
import { flatMapAsync, forEachAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { ParsedContracts } from "./contracts"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { modelTypeRefinements } from "./lower-type-refinements"
import { instDecl } from "./lower-type-shapes"
import { dafnySafeName } from "./lower-stmt-helpers"
import { irTypeToClass, lowerTypeNode, resolveTypeAlias, type TypeEnv } from "./lower-types"
import { isUtf16Number } from "./lower-utf16"
import type { ContractDirective, IrExpr, IrStmt, IrType } from "./types"
import { UTF16_NUMBER } from "./utf16-model"

export type FnNode = import("../../lang/ts").FunctionDeclaration | import("../../lang/ts").ArrowFunction | import("../../lang/ts").FunctionExpression

export type VarTypeClass = "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown"

export { modelTypeRefinements } from "./lower-type-refinements"

export const resolveRecordFieldType = (ownerType: IrType, fieldName: string, env: TypeEnv): IrType | undefined => {
  const decl = instDecl(ownerType, env.decls)
  return decl?.kind === "record" ? decl.fields.find((f) => f.name === fieldName)?.type : undefined
}

/** Lower an object-binding element initializer, guarding optional fields with `.Some?` when a default exists. */
export const lowerObjectBindingInit = (
  rawAccess: IrExpr,
  fieldType: IrType | undefined,
  defaultExpr: IrExpr | undefined,
  ctx: ExprLowerCtx
): { readonly expr: IrExpr; readonly type: IrType | undefined } => {
  const option = resolveTypeAlias(fieldType ?? { kind: "unknown" }, ctx.typeDecls, true)
  if (defaultExpr !== undefined && option.kind === "option" && option.absence !== "null") {
    ctx.usePrelude("Option")
    const mayBeNull = option.absence === "both"
    return {
      expr: {
        kind: "ternary",
        cond: { kind: "isVariant", target: rawAccess, ctorName: mayBeNull ? "None" : "Some" },
        thenExpr: mayBeNull ? defaultExpr : { kind: "field", target: rawAccess, field: "value", unwrapOption: true },
        elseExpr: mayBeNull ? rawAccess : defaultExpr,
      },
      type: mayBeNull ? { ...option, absence: "null" } : option.inner,
    }
  }
  return { expr: rawAccess, type: fieldType }
}

/** Derive the input refinements from the same types used to lower the body. */
export const collectLiteralUnionRequires = async (params: readonly import("./types").IrParam[], env: TypeEnv, fresh: (prefix: string) => string): Promise<IrExpr[]> =>
  await flatMapAsync(params, async (param) => await modelTypeRefinements({ kind: "var", name: param.name }, param.type, env, fresh, new Set(), true))

/** Advance block expression context with local renamings and inferred types from a variable statement. */
export const updateBlockVarCtx = async (
  ts: TsModule,
  stmt: import("../../lang/ts").VariableStatement,
  lowered: readonly IrStmt[],
  curCtx: ExprLowerCtx,
  env: TypeEnv
): Promise<ExprLowerCtx> => {
  let nextMap: Map<string, string> | undefined
  let nextIrTypes: Map<string, IrType> | undefined
  let nextVarTypes: Map<string, VarTypeClass> | undefined
  const recordType = (safe: string, t: IrType): void => {
    if (t.kind === "unknown") return
    nextIrTypes = nextIrTypes ?? new Map(curCtx.irVarTypes)
    nextIrTypes.set(safe, t)
    nextVarTypes = nextVarTypes ?? new Map(curCtx.varTypes)
    nextVarTypes.set(safe, irTypeToClass(t))
  }
  const varDecls = lowered.filter((ls): ls is Extract<IrStmt, { kind: "varDecl" }> => ls.kind === "varDecl" && !ls.name.startsWith("sp_"))
  let vdIdx = 0
  for (const d of stmt.declarationList.declarations) {
    if (await curCtx.isIntrinsicAliasDeclaration?.(d)) continue
    if (ts.isIdentifier(d.name)) {
      const loweredDecl = varDecls[vdIdx++]
      const safe = loweredDecl?.name ?? dafnySafeName(d.name.text)
      if (safe !== d.name.text) {
        nextMap = nextMap ?? new Map(curCtx.localNameMap)
        nextMap.set(d.name.text, safe)
      }
      if (loweredDecl?.type !== undefined) recordType(safe, loweredDecl.type)
      else if (d.type !== undefined) recordType(safe, await lowerTypeNode(ts, d.type, env, curCtx.realMode))
      else if (loweredDecl?.init !== undefined) recordType(safe, inferExprType(loweredDecl.init, curCtx))
    } else if (ts.isObjectBindingPattern(d.name)) {
      for (const el of d.name.elements) {
        if (!ts.isIdentifier(el.name!)) continue
        const loweredDecl = varDecls[vdIdx++]
        const safe = loweredDecl?.name ?? dafnySafeName(el.name!.text)
        if (safe !== el.name!.text) {
          nextMap = nextMap ?? new Map(curCtx.localNameMap)
          nextMap.set(el.name!.text, safe)
        }
        const prop = el.propertyName && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name!.text
        const tmpDecl = lowered.find((ls) => ls.kind === "varDecl" && ls.name.startsWith("sp_"))
        if (loweredDecl?.type !== undefined) recordType(safe, loweredDecl.type)
        else if (tmpDecl?.kind === "varDecl" && tmpDecl.init !== undefined) {
          recordType(safe, inferExprType({ kind: "field", target: tmpDecl.init, field: prop }, curCtx))
        }
      }
    } else if (ts.isArrayBindingPattern(d.name)) {
      for (const el of d.name.elements) {
        if (ts.isBindingElement(el) && ts.isIdentifier(el.name!)) {
          const loweredDecl = varDecls[vdIdx++]
          const safe = loweredDecl?.name ?? dafnySafeName(el.name!.text)
          if (loweredDecl?.init !== undefined) recordType(safe, inferExprType(loweredDecl.init, curCtx))
          if (safe !== el.name!.text) {
            nextMap = nextMap ?? new Map(curCtx.localNameMap)
            nextMap.set(el.name!.text, safe)
          }
        }
      }
    }
  }
  if (nextMap === undefined && nextIrTypes === undefined && nextVarTypes === undefined) return curCtx
  return {
    ...curCtx,
    ...(nextMap !== undefined ? { localNameMap: nextMap } : {}),
    ...(nextIrTypes !== undefined ? { irVarTypes: nextIrTypes } : {}),
    ...(nextVarTypes !== undefined ? { varTypes: nextVarTypes } : {}),
  }
}

const lowerLiteralObjectBinding = async (
  pattern: import("../../lang/ts").ObjectBindingPattern,
  literal: import("../../lang/ts").ObjectLiteralExpression,
  ctx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  allocate: (name: string) => string,
  mutable: boolean,
  lowerExpr: (expr: import("../../lang/ts").Expression, ctx: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<readonly IrStmt[] | undefined> => {
  const { ts } = ctx
  const propertyText = (node: import("../../lang/ts").BindingName | import("../../lang/ts").PropertyName): string | undefined =>
    ts.isIdentifier(node) || ts.isStringLiteral(node) || ts.isNumericLiteral(node) ? node.text : undefined
  const keys = new Set<string>()
  for (const p of literal.properties) {
    if (!ts.isPropertyAssignment(p) && !ts.isShorthandPropertyAssignment(p)) return undefined
    const key = propertyText(p.name)
    if (key === undefined || key === "__proto__") return undefined
    keys.add(key)
  }
  if (
    pattern.elements.some(
      (el) => !ts.isIdentifier(el.name!) || el.dotDotDotToken !== undefined || el.initializer !== undefined || !keys.has(propertyText(el.propertyName ?? el.name!) ?? "")
    )
  ) {
    return undefined
  }
  const out: IrStmt[] = []
  const values = new Map<string, { readonly name: string; readonly type: IrType }>()
  for (const p of literal.properties) {
    if (!ts.isPropertyAssignment(p) && !ts.isShorthandPropertyAssignment(p)) return undefined
    const init = await lowerExpr(ts.isPropertyAssignment(p) ? p.initializer : p.name, ctx)
    const type = inferExprType(init, ctx)
    const name = tempGen()
    out.push({ kind: "varDecl", name, init, mutable: false })
    values.set(propertyText(p.name)!, { name, type })
  }
  for (const bound of pattern.elements) {
    const value = values.get(propertyText(bound.propertyName ?? bound.name!)!)!
    out.push({
      kind: "varDecl",
      name: allocate((bound.name! as import("../../lang/ts").Identifier).text),
      init: { kind: "var", name: value.name },
      mutable,
      ...(value.type.kind !== "unknown" ? { type: value.type } : {}),
    })
  }
  return out
}

/** Lower a `var`/`let`/`const` statement including object and array destructuring patterns. */
export const lowerVariableStatement = async (
  stmt: import("../../lang/ts").VariableStatement,
  ts: TsModule,
  exprCtx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  env: TypeEnv,
  lowerExpr: (expr: import("../../lang/ts").Expression, ctx: ExprLowerCtx) => import("./types").IrExpr | Promise<import("./types").IrExpr>
): Promise<IrStmt[]> => {
  const mutable = (stmt.declarationList.flags & ts.NodeFlags.Const) === 0
  const out: IrStmt[] = []
  const alloc = (raw: string): string => (exprCtx.allocLocal ? exprCtx.allocLocal(raw) : dafnySafeName(raw))
  for (const d of stmt.declarationList.declarations) {
    if (await exprCtx.isIntrinsicAliasDeclaration?.(d)) continue
    if (ts.isIdentifier(d.name)) {
      const declared = d.type !== undefined ? await lowerTypeNode(ts, d.type, env, exprCtx.realMode) : undefined
      const hint = (await exprCtx.variableTypeHint?.(d, declared)) ?? declared
      const type = hint === undefined ? undefined : resolveTypeAlias(hint, env.decls, true)
      const initCtx = { ...exprCtx, expectedType: type }
      const init = d.initializer !== undefined ? await lowerExpr(d.initializer, initCtx) : undefined
      const modeledType = d.type?.kind === ts.SyntaxKind.NumberKeyword && init !== undefined && isUtf16Number(init, initCtx) ? UTF16_NUMBER : type
      const name = alloc(d.name.text)
      out.push({ kind: "varDecl", name, ...(modeledType !== undefined ? { type: modeledType } : {}), ...(init !== undefined ? { init } : {}), mutable })
      if (init !== undefined && modeledType !== undefined) {
        const target: IrExpr = { kind: "var", name }
        out.push(...(await modelTypeRefinements(target, modeledType, env, tempGen)).map((expr): IrStmt => ({ kind: "assert", expr })))
      }
    } else if (ts.isObjectBindingPattern(d.name) && d.initializer !== undefined) {
      const initializer = unwrapExpr(ts, d.initializer)
      const literal = ts.isObjectLiteralExpression(initializer) ? await lowerLiteralObjectBinding(d.name, initializer, exprCtx, tempGen, alloc, mutable, lowerExpr) : undefined
      if (literal !== undefined) {
        out.push(...literal)
        continue
      }
      const base = await lowerExpr(d.initializer, exprCtx)
      const baseType = inferExprType(base, exprCtx)
      const tmp = tempGen()
      out.push({ kind: "varDecl", name: tmp, init: base, mutable: false })
      for (const el of d.name.elements) {
        if (ts.isIdentifier(el.name!)) {
          const prop = el.propertyName && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name!.text
          const rawAccess: IrExpr = { kind: "field", target: { kind: "var", name: tmp }, field: prop }
          const fieldType = resolveRecordFieldType(baseType, prop, env)
          const defaultExpr = el.initializer !== undefined ? await lowerExpr(el.initializer, exprCtx) : undefined
          const { expr: initExpr } = lowerObjectBindingInit(rawAccess, fieldType, defaultExpr, exprCtx)
          out.push({ kind: "varDecl", name: alloc(el.name!.text), init: initExpr, mutable })
        }
      }
    } else if (ts.isArrayBindingPattern(d.name) && d.initializer !== undefined) {
      const initializer = unwrapExpr(ts, d.initializer)
      if (
        ts.isArrayLiteralExpression(initializer) &&
        initializer.elements.every(ts.isIdentifier) &&
        d.name.elements.every(
          (el, index) =>
            ts.isOmittedExpression(el) || (ts.isIdentifier(el.name!) && el.initializer === undefined && el.dotDotDotToken === undefined && index < initializer.elements.length)
        )
      ) {
        await forEachAsync(d.name.elements, async (el, index) => {
          if (ts.isBindingElement(el) && ts.isIdentifier(el.name!)) {
            out.push({ kind: "varDecl", name: alloc(el.name!.text), init: await lowerExpr(initializer.elements[index]!, exprCtx), mutable })
          }
        })
        continue
      }
      const base = await lowerExpr(d.initializer, exprCtx)
      const baseType = resolveTypeAlias(inferExprType(base, exprCtx), exprCtx.typeDecls)
      const isTuple = baseType.kind === "tuple" && baseType.elems.length > 0
      const tmp = tempGen()
      out.push({ kind: "varDecl", name: tmp, init: base, mutable: false })
      d.name.elements.forEach((el, idx) => {
        if (ts.isBindingElement(el) && ts.isIdentifier(el.name!)) {
          out.push({
            kind: "varDecl",
            name: alloc(el.name!.text),
            init: isTuple
              ? { kind: "tupleItem", target: { kind: "var", name: tmp }, position: idx, type: baseType.elems[idx] ?? { kind: "unknown" } }
              : { kind: "index", target: { kind: "var", name: tmp }, index: { kind: "int", value: idx } },
            mutable,
          })
        }
      })
    }
  }
  return out
}

/** Collect top-level function declarations and function-valued variable initializers with their contract directives. */
export const collectFnEntries = (
  ts: TsModule,
  sf: TsSourceFile,
  parsed: ParsedContracts
): readonly { readonly name: string; readonly fn: FnNode; readonly leadNode: TsNode; readonly directives: readonly ContractDirective[] }[] => {
  const entries: { name: string; fn: FnNode; leadNode: TsNode; directives: ContractDirective[] }[] = []
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined && stmt.body !== undefined) {
      const directives = [...parsed.forNodeLeading(stmt), ...parsed.forBlockStart(stmt.body)]
      entries.push({ name: stmt.name.text, fn: stmt, leadNode: stmt, directives })
    } else if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const init = unwrapExpr(ts, d.initializer)
        if (!ts.isArrowFunction(init) && !ts.isFunctionExpression(init)) continue
        const bodyDirectives = ts.isBlock(init.body) ? parsed.forBlockStart(init.body) : []
        const directives = [...parsed.forNodeLeading(stmt), ...bodyDirectives]
        entries.push({ name: d.name.text, fn: init, leadNode: stmt, directives })
      }
    }
  }
  return entries
}

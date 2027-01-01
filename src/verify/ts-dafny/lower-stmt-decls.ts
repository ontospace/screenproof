// Variable declaration lowering and block-level context tracking helpers for Dafny IR lowering.
import { unwrapExpr, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { ParsedContracts } from "./contracts"
import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { dafnySafeName } from "./lower-stmt-helpers"
import { irTypeToClass, lowerTypeNode, type TypeEnv } from "./lower-types"
import type { ContractDirective, IrStmt, IrType } from "./types"

export type FnNode = import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression

export type VarTypeClass = "int" | "real" | "bool" | "string" | "seq" | "set" | "map" | "unknown"

/** Advance block expression context with local renamings and inferred types from a variable statement. */
export const updateBlockVarCtx = (ts: TsModule, stmt: import("typescript").VariableStatement, lowered: readonly IrStmt[], curCtx: ExprLowerCtx, env: TypeEnv): ExprLowerCtx => {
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
    if (ts.isIdentifier(d.name)) {
      const loweredDecl = varDecls[vdIdx++]
      const safe = loweredDecl?.name ?? dafnySafeName(d.name.text)
      if (safe !== d.name.text) {
        nextMap = nextMap ?? new Map(curCtx.localNameMap)
        nextMap.set(d.name.text, safe)
      }
      if (d.type !== undefined) recordType(safe, lowerTypeNode(ts, d.type, env, curCtx.realMode))
      else if (loweredDecl?.init !== undefined) recordType(safe, inferExprType(loweredDecl.init, curCtx))
    } else if (ts.isObjectBindingPattern(d.name)) {
      for (const el of d.name.elements) {
        if (!ts.isIdentifier(el.name)) continue
        const loweredDecl = varDecls[vdIdx++]
        const safe = loweredDecl?.name ?? dafnySafeName(el.name.text)
        if (safe !== el.name.text) {
          nextMap = nextMap ?? new Map(curCtx.localNameMap)
          nextMap.set(el.name.text, safe)
        }
        const prop = el.propertyName && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name.text
        const tmpDecl = lowered.find((ls) => ls.kind === "varDecl" && ls.name.startsWith("sp_"))
        if (tmpDecl?.kind === "varDecl" && tmpDecl.init !== undefined) {
          recordType(safe, inferExprType({ kind: "field", target: tmpDecl.init, field: prop }, curCtx))
        }
      }
    } else if (ts.isArrayBindingPattern(d.name)) {
      for (const el of d.name.elements) {
        if (ts.isBindingElement(el) && ts.isIdentifier(el.name)) {
          const loweredDecl = varDecls[vdIdx++]
          const safe = loweredDecl?.name ?? dafnySafeName(el.name.text)
          if (safe !== el.name.text) {
            nextMap = nextMap ?? new Map(curCtx.localNameMap)
            nextMap.set(el.name.text, safe)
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

/** Lower a `var`/`let`/`const` statement including object and array destructuring patterns. */
export const lowerVariableStatement = (
  stmt: import("typescript").VariableStatement,
  ts: TsModule,
  exprCtx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  env: TypeEnv,
  lowerExpr: (expr: import("typescript").Expression, ctx: ExprLowerCtx) => import("./types").IrExpr
): IrStmt[] => {
  const mutable = (stmt.declarationList.flags & ts.NodeFlags.Const) === 0
  const out: IrStmt[] = []
  const alloc = (raw: string): string => (exprCtx.allocLocal ? exprCtx.allocLocal(raw) : dafnySafeName(raw))
  for (const d of stmt.declarationList.declarations) {
    if (ts.isIdentifier(d.name)) {
      const type = d.type !== undefined ? lowerTypeNode(ts, d.type, env, exprCtx.realMode) : undefined
      const initCtx = type !== undefined ? { ...exprCtx, expectedType: type } : exprCtx
      const init = d.initializer !== undefined ? lowerExpr(d.initializer, initCtx) : undefined
      out.push({ kind: "varDecl", name: alloc(d.name.text), ...(type !== undefined ? { type } : {}), ...(init !== undefined ? { init } : {}), mutable })
    } else if (ts.isObjectBindingPattern(d.name) && d.initializer !== undefined) {
      const base = lowerExpr(d.initializer, exprCtx)
      const tmp = tempGen()
      out.push({ kind: "varDecl", name: tmp, init: base, mutable: false })
      for (const el of d.name.elements) {
        if (ts.isIdentifier(el.name)) {
          const prop = el.propertyName && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name.text
          out.push({ kind: "varDecl", name: alloc(el.name.text), init: { kind: "field", target: { kind: "var", name: tmp }, field: prop }, mutable })
        }
      }
    } else if (ts.isArrayBindingPattern(d.name) && d.initializer !== undefined) {
      const base = lowerExpr(d.initializer, exprCtx)
      const tmp = tempGen()
      out.push({ kind: "varDecl", name: tmp, init: base, mutable: false })
      d.name.elements.forEach((el, idx) => {
        if (ts.isBindingElement(el) && ts.isIdentifier(el.name)) {
          out.push({
            kind: "varDecl",
            name: alloc(el.name.text),
            init: { kind: "index", target: { kind: "var", name: tmp }, index: { kind: "int", value: idx } },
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

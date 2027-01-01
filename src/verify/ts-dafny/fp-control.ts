// Lower acyclic TypeScript IR paths to a symbolic return expression.
import { substExprDeep } from "./lower-soundness-helpers"
import type { IrExpr, IrStmt } from "./types"

type Env = ReadonlyMap<string, IrExpr>

export const extractPureReturn = (body: readonly IrStmt[]): IrExpr | undefined => {
  let fuel = 1000
  const lower = (stmts: readonly IrStmt[], under: Env): IrExpr | undefined => {
    if (stmts.length === 0 || --fuel < 0) return undefined
    const [first, ...rest] = stmts
    switch (first!.kind) {
      case "varDecl":
        return first!.init === undefined ? undefined : lower(rest, new Map(under).set(first!.name, substExprDeep(first!.init, under)))
      case "assign":
        return first!.index !== undefined || !under.has(first!.target) ? undefined : lower(rest, new Map(under).set(first!.target, substExprDeep(first!.value, under)))
      case "return":
        return first!.value === undefined ? undefined : substExprDeep(first!.value, under)
      case "block":
        // IR local names are unique across lexical scopes.
        return lower([...first!.stmts, ...rest], under)
      case "if": {
        const thenExpr = lower([...first!.thenBranch, ...rest], under)
        const elseExpr = lower([...(first!.elseBranch ?? []), ...rest], under)
        return thenExpr !== undefined && elseExpr !== undefined ? { kind: "ternary", cond: substExprDeep(first!.cond, under), thenExpr, elseExpr } : undefined
      }
      default:
        return undefined
    }
  }
  return lower(body, new Map())
}

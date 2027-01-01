import type { ParsedContracts } from "./contracts"
import { parseContractExpr, type ExprLowerCtx } from "./lower-expr"
import { rewriteContractExpr } from "./lower-expr-guards"
import type { ContractDirective, IrStmt } from "./types"

export const lowerProofStatements = async (dirs: readonly ContractDirective[], parsed: ParsedContracts, ctx: ExprLowerCtx): Promise<IrStmt[]> => {
  const out: IrStmt[] = []
  for (const d of dirs) {
    if (d.kind === "assert") {
      parsed.markRead([d])
      out.push({ kind: "assert", expr: await rewriteContractExpr(await parseContractExpr(d.expr, ctx), ctx) })
    } else if (d.kind === "ghost") {
      parsed.markRead([d])
      // A ghost update can only assign an in-scope ghost. Never splice
      // directive text into the generated verifier program.
      const binding = /^(?:(let|var)\s+)?([A-Za-z][A-Za-z0-9_]*)\s*(?::=|=)\s*(.+?)\s*;?$/.exec(d.expr)
      const name = binding?.[2]
      const declare = binding?.[1] !== undefined
      if (!binding || !name || ctx.varTypes?.has(name) || ctx.localNameMap?.has(name) || (declare ? ctx.ghostBindings?.has(name) : !ctx.ghostBindings?.has(name))) {
        out.push({ kind: "assert", expr: { kind: "raw", code: "__Unlowerable__" } })
        continue
      }
      const expr = await rewriteContractExpr(await parseContractExpr(binding[3]!, ctx), ctx)
      out.push({ kind: "ghost", declare, name, expr })
      if (declare) ctx.ghostBindings?.add(name)
    }
  }
  return out
}

// SMT formatting and variable-tracking helpers for financial bounded model checking.
import type { TrustBoundaryItem } from "../../../receipt"
import type { TsExpression, TsModule } from "../../ast-utils"

export const FINANCIAL_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Server-side pricing and payment processor guarantees",
    reason: "Client-side arithmetic, idempotency key reuse, and algebraic reducer checks run in Z3 QF_LRA/QF_LIA over extracted AST expressions.",
    mitigation: "Recompute authoritative totals server-side in integer cents and enforce database idempotency constraints.",
  },
]

export const escRe = (s: string): string => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")

export const formatReal = (n: number): string => {
  if (!Number.isFinite(n)) return "0.0"
  const abs = Math.abs(n)
  const raw = abs.toString()
  let body = raw
  if (/[eE]/.test(raw)) {
    const exp = Number(raw.split(/[eE]/)[1] ?? "0")
    body =
      exp < 0
        ? abs
            .toFixed(Math.min(20, Math.max(1, -exp + 6)))
            .replace(/(\.\d*?)0+$/, "$1")
            .replace(/\.$/, ".0")
        : `${abs.toFixed(0)}.0`
  } else if (!raw.includes(".")) body = `${raw}.0`
  return n < 0 ? `(- ${body})` : body
}

export interface SmtVars {
  readonly real: Set<string>
  readonly bool: Set<string>
}

export interface LoweredSmt {
  readonly smt: string
  readonly sort: "Real" | "Bool"
}

export const makeSmtVars = (): SmtVars => ({ real: new Set(), bool: new Set() })
export const hasVarConflict = (vars: SmtVars): boolean => [...vars.bool].some((v) => vars.real.has(v))
export const isRetWithExpr = (ts: TsModule, s: import("typescript").Statement): s is import("typescript").ReturnStatement & { readonly expression: TsExpression } =>
  ts.isReturnStatement(s) && s.expression !== undefined

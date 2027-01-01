// Compatibility view for clients that display contract guard structure.
// The verifier consumes the expression IR directly.
import { parseExactGuard } from "./guard-ir"
import { termInput, termTruth, termsIn, type ExactParameter, type ExactTerm } from "./terms"
import { exactWitness, holds } from "./witness"

export interface ExactGuardAnalysis {
  readonly hasAuthGuard: boolean
  readonly authorized?: false
  readonly matchesPending?: boolean
  readonly fromPhases?: readonly string[]
  readonly parseError?: string
}

const booleanFragment = (term: ExactTerm): boolean => {
  if (term.kind === "input") return !term.name.includes(".")
  if (term.kind === "scalar") return typeof term.value === "boolean"
  if (term.kind === "not" || term.kind === "truth") return booleanFragment(term.operand)
  if (term.kind === "logic") return term.operands.every(booleanFragment)
  if (term.kind === "compare") return (term.op === "===" || term.op === "!==") && booleanFragment(term.left) && booleanFragment(term.right)
  return false
}

export const parseGuardAnalysis = (guardText: string | undefined): ExactGuardAnalysis => {
  if (guardText === undefined) return { hasAuthGuard: false }
  const guard = parseExactGuard(guardText)
  if (guard === undefined) return { hasAuthGuard: false, parseError: `Unsupported Exact guard expression "${guardText}".` }
  const names = [...new Set(termsIn(guard))]
  if (!names.includes("authorized")) return { hasAuthGuard: false }
  // This view reports clearly separable Boolean guards only; the kernel checks
  // complete guard expressions and does not rely on this summary.
  if (names.length > 8 || !booleanFragment(guard)) return { hasAuthGuard: false }
  const args: ExactParameter[] = names.map((key) => ({ key, label: key, types: ["boolean"], literals: [false, true] }))
  const authorized = termTruth(termInput("authorized"))
  const granted = exactWitness(args, [guard], (values) => holds(guard, values) && holds(authorized, values))
  const denied = exactWitness(args, [guard], (values) => holds(guard, values) && !holds(authorized, values))
  return granted !== undefined && denied === undefined
    ? { hasAuthGuard: true }
    : denied !== undefined && granted === undefined
      ? { hasAuthGuard: true, authorized: false }
      : { hasAuthGuard: false }
}

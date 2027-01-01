import type { FpEnv, FpExpressions, FpScope } from "./fp-expressions"
import { emitExtremum, fpPredicate } from "./fp-numeric"
import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { FALSE, TRUE, isFpScalar, numberLiteral, type FpBool, type FpNum, type FpTerms } from "./fp-terms"
import type { ContractDirective, IrExpr, IrStmt } from "./types"

type Loop = Extract<IrStmt, { kind: "while" }>
export type FpObligationKind = "unsupported" | "definedness" | "requires" | "assertion" | "invariant" | "postcondition"
export interface FpObligation {
  readonly kind: FpObligationKind
  readonly violation: FpBool
  readonly detail: string
  readonly clause?: ContractDirective
}
export interface FpCandidate {
  readonly enabled: FpBool
  readonly failures: FpBool[]
}
export interface FpRank {
  readonly failures: FpBool[]
  readonly detail: string
  readonly declared: boolean
}
export interface FpLoop {
  readonly alternatives: readonly FpRank[]
}
export interface FpPath {
  readonly under: FpBool
  readonly scope: FpScope
}
interface FpLoopPath extends FpPath {
  readonly flow: "normal" | "break" | "continue" | "return"
}

const assignedNames = (stmts: readonly IrStmt[]): Set<string> => {
  const out = new Set<string>()
  const visit = (body: readonly IrStmt[]): void => {
    for (const s of body) {
      if (s.kind === "assign" || s.kind === "havoc" || (s.kind === "ghost" && !s.declare)) out.add(s.kind === "ghost" ? s.name : s.target)
      if (s.kind === "block") visit(s.stmts)
      if (s.kind === "if") {
        visit(s.thenBranch)
        visit(s.elseBranch ?? [])
      }
      if (s.kind === "while") {
        visit(s.body)
        visit(s.step ?? [])
      }
    }
  }
  visit(stmts)
  return out
}

const comparisonGuards = (expr: IrExpr): Extract<IrExpr, { kind: "binop" }>[] => {
  if (expr.kind !== "binop") return []
  if (expr.op === "&&" || expr.op === "||") return [...comparisonGuards(expr.left), ...comparisonGuards(expr.right)]
  return ["<", "<=", ">", ">="].includes(expr.op) ? [expr] : []
}

interface CandidateFormula {
  readonly predicate: (vars: FpEnv) => FpBool
}
interface RankFormula {
  readonly items: readonly IrExpr[]
  readonly ascending: boolean
  readonly detail: string
  readonly declared: boolean
}

const forVariable = (name: string): IrExpr => ({ kind: "var", name })

interface InductionParams<P extends FpLoopPath> {
  readonly loop: Loop
  readonly path: P
  readonly terms: FpTerms
  readonly expressions: FpExpressions
  readonly candidates: FpCandidate[]
  readonly loops: FpLoop[]
  readonly check: (kind: FpObligationKind, path: FpBool, goal: FpBool, detail: string, clause?: ContractDirective) => void
  readonly run: (stmts: readonly IrStmt[], path: P) => readonly P[]
}

/** Generalize a loop head over its written scalar locals. Establish initiation,
 * preservation and a well-founded rank before trusting the summarized exit. */
export const inductLoop = <P extends FpLoopPath>(options: InductionParams<P>): readonly P[] => {
  const { loop, path, terms, expressions, candidates, loops, check, run } = options
  const invAt = (entry: FpPath, invariant: IrExpr): FpBool => expressions.boolean(expressions.evaluate(invariant, entry.scope, entry.under), entry.under)
  const invariants = (entry: FpPath): FpBool[] => loop.invariants.map((invariant) => invAt(entry, invariant))
  const sourceOffset = loop.invariants.length - (loop.invariantClauses?.length ?? 0)
  const sourceClause = (index: number): ContractDirective | undefined => loop.invariantClauses?.[index - sourceOffset]
  const sourceDetail = (index: number): string => {
    const clause = sourceClause(index)
    return clause === undefined ? "generated loop invariant" : `loop invariant at line ${clause.line}`
  }

  const guardAt = (entry: FpPath): FpBool => expressions.boolean(expressions.evaluate(loop.cond, entry.scope, entry.under), entry.under, true)
  const initialInv = invariants(path)
  initialInv.forEach((value, i) => check("invariant", path.under, value, `${sourceDetail(i)} at entry`, sourceClause(i)))
  const entry: P = { ...path, under: terms.and(path.under, ...initialInv) }
  const entryGuard = guardAt(entry)
  const skipped: P = { ...entry, under: terms.and(entry.under, terms.not(entryGuard)) }
  const entered: P = { ...entry, under: terms.and(entry.under, entryGuard) }
  if (entered.under.literal === false) return [skipped]

  const names = [...assignedNames([...loop.body, ...(loop.step ?? [])])].filter((name) => path.scope.vars.has(name))
  const headVars = new Map(path.scope.vars)
  for (const name of names) {
    const entry = headVars.get(name)!
    if (!isFpScalar(entry)) {
      check("unsupported", entered.under, FALSE, `loop-carried value ${name} needs a model beyond a Float64 or Boolean local`)
      return [skipped]
    }
    headVars.set(name, terms.placeholder(entry.kind, "fph"))
  }
  const headScope = { ...path.scope, vars: headVars }
  const guards = comparisonGuards(loop.cond)
  const mutable = new Set(names)
  const formulas: CandidateFormula[] = []
  const candidate = (name: string, predicate: (value: FpNum) => FpBool): void => {
    formulas.push({
      predicate: (vars) => {
        const value = vars.get(name)
        return value?.kind === "num" ? predicate(value) : FALSE
      },
    })
  }
  const numericLiterals = new Set<number>()
  const findLiterals = (expression: IrExpr): void => {
    if ((expression.kind === "int" || expression.kind === "real") && Number.isFinite(expression.value) && expression.value !== 0) {
      numericLiterals.add(Math.abs(expression.value))
    }
    childrenOf(expression).forEach(findLiterals)
  }
  for (const expression of collectExprsFromStmts([...loop.body, ...(loop.step ?? [])])) findLiterals(expression)

  const staticNumber = (expression: IrExpr): FpNum | undefined => {
    if (expression.kind === "real" || (expression.kind === "int" && expression.raw === undefined)) return numberLiteral(expression.value)
    if (expression.kind === "unop" && expression.op === "-") {
      const value = staticNumber(expression.expr)
      if (value !== undefined) return value.literal === undefined ? terms.num(`(fp.neg ${value.text})`) : numberLiteral(-value.literal)
    }
    if (expression.kind !== "var" || mutable.has(expression.name)) return undefined
    const value = path.scope.vars.get(expression.name)
    return value?.kind === "num" ? value : undefined
  }
  const literalLimit = [...numericLiterals].sort((a, b) => a - b).at(0)
  // These are hypotheses. The solver must establish each at entry and after
  // every back edge before it may constrain any summarized state.
  for (const name of names) {
    const initial = path.scope.vars.get(name)
    if (initial?.kind !== "num") continue
    candidate(name, (value) => expressions.compare(">=", value, initial))
    candidate(name, (value) => expressions.compare("<=", value, initial))
    if (initial.literal !== undefined && Number.isFinite(initial.literal)) {
      // Powers of two capture the spacing of common fractional counters.
      // Multiplication is still Float64 and the induction query checks it.
      const seeds = [initial.literal, ...numericLiterals]
      let scale = 1
      while (scale < 256 && !seeds.every((seed) => Number.isInteger(seed * scale))) scale *= 2
      if (seeds.every((seed) => Number.isInteger(seed * scale))) {
        const factor = numberLiteral(scale)
        candidate(name, (value) => terms.bool(fpPredicate.IsInteger!.smt(scale === 1 ? value.text : `(fp.mul RNE ${value.text} ${factor.text})`)))
      }
    }
    for (const guard of guards) {
      for (const [direct, other, ascending] of [
        [guard.left, guard.right, guard.op === "<" || guard.op === "<="],
        [guard.right, guard.left, guard.op === ">" || guard.op === ">="],
      ] as const) {
        if (direct.kind !== "var" || direct.name !== name) continue
        const bound = staticNumber(other)
        if (bound === undefined) continue
        const inequality = ascending ? "<=" : ">="
        const envelope = (limit: FpNum): FpNum => terms.num(emitExtremum(ascending, initial.text, limit.text))
        const within = envelope(bound)
        candidate(name, (value) => expressions.compare(inequality, value, within))
        if (literalLimit !== undefined) {
          const op = ascending ? "fp.add" : "fp.sub"
          const expanded = envelope(terms.num(`(${op} RNE ${bound.text} ${numberLiteral(literalLimit).text})`))
          candidate(name, (value) => expressions.compare(inequality, value, expanded))
        }
      }
    }
  }
  const rankFormulas: RankFormula[] = []
  const declared = loop.explicitDecreases ?? loop.decreases.length > 0
  if (loop.decreases.length !== 0) {
    rankFormulas.push({
      items: loop.decreases,
      ascending: false,
      declared,
      detail: declared ? "declared loop decreases expression" : "generated loop rank",
    })
  }
  if (!declared) {
    const attempted = new Set<string>()
    const rank = (name: string, ascending: boolean): void => {
      const key = JSON.stringify([name, ascending])
      if (attempted.has(key) || !mutable.has(name) || headVars.get(name)?.kind !== "num") return
      attempted.add(key)
      rankFormulas.push({ items: [forVariable(name)], ascending, declared: false, detail: `${ascending ? "increase" : "decrease"} of loop-carried ${name}` })
    }
    for (const guard of guards) {
      const ascendingLeft = guard.op === "<" || guard.op === "<="
      if (guard.left.kind === "var") rank(guard.left.name, ascendingLeft)
      if (guard.right.kind === "var") rank(guard.right.name, !ascendingLeft)
    }
    for (const name of names) {
      rank(name, true)
      rank(name, false)
    }
  }

  const hypothesis = formulas.slice(0, 12).map((formula) => {
    const enabled = terms.placeholder("bool", "fpc")
    const failures: FpBool[] = []
    candidates.push({ enabled, failures })
    return { ...formula, enabled, failures }
  })
  const assume = (entry: FpPath): FpBool[] => hypothesis.map((candidate) => terms.or(terms.not(candidate.enabled), candidate.predicate(entry.scope.vars)))
  const checkCandidates = (entry: FpPath): void => {
    for (const candidate of hypothesis) candidate.failures.push(terms.and(entry.under, candidate.enabled, terms.not(candidate.predicate(entry.scope.vars))))
  }

  checkCandidates(entered)

  const head = { ...entered, scope: headScope }
  const headInv = invariants(head)
  const active: P = { ...head, under: terms.and(head.under, ...headInv, ...assume(head)) }
  const cond = guardAt(active)
  const taken: P = { ...active, under: terms.and(active.under, cond) }
  const exits: P[] = [skipped, { ...active, under: terms.and(active.under, terms.not(cond)) }]
  const rankAlternatives: FpRank[] = rankFormulas.map((formula) => ({ detail: formula.detail, declared: formula.declared, failures: [] }))
  if (rankAlternatives.length === 0) rankAlternatives.push({ detail: "a back edge without a supported rank", declared: false, failures: [] })
  const rankBefore = rankFormulas.map((formula) => formula.items.map((item) => expressions.numeric(expressions.evaluate(item, taken.scope, taken.under), taken.under)))
  const runBody = run(loop.body, taken)
  for (const end of runBody) {
    if (end.flow === "break" || end.flow === "return") {
      exits.push(end.flow === "break" ? { ...end, flow: "normal" } : end)
      continue
    }
    const steps = run(loop.step ?? [], { ...end, flow: "normal" })
    for (const step of steps) {
      if (step.flow !== "normal") {
        check("unsupported", step.under, FALSE, "unsupported control transfer in a loop update")
        continue
      }
      for (const name of names) {
        if (step.scope.vars.get(name)?.kind !== headVars.get(name)?.kind) {
          check("unsupported", step.under, FALSE, `loop-carried value ${name} changes runtime type`)
        }
      }
      const preserved = invariants(step)
      preserved.forEach((value, i) => check("invariant", step.under, value, `${sourceDetail(i)} after a back edge`, sourceClause(i)))
      checkCandidates(step)

      // The last iteration may exit without decreasing a rank. Every
      // iteration that reaches another taken iteration must decrease it.
      const next: P = { ...step, under: terms.and(step.under, ...preserved, ...assume(step)) }
      const repeats = terms.and(next.under, guardAt(next))
      if (rankFormulas.length === 0) rankAlternatives[0]!.failures.push(repeats)
      for (const [index, formula] of rankFormulas.entries()) {
        let equal = TRUE
        const decrease: FpBool[] = []
        for (const [itemIndex, expr] of formula.items.entries()) {
          const before = rankBefore[index]![itemIndex]!
          const after = expressions.numeric(expressions.evaluate(expr, step.scope, repeats), repeats)
          decrease.push(terms.and(equal, expressions.compare(formula.ascending ? ">" : "<", after, before)))
          equal = terms.and(equal, terms.bool(`(fp.eq ${after.text} ${before.text})`))
        }
        rankAlternatives[index]!.failures.push(terms.and(repeats, terms.not(terms.or(...decrease))))
      }
    }
  }
  loops.push({ alternatives: rankAlternatives })
  return exits
}

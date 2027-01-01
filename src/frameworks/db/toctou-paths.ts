// Retain branch feasibility up to the update. Each disjunct represents one
// source CFG route, including early returns and the direction of short-circuit
// tests. The solver checks the complete guard on each worker's read snapshot.
import { mapAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsExpression } from "../../verify/ast-utils"
import type { CfgGraph } from "../../verify/ts-dataflow"
import { compare, constant, rowTerm, UnmodeledRow, type RowContext, type RowPredicate } from "./toctou-relational"
import type { Atom, Term, ToctouAnalysis, ToctouCmpOp } from "./toctou-classify"
import type { SqlComparison } from "./sql-ir"

const pathLimit = 64
const cmpTokens = new Set([">=", ">", "<=", "<", "===", "!==", "==", "!="])
const term = (node: TsExpression): Term => ({ kind: "expr", node, path: [] })

export const comparisonCandidates = async (an: ToctouAnalysis, raw: TsExpression, negated: boolean): Promise<readonly (Atom & { readonly kind: "cmp" })[]> => {
  const { ts } = an.prog
  const e = unwrapExpr(ts, raw)
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return await comparisonCandidates(an, e.operand, !negated)
  if (ts.isIdentifier(e)) {
    const next = await an.constValue(e)
    return next !== e ? await comparisonCandidates(an, next, negated) : []
  }
  if (!ts.isBinaryExpression(e)) return []
  const op = e.operatorToken.kind
  if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken)
    return [...(await comparisonCandidates(an, e.left, negated)), ...(await comparisonCandidates(an, e.right, negated))]
  const name = ts.tokenToString(op)
  return name !== undefined && cmpTokens.has(name) ? [{ kind: "cmp", lhs: term(e.left), rhs: term(e.right), op: name as ToctouCmpOp, negated }] : []
}

type Condition = { readonly condExpr: TsExpression; readonly negated: boolean }
type Path = { readonly conditions: readonly Condition[]; readonly opaque: readonly string[] }

export const routesToWrite = (cfg: CfgGraph, block: number, index: number): readonly Path[] => {
  const blocks = new Set([block])
  const backlog = [block]
  while (backlog.length > 0) {
    const b = cfg.blocks[backlog.pop()!]!
    for (const pred of b.preds)
      if (!blocks.has(pred)) {
        blocks.add(pred)
        backlog.push(pred)
      }
  }
  const paths: Path[] = []
  let budget = 0
  const go = (id: number, conditions: readonly Condition[], seen: ReadonlySet<number>, opaque: readonly string[]): void => {
    budget += 1
    if (budget > pathLimit * 8 || paths.length >= pathLimit) throw new UnmodeledRow("TOCTOU CFG route limit exceeded")
    if (seen.has(id)) throw new UnmodeledRow("TOCTOU reachability crosses a loop")
    const b = cfg.blocks[id]!
    const ops = id === block ? b.ops.slice(0, index) : b.ops
    const reasons = [
      ...opaque,
      ...ops.flatMap((op) =>
        op.kind === "unmodeled"
          ? [op.reason]
          : op.kind === "concurrent"
            ? ["concurrent argument evaluation"]
            : op.kind === "assign"
              ? ["assignment may change a bound check or write value"]
              : []
      ),
    ]
    if (id === block) {
      paths.push({ conditions, opaque: reasons })
      return
    }
    const visited = new Set([...seen, id])
    for (const edge of b.succs) {
      if (!blocks.has(edge.to)) continue
      go(edge.to, edge.assume !== undefined ? [...conditions, edge.assume] : conditions, visited, edge.kind === "catch" ? [...reasons, "exceptional route to the update"] : reasons)
    }
  }
  go(cfg.entryId, [], new Set(), [])
  return paths
}

const TRUE: RowPredicate = { kind: "truth", value: constant(true) }
const FALSE: RowPredicate = { kind: "truth", value: constant(false) }
const and = (a: RowPredicate, b: RowPredicate): RowPredicate => ({ kind: "and", left: a, right: b })
const or = (a: RowPredicate, b: RowPredicate): RowPredicate => ({ kind: "or", left: a, right: b })

const readObject = async (ctx: RowContext, node: TsExpression): Promise<boolean> => {
  const raw = unwrapExpr(ctx.an.prog.ts, node)
  const id = ctx.an.prog.ts.isIdentifier(raw) ? await ctx.an.prog.symbolId(raw) : undefined
  const binding = id !== undefined ? ctx.reads.get(id) : undefined
  return binding?.node === ctx.read.node && binding?.fieldBinding === undefined
}

const predicate = async (ctx: RowContext, raw: TsExpression, seen = new Set<TsExpression>()): Promise<RowPredicate> => {
  const { ts } = ctx.an.prog
  const e = unwrapExpr(ts, raw)
  if (seen.has(e)) throw new UnmodeledRow("cyclic guard binding")
  if (e.kind === ts.SyntaxKind.TrueKeyword) return TRUE
  if (e.kind === ts.SyntaxKind.FalseKeyword) return FALSE
  if (await readObject(ctx, e)) return TRUE
  if (ts.isIdentifier(e)) {
    const resolved = await ctx.an.constValue(e)
    if (resolved !== e) return await predicate(ctx, resolved, new Set([...seen, e]))
  }
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return { kind: "not", inner: await predicate(ctx, e.operand, seen) }
  if (ts.isBinaryExpression(e)) {
    const name = ts.tokenToString(e.operatorToken.kind)
    if (name === "&&" || name === "||") return (name === "&&" ? and : or)(await predicate(ctx, e.left, seen), await predicate(ctx, e.right, seen))
    if (name !== undefined && cmpTokens.has(name)) {
      const nullish = async (n: TsExpression): Promise<boolean> =>
        unwrapExpr(ts, n).kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(n) && n.text === "undefined" && (await ctx.an.prog.symbolOf(n))?.valueDeclaration === undefined)
      const isObjTest = ((await readObject(ctx, e.left)) && (await nullish(e.right))) || ((await readObject(ctx, e.right)) && (await nullish(e.left)))
      if (isObjTest) return name === "!==" || name === "!=" ? TRUE : FALSE
      const operator = name === "==" || name === "===" ? "=" : name === "!==" ? "!=" : (name as SqlComparison)
      return compare(operator, await rowTerm(ctx, e.left), await rowTerm(ctx, e.right))
    }
  }
  const value = await rowTerm(ctx, e)
  return { kind: "truth", value }
}

export const lowerRouteGuard = async (ctx: RowContext, paths: readonly Path[]): Promise<RowPredicate> =>
  (
    await mapAsync(paths, async (p) => {
      if (p.opaque.length > 0) throw new UnmodeledRow([...new Set(p.opaque)].join(", "))
      return (
        await mapAsync(p.conditions, async (c): Promise<RowPredicate> => {
          const test = await predicate(ctx, c.condExpr)
          return c.negated ? { kind: "not", inner: test } : test
        })
      ).reduce(and, TRUE)
    })
  ).reduce(or, FALSE)

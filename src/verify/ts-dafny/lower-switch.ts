import { unwrapExpr, type TsExpression } from "../ast-utils"
import { lowerExprStmt, lowerIncrement } from "./lower-control"
import { lowerTsExpr, type ExprLowerCtx } from "./lower-expr"
import { lowerNullishEquality } from "./lower-expr-guards"
import { inferExprType } from "./lower-expr-types"
import { finiteTypeValues } from "./lower-types"
import { resolveTypeAlias } from "./lower-types"
import { lowerUtf16Binary } from "./lower-utf16"
import { forkFlow, pendingCondition, unsupportedStatement, type FlowScope } from "./statement-transfers"
import { prepareSwitchBindings, type SwitchBindings, type SwitchSymbol } from "./switch-bindings"
import type { IrExpr, IrStmt, IrType } from "./types"

type Switch = import("../../lang/ts").SwitchStatement
type Clause = import("../../lang/ts").CaseOrDefaultClause
type Fresh = (prefix: string) => string

const variable = (name: string): IrExpr => ({ kind: "var", name })
const bool = (value: boolean): IrExpr => ({ kind: "bool", value })
const not = (expr: IrExpr): IrExpr => ({ kind: "unop", op: "!", expr })
const set = (target: string, value: IrExpr): IrStmt => ({ kind: "assign", target, value })
const flag = (name: string): IrStmt => ({ kind: "varDecl", name, type: { kind: "prim", name: "bool" }, init: bool(false), mutable: true })

interface Operand {
  readonly value: IrExpr
  readonly steps: readonly IrStmt[]
}

const save = (value: IrExpr, name: string, type: IrType): IrStmt => ({
  kind: "varDecl",
  name,
  init: value,
  ...(type.kind === "unknown" ? {} : { type }),
  mutable: false,
})

/** Selector effects happen before comparison and only when reached. Calls
 * keep the same IR as ordinary expressions, including reference effects. */
const lowerSelector = async (source: TsExpression, ctx: ExprLowerCtx, fresh: Fresh): Promise<Operand> => {
  const { ts } = ctx
  const expr = unwrapExpr(ts, source)
  if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.CommaToken) {
    const right = await lowerSelector(expr.right, ctx, fresh)
    return { value: right.value, steps: [...(await lowerExprStmt(expr.left, ts, ctx)), ...right.steps] }
  }

  if (ts.isPostfixUnaryExpression(expr) || ts.isPrefixUnaryExpression(expr) || ts.isBinaryExpression(expr)) {
    const steps = await lowerIncrement(expr, ts, ctx)
    const assignment = steps[0]
    if (assignment?.kind === "assign") {
      const current = variable(assignment.target)
      if (!ts.isPostfixUnaryExpression(expr)) return { value: current, steps }
      const type = inferExprType(current, ctx)
      const before = fresh("spSwitchOld")
      return { value: variable(before), steps: [save(current, before, type), ...steps] }
    }
  }
  return { steps: [], value: await lowerTsExpr(source, ctx) }
}

const family = (type: IrType, ctx: ExprLowerCtx): string | undefined => {
  const resolved = resolveTypeAlias(type, ctx.typeDecls)
  if (resolved.kind === "option") return resolved.absentOnly ? undefined : family(resolved.inner, ctx)
  if (resolved.kind === "literal") return typeof resolved.value
  if (resolved.kind !== "prim") return undefined
  if (resolved.runtime === "bigint") return "bigint"
  if (resolved.name === "int" || resolved.name === "real" || resolved.name === "nat") return "number"
  return resolved.name === "bool" ? "boolean" : resolved.name
}

const strictEqual = (left: IrExpr, right: IrExpr, ctx: ExprLowerCtx): IrExpr => {
  const utf16 = lowerUtf16Binary(left, right, "==", true, ctx)
  if (utf16) return utf16
  const nullish = lowerNullishEquality(left, right, "==", true, ctx)
  if (nullish) return nullish
  const leftType = resolveTypeAlias(inferExprType(left, ctx), ctx.typeDecls)
  const rightType = resolveTypeAlias(inferExprType(right, ctx), ctx.typeDecls)
  const l = family(leftType, ctx)
  const r = family(rightType, ctx)
  if (l && r && l !== r && (leftType.kind !== "option" || rightType.kind !== "option")) return bool(false)
  return { kind: "binop", op: "==", strict: true, left, right }
}

const isSimpleLiteral = (e: IrExpr): e is Extract<IrExpr, { kind: "string" | "int" | "real" | "bool" | "null" }> =>
  e.kind === "string" || e.kind === "bool" || e.kind === "null" || (e.kind === "int" && e.raw === undefined) || (e.kind === "real" && !e.binary64)

const literalKey = (e: Extract<IrExpr, { kind: "string" | "int" | "real" | "bool" | "null" }>): string =>
  e.kind === "null" ? (e.isUndefined === false ? "null" : "undefined") : `${typeof e.value}:${String(e.value)}`

/** Lower a side-effect-free exhaustive `switch` with no non-empty fallthrough into a pure `return` ternary. */
const tryLowerPureSwitch = async (stmt: Switch, ctx: ExprLowerCtx): Promise<readonly IrStmt[] | undefined> => {
  const { ts } = ctx
  const discNode = unwrapExpr(ts, stmt.expression)
  if (!ts.isIdentifier(discNode)) return undefined
  const discExpr = await lowerTsExpr(discNode, ctx)
  if (discExpr.kind !== "var") return undefined
  const discType = inferExprType(discExpr, ctx)

  const groups: { readonly conds: IrExpr[]; readonly isDefault: boolean; readonly expr: IrExpr }[] = []
  let pendingConds: IrExpr[] = []
  let pendingDefault = false
  const covered = new Set<string>()
  let hasDefault = false

  for (const clause of stmt.caseBlock.clauses) {
    if (ts.isCaseClause(clause)) {
      const val = await lowerTsExpr(clause.expression, ctx)
      if (!isSimpleLiteral(val)) return undefined
      covered.add(literalKey(val))
      pendingConds.push(strictEqual(discExpr, val, ctx))
    } else {
      hasDefault = true
      pendingDefault = true
    }
    if (clause.statements.length === 0) continue
    if (clause.statements.length !== 1) return undefined
    const only = clause.statements[0]!
    if (!ts.isReturnStatement(only) || !only.expression) return undefined
    const retVal = await lowerTsExpr(only.expression, ctx)
    groups.push({ conds: pendingConds, isDefault: pendingDefault, expr: retVal })
    pendingConds = []
    pendingDefault = false
  }
  if (pendingConds.length > 0 || pendingDefault || groups.length === 0) return undefined

  if (!hasDefault) {
    if (!ctx.typeEnv) return undefined
    const finite = await finiteTypeValues(discType, ctx.typeEnv)
    if (!finite || finite.length === 0) return undefined
    for (const lit of finite) {
      const key = lit === null ? "null" : lit === undefined ? "undefined" : `${typeof lit}:${String(lit)}`
      if (!covered.has(key)) return undefined
    }
  }

  const defaultIdx = groups.findIndex((g) => g.isDefault)
  const fallback = defaultIdx >= 0 ? groups[defaultIdx]!.expr : groups[groups.length - 1]!.expr
  const branches = defaultIdx >= 0 ? groups.filter((_, i) => i !== defaultIdx) : groups.slice(0, -1)
  let expr: IrExpr = fallback
  for (let i = branches.length - 1; i >= 0; i--) {
    const conds = branches[i]!.conds
    if (conds.length === 0) continue
    const cond = conds.reduce((a, b): IrExpr => ({ kind: "binop", op: "||", left: a, right: b }))
    expr = { kind: "ternary", cond, thenExpr: branches[i]!.expr, elseExpr: expr }
  }
  return [{ kind: "return", value: expr }]
}

/** Evaluate the discriminant once, then find the first matching selector.
 * The default is a fallback entry, independent of its position. The body
 * executes each reached clause once, without evaluating its selector again. */
export const lowerSwitchStmt = async (
  stmt: Switch,
  ctx: ExprLowerCtx,
  fresh: Fresh,
  scope: FlowScope,
  lowerClause: (clause: Clause, scope: FlowScope, bindings: SwitchBindings) => readonly IrStmt[] | Promise<readonly IrStmt[]>,
  symbolOf: SwitchSymbol
): Promise<readonly IrStmt[]> => {
  const pure = await tryLowerPureSwitch(stmt, ctx)
  if (pure !== undefined) return pure
  const bindings = await prepareSwitchBindings(stmt.caseBlock.clauses, ctx, fresh, symbolOf)
  if (typeof bindings === "string") return [unsupportedStatement(stmt, ctx, bindings)]
  const { ts } = ctx
  const locals = new Map(bindings.ctx.irVarTypes)
  const exprCtx: ExprLowerCtx = { ...bindings.ctx, irVarTypes: locals }
  const capture = ({ value, steps }: Operand, prefix: string, context: ExprLowerCtx): Operand => {
    if (value.kind === "null" || value.kind === "int" || value.kind === "real" || value.kind === "string" || value.kind === "bool") return { value, steps }
    const type = inferExprType(value, context)
    const name = fresh(prefix)
    locals.set(name, type)
    return { value: variable(name), steps: [...steps, save(value, name, type)] }
  }
  const disc = capture(await lowerSelector(stmt.expression, ctx, fresh), "spSwitchValue", ctx)
  if (!stmt.caseBlock.clauses.length) return disc.steps

  const matched = fresh("spSwitchMatched")
  const active = fresh("spSwitchActive")
  const selectors: IrStmt[] = [flag(matched), flag(active)]
  const clauses: { readonly starts: IrExpr; readonly body: readonly IrStmt[]; readonly escaped: IrExpr | undefined }[] = []
  const clauseEffects = forkFlow(scope)
  for (const clause of stmt.caseBlock.clauses) {
    let starts: IrExpr = not(variable(matched))
    if (ts.isCaseClause(clause)) {
      const name = fresh("spSwitchEntry")
      starts = variable(name)
      const value = capture(await lowerSelector(clause.expression, exprCtx, fresh), "spSwitchCase", exprCtx)
      const compare = strictEqual(disc.value, value.value, exprCtx)
      selectors.push(flag(name), {
        kind: "if",
        cond: not(variable(matched)),
        thenBranch: [...value.steps, set(name, compare), set(matched, variable(name))],
      })
    }
    const flow = forkFlow(scope)
    const body = await lowerClause(clause, flow, bindings)
    clauses.push({ starts, body, escaped: pendingCondition(flow.pending) })
    for (const transfer of flow.pending) clauseEffects.pending.add(transfer)
  }
  for (const transfer of clauseEffects.pending) scope.pending.add(transfer)
  const stopped = clauseEffects.pending.size ? fresh("spSwitchStopped") : undefined
  const execution = clauses.map(({ starts, body, escaped }): IrStmt => {
    const reached: IrExpr = { kind: "binop", op: "||", left: variable(active), right: starts }
    return {
      kind: "if",
      cond: stopped ? { kind: "binop", op: "&&", left: not(variable(stopped)), right: reached } : reached,
      thenBranch: [set(active, bool(true)), ...body, ...(stopped && escaped ? [set(stopped, escaped)] : [])],
    }
  })
  return [{ kind: "block", stmts: [...disc.steps, ...bindings.prelude, ...(await bindings.lower([...selectors, ...(stopped ? [flag(stopped)] : []), ...execution]))] }]
}

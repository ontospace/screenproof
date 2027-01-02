// Frame condition for functional updates. Lower to a branching effect
// graph with separate ordinary and abrupt exits. The abstract store is the
// portion reachable from the prior state. Its frame is preserved until a
// possibly aliasing write or call. A fresh return cannot cause a bailout.
import { reduceAsync } from "../../../lang/ts/async"
import type { Expression, Statement, Node, ReturnStatement, FunctionLikeDeclaration, Symbol as TsSymbol } from "../../../lang/ts"
import type { DataflowProgram } from "../../ts-dataflow"
import { updaterEffects } from "./updater-effects"
import { unwrapExpr } from "../../ast-utils"

const MUTATING_ARRAY_METHODS = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "fill", "copyWithin"])
const MUTATING_COLLECTION_METHODS = new Set(["add", "delete", "clear", "set"])

type Op =
  | { kind: "step"; changes: boolean; mutatesParam?: string; next: Op }
  | { kind: "fork"; choices: readonly Op[]; dead?: boolean }
  | { kind: "return"; fresh: boolean; changes: boolean; returnsParam: boolean; node: Node; guard?: Node }
  | { kind: "throw" | "fallthrough" | "open" }
export type Exit = { node: Node; guard?: Node; fresh: boolean; changed: boolean; returnsParam?: boolean; mutatedParam?: string }
export type Frame = { exits: Exit[]; open: boolean }

const isParamOrAlias = async (p: DataflowProgram, raw: Expression, aliases: ReadonlySet<TsSymbol>): Promise<boolean> => {
  const e = unwrapExpr(p.ts, raw)
  if (p.ts.isNonNullExpression(e)) return await isParamOrAlias(p, e.expression, aliases)
  if (!p.ts.isIdentifier(e)) return false
  const sym = await p.symbolOf(e)
  return sym !== undefined && aliases.has(sym)
}

const isRootedAtParam = async (p: DataflowProgram, raw: Expression, aliases: ReadonlySet<TsSymbol>): Promise<boolean> => {
  const e = unwrapExpr(p.ts, raw)
  if (p.ts.isNonNullExpression(e)) return await isRootedAtParam(p, e.expression, aliases)
  if (p.ts.isPropertyAccessExpression(e) || p.ts.isElementAccessExpression(e)) return await isRootedAtParam(p, e.expression, aliases)
  return await isParamOrAlias(p, e, aliases)
}

const directParamMutation = async (p: DataflowProgram, raw: Expression, aliases: ReadonlySet<TsSymbol>): Promise<string | undefined> => {
  const { ts } = p
  const e = unwrapExpr(ts, raw)
  if (ts.isCallExpression(e)) {
    const callee = unwrapExpr(ts, e.expression)
    if (ts.isPropertyAccessExpression(callee) && (MUTATING_ARRAY_METHODS.has(callee.name.text) || MUTATING_COLLECTION_METHODS.has(callee.name.text))) {
      if ((callee.name.text === "push" || callee.name.text === "unshift") && e.arguments.length === 0) return undefined
      if (await isParamOrAlias(p, callee.expression, aliases)) return `${callee.name.text}()`
    }
    return undefined
  }
  if (ts.isBinaryExpression(e) && e.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && e.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
    const lhs = unwrapExpr(ts, e.left)
    if ((ts.isPropertyAccessExpression(lhs) || ts.isElementAccessExpression(lhs)) && (await isRootedAtParam(p, lhs.expression, aliases))) {
      return ts.isPropertyAccessExpression(lhs) ? `.${lhs.name.text} =` : `[...] =`
    }
    return undefined
  }
  if ((ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) && (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)) {
    const operand = unwrapExpr(ts, e.operand)
    if ((ts.isPropertyAccessExpression(operand) || ts.isElementAccessExpression(operand)) && (await isRootedAtParam(p, operand.expression, aliases))) {
      return ts.isPropertyAccessExpression(operand) ? `.${operand.name.text}++/--` : `[...]++/--`
    }
    return undefined
  }
  if (ts.isDeleteExpression(e)) {
    const operand = unwrapExpr(ts, e.expression)
    if ((ts.isPropertyAccessExpression(operand) || ts.isElementAccessExpression(operand)) && (await isRootedAtParam(p, operand.expression, aliases))) {
      return "delete"
    }
  }
  return undefined
}

const isFalseLiteral = (ts: typeof import("../../../lang/ts"), raw: Expression): boolean => unwrapExpr(ts, raw).kind === ts.SyntaxKind.FalseKeyword
const isTrueLiteral = (ts: typeof import("../../../lang/ts"), raw: Expression): boolean => unwrapExpr(ts, raw).kind === ts.SyntaxKind.TrueKeyword

const isFreshAllocation = (ts: typeof import("../../../lang/ts"), raw: Expression): boolean => {
  const e = unwrapExpr(ts, raw)
  if (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || ts.isFunctionExpression(e) || ts.isArrowFunction(e)) return true
  if (ts.isNewExpression(e)) return true
  if (
    ts.isCallExpression(e) &&
    ts.isPropertyAccessExpression(e.expression) &&
    ["slice", "concat", "map", "filter", "toSorted", "toReversed", "toSpliced", "from"].includes(e.expression.name.text)
  )
    return true
  return false
}

const lower = async (p: DataflowProgram, fn: FunctionLikeDeclaration): Promise<Op> => {
  const { ts } = p
  const { evaluate: changes, declarations } = updaterEffects(p)
  const aliases = new Set<TsSymbol>()
  const freshAliases = new Set<TsSymbol>()
  const param = fn.parameters[0]?.name
  if (param && ts.isIdentifier(param)) {
    const sym = await p.symbolOf(param)
    if (sym) aliases.add(sym)
  }
  const step = (possible: boolean, next: Op, mutatesParam?: string): Op => ({
    kind: "step",
    changes: possible,
    ...(mutatesParam !== undefined ? { mutatesParam } : {}),
    next,
  })
  const returned = async (node: ReturnStatement | Expression, raw: Expression | undefined, guard?: Node): Promise<Op> => {
    const e = raw && unwrapExpr(ts, raw)
    if (e && ts.isConditionalExpression(e))
      return step(await changes(e.condition), {
        kind: "fork",
        choices: [
          ...(isFalseLiteral(ts, e.condition) ? [] : [await returned(node, e.whenTrue, guard ?? e.condition)]),
          ...(isTrueLiteral(ts, e.condition) ? [] : [await returned(node, e.whenFalse, guard ?? e.condition)]),
        ],
      })
    const returnsParam = !!e && (await isParamOrAlias(p, e, aliases))
    const isFreshAlias = !!e && ts.isIdentifier(e) && freshAliases.has((await p.symbolOf(e))!)
    return {
      kind: "return",
      fresh: (!!e && isFreshAllocation(ts, e)) || isFreshAlias,
      changes: !!e && (await changes(e)),
      returnsParam,
      node,
      guard,
    }
  }
  const statement = async (s: Statement, next: Op, guard?: Node): Promise<Op> => {
    if (ts.isBlock(s)) return await reduceAsync<Statement, Op>(s.statements.toReversed(), async (tail, part) => await statement(part, tail, guard), next)
    if (ts.isIfStatement(s)) {
      const choices: Op[] = []
      if (!isFalseLiteral(ts, s.expression)) choices.push(await statement(s.thenStatement, next, guard ?? s.expression))
      if (!isTrueLiteral(ts, s.expression)) choices.push(s.elseStatement ? await statement(s.elseStatement, next, guard ?? s.expression) : next)
      return step(await changes(s.expression), { kind: "fork", choices })
    }
    if (ts.isReturnStatement(s)) return await returned(s, s.expression, guard)
    if (ts.isThrowStatement(s)) return { kind: "throw" }
    if (ts.isExpressionStatement(s)) return step(await changes(s.expression), next, await directParamMutation(p, s.expression, aliases))
    if (ts.isVariableStatement(s)) {
      if (s.declarationList.flags & ts.NodeFlags.Const) {
        for (const decl of s.declarationList.declarations) {
          if (ts.isIdentifier(decl.name) && decl.initializer) {
            const sym = await p.symbolOf(decl.name)
            if (sym) {
              if (await isParamOrAlias(p, decl.initializer, aliases)) aliases.add(sym)
              else if (isFreshAllocation(ts, decl.initializer)) freshAliases.add(sym)
            }
          }
        }
      }
      return step(await declarations(s), next)
    }
    if (ts.isEmptyStatement(s)) return next
    return { kind: "open" }
  }
  return fn.body ? (ts.isBlock(fn.body) ? await statement(fn.body, { kind: "fallthrough" }) : await returned(fn.body, fn.body)) : { kind: "open" }
}

export const updaterFrame = async (p: DataflowProgram, fn: FunctionLikeDeclaration): Promise<Frame> => {
  const seen = new Map<Op, { dirty: boolean; mayMutated: string | undefined }>()
  const work: [Op, boolean, string | undefined][] = [[await lower(p, fn), false, undefined]]
  const result: Frame = { exits: [], open: false }
  for (let i = 0; i < work.length; i++) {
    const [op, dirty, mutated] = work[i]!
    const before = seen.get(op)
    if (before && (!dirty || before.dirty) && (mutated === undefined || before.mayMutated !== undefined)) continue
    seen.set(op, {
      dirty: (before?.dirty ?? false) || dirty,
      mayMutated: before?.mayMutated ?? mutated,
    })
    switch (op.kind) {
      case "step":
        work.push([op.next, dirty || op.changes, mutated ?? op.mutatesParam])
        break
      case "fork":
        for (const choice of op.choices) work.push([choice, dirty, mutated])
        break
      case "throw":
        break
      case "fallthrough":
      case "open":
        result.open = true
        break
      case "return":
        break
    }
  }
  for (const [op, state] of seen) {
    if (op.kind === "return") {
      result.exits.push({
        node: op.node,
        guard: op.guard,
        fresh: op.fresh,
        changed: state.dirty || op.changes,
        returnsParam: op.returnsParam,
        ...(state.mayMutated !== undefined ? { mutatedParam: state.mayMutated } : {}),
      })
    }
  }
  return result
}

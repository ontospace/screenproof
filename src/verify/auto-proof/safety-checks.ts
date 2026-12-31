// Path-sensitive CFG walker orchestrating auto-proof checks across statements and functions.
import { unwrapExpr, type TsExpression, type TsNode, type TsStatement } from "../ast-utils"
import { addSafetyFinding, checkSafetyExpr, type SafetyCheckCtx } from "./expr-checks"
import { addFactStr, applyGuard, cloneState, emptyState, mergeBranchInto, nullableType, stmtExits, type PathState } from "./path-state"
import { buildSmtQuery, evalConstExpr, exprToSmt, isPredFormula, isPureSmt, isZeroVal, runAutoProofSmt, symKey, type SmtEnv } from "./smt-encode"
import { analyzeForLoop } from "./synth"

export type { SafetyCheckCtx } from "./expr-checks"

/** Run path-sensitive AST + Z3 checks for rules 1, 2, 3, 5, and 6 on one file. */
export const checkFileSafety = async (ctx: SafetyCheckCtx): Promise<void> => {
  const { ts, sf } = ctx

  const bindVar = (name: string, init: TsExpression | undefined, state: PathState): void => {
    state.consts.delete(name)
    if (init === undefined) return
    const u = unwrapExpr(ts, init)
    const c = evalConstExpr(ts, u, state.consts, ctx.summaries)
    if (c !== undefined) state.consts.set(name, c)
    if (isZeroVal(c)) {
      state.maybeZero.add(name)
      state.nonZero.delete(name)
    } else if (typeof c === "number" && c !== 0) {
      state.nonZero.add(name)
      state.maybeZero.delete(name)
    }
    if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && /^(?:exec|match)$/.test(u.expression.name.text)) {
      state.regexMatches.add(name)
      state.nullMaybe.add(name)
      state.nonNull.delete(name)
    } else if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && u.expression.name.text === "split") {
      state.nonEmpty.add(name)
      state.possiblyEmpty.delete(name)
    } else if (ts.isArrayLiteralExpression(u)) {
      state.arrayLengths.set(name, u.elements.length)
      if (u.elements.length === 0) {
        state.possiblyEmpty.add(name)
        state.nonEmpty.delete(name)
      } else {
        state.nonEmpty.add(name)
        state.possiblyEmpty.delete(name)
      }
    }
    if (u.kind === ts.SyntaxKind.NullKeyword) {
      state.nullMaybe.add(name)
      state.nonNull.delete(name)
    } else if (ts.isIdentifier(u) && u.text === "undefined") {
      state.undefMaybe.add(name)
      state.nonNull.delete(name)
    } else if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && /^(?:get|find|findLast|pop|shift)$/.test(u.expression.name.text)) {
      state.undefMaybe.add(name)
      state.nonNull.delete(name)
    }
  }

  const invalidateLoopMutations = (root: TsNode, target: PathState, extra?: TsNode): void => {
    const clearVar = (name: string): void => {
      target.consts.delete(name)
      target.nonZero.delete(name)
      target.maybeZero.delete(name)
    }
    const visit = (n: TsNode): void => {
      if (ts.isFunctionLike(n)) return
      if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) {
        const op = unwrapExpr(ts, n.operand)
        if (ts.isIdentifier(op)) clearVar(op.text)
      } else if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
        const lhs = unwrapExpr(ts, n.left)
        if (ts.isIdentifier(lhs)) clearVar(lhs.text)
      } else if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression)) {
        const recv = symKey(ts, n.expression.expression)
        const m = n.expression.name.text
        if (recv !== undefined && /^(?:push|unshift|pop|shift|splice|clear|delete|set)$/.test(m)) {
          target.arrayLengths.delete(recv)
          target.consts.delete(recv)
          if (m === "push" || m === "unshift") target.possiblyEmpty.delete(recv)
        }
      }
      ts.forEachChild(n, visit)
    }
    visit(root)
    if (extra !== undefined) visit(extra)
  }

  const walkStmt = async (stmt: TsStatement, state: PathState): Promise<PathState> => {
    if (ctx.signal?.aborted || state.unreachable) return state
    if (ts.isBlock(stmt)) {
      let cur = state
      for (const s of stmt.statements) cur = await walkStmt(s, cur)
      return cur
    }
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (d.initializer !== undefined) await checkSafetyExpr(ctx, d.initializer, state)
        if (ts.isIdentifier(d.name)) bindVar(d.name.text, d.initializer, state)
      }
      return state
    }
    if (ts.isExpressionStatement(stmt)) {
      await checkSafetyExpr(ctx, stmt.expression, state)
      const e = unwrapExpr(ts, stmt.expression)
      if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(e.left)) bindVar(e.left.text, e.right, state)
      else if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression)) {
        const recv = symKey(ts, e.expression.expression)
        const m = e.expression.name.text
        if (recv !== undefined && m === "set" && e.arguments.length >= 2) state.hasKeys.add(`${recv}::${e.arguments[0]!.getText()}`)
        if (recv !== undefined && m === "delete" && e.arguments.length >= 1) state.hasKeys.delete(`${recv}::${e.arguments[0]!.getText()}`)
        if (recv !== undefined && m === "clear") for (const k of [...state.hasKeys]) if (k.startsWith(`${recv}::`)) state.hasKeys.delete(k)
        if (recv !== undefined && m === "push") {
          state.arrayLengths.delete(recv)
          state.nonEmpty.add(recv)
          state.possiblyEmpty.delete(recv)
        }
      }
      return state
    }
    if (ts.isReturnStatement(stmt)) {
      if (stmt.expression !== undefined) await checkSafetyExpr(ctx, stmt.expression, state)
      return { ...state, unreachable: true }
    }
    if (ts.isThrowStatement(stmt)) {
      await checkSafetyExpr(ctx, stmt.expression, state)
      return { ...state, unreachable: true }
    }
    if (ts.isIfStatement(stmt)) {
      await checkSafetyExpr(ctx, stmt.expression, state)
      let dead = false
      if (ctx.enabled.has("ts/unreachable-or-assertion-fail") && isPureSmt(ts, stmt.expression)) {
        const env: SmtEnv = { vars: new Set(), rev: new Map(), lengths: new Set() }
        const f = exprToSmt(ts, stmt.expression, env)
        if (isPredFormula(f) && env.vars.size > 0) {
          const res = await runAutoProofSmt(
            ctx,
            "ts/unreachable-or-assertion-fail",
            buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f, env }),
            new Map([...state.smtVars, ...env.rev])
          )
          if (res.status === "unsat") {
            dead = true
            addSafetyFinding(
              ctx,
              "ts/unreachable-or-assertion-fail",
              stmt.expression,
              `Branch condition \`${stmt.expression.getText(sf)}\` is provably contradictory / unreachable.`,
              "Remove the dead branch or fix the condition logic.",
              undefined,
              "smt-proved"
            )
          }
        }
      }
      const tSt = cloneState(state)
      applyGuard(ts, stmt.expression, tSt, true)
      const eSt = cloneState(state)
      applyGuard(ts, stmt.expression, eSt, false)
      const tOut = dead ? { ...tSt, unreachable: true } : await walkStmt(stmt.thenStatement, tSt)
      const eOut = stmt.elseStatement !== undefined ? await walkStmt(stmt.elseStatement, eSt) : eSt
      const tExit = stmtExits(ts, stmt.thenStatement)
      const eExit = stmt.elseStatement !== undefined && stmtExits(ts, stmt.elseStatement)
      if (tExit && eExit) return { ...state, unreachable: true }
      if (tExit) return eOut
      if (eExit) return tOut
      mergeBranchInto(state, tOut, eOut)
      return state
    }
    if (ts.isForStatement(stmt)) {
      const lSt = cloneState(state)
      invalidateLoopMutations(stmt.statement, lSt, stmt.incrementor)
      const inv = analyzeForLoop(ts, sf, stmt)
      if (inv.indexVar.length > 0 && inv.isTerminating) {
        if (inv.lowerBound !== undefined) addFactStr(ts, lSt, `${inv.indexVar} ${inv.lowerInclusive === false ? ">" : ">="} ${inv.lowerBound}`)
        if (inv.upperBound !== undefined) addFactStr(ts, lSt, `${inv.indexVar} ${inv.upperInclusive ? "<=" : "<"} ${inv.upperBound}`)
      }
      await walkStmt(stmt.statement, lSt)
      invalidateLoopMutations(stmt.statement, state, stmt.incrementor)
      return state
    }
    if (ts.isWhileStatement(stmt)) {
      const lSt = cloneState(state)
      invalidateLoopMutations(stmt.statement, lSt)
      applyGuard(ts, stmt.expression, lSt, true)
      await walkStmt(stmt.statement, lSt)
      invalidateLoopMutations(stmt.statement, state)
      return state
    }
    if (ts.isForOfStatement(stmt) || ts.isForInStatement(stmt) || ts.isDoStatement(stmt)) {
      const lSt = cloneState(state)
      invalidateLoopMutations(stmt.statement, lSt)
      await walkStmt(stmt.statement, lSt)
      invalidateLoopMutations(stmt.statement, state)
      return state
    }
    if (ts.isTryStatement(stmt)) {
      await walkStmt(stmt.tryBlock, cloneState(state))
      if (stmt.catchClause !== undefined) await walkStmt(stmt.catchClause.block, cloneState(state))
      if (stmt.finallyBlock !== undefined) await walkStmt(stmt.finallyBlock, cloneState(state))
      return state
    }
    return state
  }

  const visitTop = async (node: TsNode): Promise<void> => {
    if (ctx.signal?.aborted) return
    if (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)) {
      if (node.body === undefined) return
      const st = emptyState()
      for (const p of node.parameters) {
        if (!ts.isIdentifier(p.name)) continue
        const n = nullableType(ts, p.type)
        if (n.null) st.nullMaybe.add(p.name.text)
        if (n.undef || p.questionToken !== undefined) st.undefMaybe.add(p.name.text)
      }
      if (ts.isBlock(node.body)) await walkStmt(node.body, st)
      else await checkSafetyExpr(ctx, node.body, st)
      return
    }
    if (ts.isSourceFile(node)) {
      const top = emptyState()
      for (const s of node.statements) {
        if (ts.isFunctionDeclaration(s)) await visitTop(s)
        else if (ts.isVariableStatement(s)) {
          for (const d of s.declarationList.declarations) {
            if (d.initializer !== undefined) {
              const init = unwrapExpr(ts, d.initializer)
              if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) await visitTop(init)
              else await checkSafetyExpr(ctx, d.initializer, top)
            }
            if (ts.isIdentifier(d.name)) bindVar(d.name.text, d.initializer, top)
          }
        } else await walkStmt(s, top)
      }
      return
    }
    const kids: TsNode[] = []
    ts.forEachChild(node, (c) => kids.push(c))
    for (const k of kids) await visitTop(k)
  }
  await visitTop(sf)
}

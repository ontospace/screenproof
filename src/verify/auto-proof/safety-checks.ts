// Path-sensitive CFG walker orchestrating auto-proof checks across statements and functions.
import { unwrapExpr, type TsExpression, type TsNode, type TsStatement } from "../ast-utils"
import { bindObjectLiteralProps, clearKeyAndDependents, parseAffineExpr, pushAffineSmtEq, syncAffineZeroFacts } from "./affine"
import {
  applyCallbackElemFacts,
  applyCollectionInitFacts,
  applyCondAssignments,
  applyForOfElemFacts,
  applyTupleTypeFacts,
  bindAliasFromKey,
  bindDestructuredPattern,
  copySafeOuterHasKeys,
  recordImpliedNonNull,
  unwrapFreeze,
} from "./bind-helpers"
import { addSafetyFinding, checkSafetyExpr, type SafetyCheckCtx } from "./expr-checks"
import { collectSafeStrideAccessKeys, dropSafeStrideFindings } from "./loop-patterns"
import { evalLoopLowBound } from "./mutation-guards"
import {
  applyExprMutations,
  collectClosureMutatedVars,
  extractRequiresPreconditions,
  hasCallLike,
  invalidateClosureMutated,
  invalidateLoopMutations,
  isDeclGuardedByNext,
  isProvedNonNullExpr,
} from "./mutations"
import {
  addFactStr,
  applyGuard,
  cloneState,
  emptyState,
  extractOptionalProps,
  extractSmtSort,
  isCollectionType,
  mergeBranchInto,
  nullableType,
  stmtExits,
  type PathState,
} from "./path-state"
import { buildSmtQuery, createSmtEnv, evalConstExpr, exprToSmt, isPredFormula, isPureSmt, isZeroVal, runAutoProofSmt, symKey, toSmtSym } from "./smt-encode"
import { analyzeForLoop } from "./synth"

export type { SafetyCheckCtx } from "./expr-checks"

const isDeadStmtSkip = (ts: SafetyCheckCtx["ts"], s: TsStatement): boolean =>
  ts.isFunctionDeclaration(s) || ts.isTypeAliasDeclaration(s) || ts.isInterfaceDeclaration(s) || ts.isEmptyStatement(s)

/** Run path-sensitive AST + Z3 checks for rules 1, 2, 3, 5, and 6 on one file. */
export const checkFileSafety = async (ctx: SafetyCheckCtx): Promise<void> => {
  const { ts, sf } = ctx
  const moduleConsts = emptyState()
  const visitedFns = new Set<TsNode>()

  const bindVar = (name: string, init: TsExpression | undefined, state: PathState, isConst = false): void => {
    clearKeyAndDependents(state, name, true)
    const isClosureMut = !isConst && state.closureMutated.has(name)
    if (isClosureMut) {
      state.nonNull.delete(name)
      state.nonZero.delete(name)
      state.maybeZero.delete(name)
    }
    if (isConst) state.constVars.add(name)
    if (init === undefined) return
    const u = unwrapFreeze(ts, init)
    recordImpliedNonNull(ts, name, u, state)
    const srcKey = symKey(ts, u)
    if (srcKey !== undefined) {
      bindAliasFromKey(state, name, srcKey, isClosureMut)
    } else if (!isClosureMut) {
      const aff = parseAffineExpr(ts, u, state, ctx.summaries)
      if (aff !== undefined) {
        if (aff.offset === 0) {
          if (aff.base !== name) state.aliases.set(name, aff.base)
        } else {
          state.affine.set(name, aff)
          syncAffineZeroFacts(state, name, aff)
          pushAffineSmtEq(state, name, aff)
        }
      }
    }
    const c = evalConstExpr(ts, u, state.consts, ctx.summaries)
    if (typeof c === "boolean") state.smtTypes.set(toSmtSym(name), "Bool")
    if (!isClosureMut) {
      if (c !== undefined) state.consts.set(name, c)
      if (isZeroVal(c)) {
        state.maybeZero.add(name)
        state.nonZero.delete(name)
      } else if (typeof c === "number" && c !== 0) {
        state.nonZero.add(name)
        state.maybeZero.delete(name)
      } else if (ts.isBinaryExpression(u) && (u.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken || u.operatorToken.kind === ts.SyntaxKind.BarBarToken)) {
        const rv = evalConstExpr(ts, u.right, state.consts, ctx.summaries)
        if (isZeroVal(rv)) {
          state.maybeZero.add(name)
          state.nonZero.delete(name)
        }
      } else if (ts.isConditionalExpression(u)) {
        const tv = evalConstExpr(ts, u.whenTrue, state.consts, ctx.summaries)
        const fv = evalConstExpr(ts, u.whenFalse, state.consts, ctx.summaries)
        if (isZeroVal(tv) || isZeroVal(fv)) {
          state.maybeZero.add(name)
          state.nonZero.delete(name)
        }
      }
    }
    if (ts.isObjectLiteralExpression(u)) {
      bindObjectLiteralProps(ts, name, u, (fieldKey, fieldInit) => bindVar(fieldKey, fieldInit, state, false))
    }
    applyCollectionInitFacts(ts, sf, name, u, state, ctx.summaries)
    if (u.kind === ts.SyntaxKind.NullKeyword) {
      state.nullMaybe.add(name)
      state.nonNull.delete(name)
    } else if (ts.isIdentifier(u) && u.text === "undefined") {
      state.undefMaybe.add(name)
      state.nonNull.delete(name)
    } else if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && /^(?:get|find|findLast|pop|shift)$/.test(u.expression.name.text)) {
      state.undefMaybe.add(name)
      state.nonNull.delete(name)
    } else if (isProvedNonNullExpr(ts, u, state, ctx.summaries)) {
      if (!isClosureMut) state.nonNull.add(name)
      state.nullMaybe.delete(name)
      state.undefMaybe.delete(name)
    } else if (srcKey === undefined) {
      state.nonNull.delete(name)
      const declNull = state.declaredNullable.get(name)
      if (declNull !== undefined) {
        if (declNull.null) state.nullMaybe.add(name)
        if (declNull.undef) state.undefMaybe.add(name)
      }
    }
  }

  const callsAlwaysThrows = (stmt: TsStatement): boolean => {
    if (!ts.isExpressionStatement(stmt)) return false
    const e = unwrapExpr(ts, stmt.expression)
    return ts.isCallExpression(e) && ts.isIdentifier(e.expression) && ctx.summaries.get(e.expression.text)?.alwaysThrows === true
  }

  const checkNestedFn = async (fn: import("typescript").FunctionLikeDeclaration, outerState: PathState): Promise<void> => {
    if (visitedFns.has(fn) || fn.body === undefined) return
    visitedFns.add(fn)
    const child = emptyState()
    for (const v of collectClosureMutatedVars(ts, fn.body)) child.closureMutated.add(v)
    for (const name of outerState.constVars) {
      child.constVars.add(name)
      if (outerState.consts.has(name)) child.consts.set(name, outerState.consts.get(name)!)
      if (outerState.knownCollections.has(name)) child.knownCollections.add(name)
      if (outerState.arrayLengths.has(name)) child.arrayLengths.set(name, outerState.arrayLengths.get(name)!)
      if (outerState.minLengths.has(name)) child.minLengths.set(name, outerState.minLengths.get(name)!)
      if (outerState.elemMinLengths.has(name)) child.elemMinLengths.set(name, outerState.elemMinLengths.get(name)!)
      if (outerState.regexPatterns.has(name)) child.regexPatterns.set(name, outerState.regexPatterns.get(name)!)
      if (outerState.groupByKeys.has(name)) child.groupByKeys.set(name, outerState.groupByKeys.get(name)!)
      if (outerState.nonEmpty.has(name)) child.nonEmpty.add(name)
      if (outerState.nonNull.has(name)) child.nonNull.add(name)
      if (outerState.nonZero.has(name)) child.nonZero.add(name)
    }
    copySafeOuterHasKeys(ts, fn.body, outerState, child)
    applyCallbackElemFacts(ts, fn, outerState, child)
    for (const p of fn.parameters) {
      if (!ts.isIdentifier(p.name)) continue
      const n = nullableType(ts, p.type)
      if (n.null) child.nullMaybe.add(p.name.text)
      if (n.undef || p.questionToken !== undefined) child.undefMaybe.add(p.name.text)
      if (n.null || n.undef || p.questionToken !== undefined) {
        child.declaredNullable.set(p.name.text, { null: n.null, undef: n.undef || p.questionToken !== undefined })
      }
      if (isCollectionType(ts, p.type)) child.knownCollections.add(p.name.text)
      applyTupleTypeFacts(ts, p.name.text, p.type, child)
      const sort = extractSmtSort(ts, p.type)
      if (sort !== undefined) child.smtTypes.set(toSmtSym(p.name.text), sort)
      const opts = extractOptionalProps(ts, p.type)
      if (opts.size > 0) child.optionalProps.set(p.name.text, opts)
    }
    for (const req of extractRequiresPreconditions(ts, sf, fn)) addFactStr(ts, child, req)
    if (ts.isBlock(fn.body)) await walkStmt(fn.body, child)
    else await checkSafetyExpr(scopedCtx, fn.body, child)
  }

  const scopedCtx: SafetyCheckCtx = { ...ctx, checkNestedFn }

  const walkStmt = async (stmt: TsStatement, state: PathState): Promise<PathState> => {
    if (ctx.signal?.aborted || state.unreachable) return state
    if (ts.isBlock(stmt)) {
      let cur = state
      let warnedDead = false
      for (let si = 0; si < stmt.statements.length; si += 1) {
        const s = stmt.statements[si]!
        if (cur.unreachable) {
          if (!warnedDead && !isDeadStmtSkip(ts, s) && ctx.enabled.has("ts/unreachable-or-assertion-fail")) {
            warnedDead = true
            addSafetyFinding(
              scopedCtx,
              "ts/unreachable-or-assertion-fail",
              s,
              `Unreachable statement \`${s.getText(sf).split("\n")[0]?.trim()}\`.`,
              "Remove the dead code after return/throw."
            )
          }
          continue
        }
        if (ctx.enabled.has("ts/unreachable-or-assertion-fail") && cur.smtConds.length > 0 && ts.isReturnStatement(s)) {
          const satCheck = await runAutoProofSmt(
            scopedCtx,
            "ts/unreachable-or-assertion-fail",
            buildSmtQuery(cur.smtConds, cur.smtVars, cur.smtLengths, undefined, cur.smtTypes),
            cur.smtVars
          )
          if (satCheck.status === "unsat") {
            addSafetyFinding(
              scopedCtx,
              "ts/unreachable-or-assertion-fail",
              s,
              `Unreachable statement \`${s.getText(sf).split("\n")[0]?.trim()}\`: preceding guards are exhaustive.`,
              "Remove the dead fallback branch or simplify the conditions.",
              undefined,
              "smt-proved"
            )
            return { ...cur, unreachable: true }
          }
        }
        if (ts.isVariableStatement(s) && s.declarationList.declarations.length === 1) {
          const d = s.declarationList.declarations[0]!
          if (
            ts.isIdentifier(d.name) &&
            d.initializer !== undefined &&
            ts.isElementAccessExpression(unwrapExpr(ts, d.initializer)) &&
            isDeclGuardedByNext(ts, stmt.statements, si, d.name.text)
          ) {
            bindVar(d.name.text, d.initializer, cur, (s.declarationList.flags & ts.NodeFlags.Const) !== 0)
            continue
          }
        }
        cur = await walkStmt(s, cur)
      }
      return cur
    }
    if (ts.isVariableStatement(stmt)) {
      const isConst = (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0
      for (const d of stmt.declarationList.declarations) {
        if (d.initializer !== undefined) {
          await checkSafetyExpr(scopedCtx, d.initializer, state)
          applyExprMutations(ts, d.initializer, state, ctx.summaries)
          if (state.closureMutated.size > 0 && hasCallLike(ts, d.initializer)) invalidateClosureMutated(state)
        }
        if (ts.isIdentifier(d.name)) {
          if (isCollectionType(ts, d.type)) state.knownCollections.add(d.name.text)
          applyTupleTypeFacts(ts, d.name.text, d.type, state)
          const declN = nullableType(ts, d.type)
          if (declN.null || declN.undef) state.declaredNullable.set(d.name.text, declN)
          const sort = extractSmtSort(ts, d.type)
          if (sort !== undefined) state.smtTypes.set(toSmtSym(d.name.text), sort)
          const opts = extractOptionalProps(ts, d.type)
          if (opts.size > 0) state.optionalProps.set(d.name.text, opts)
          bindVar(d.name.text, d.initializer, state, isConst)
        } else if (ts.isObjectBindingPattern(d.name)) {
          bindDestructuredPattern(ts, d.name, d.initializer, state)
        }
      }
      return state
    }
    if (ts.isExpressionStatement(stmt)) {
      await checkSafetyExpr(scopedCtx, stmt.expression, state)
      const e = unwrapExpr(ts, stmt.expression)
      const lhsKey = ts.isBinaryExpression(e) ? symKey(ts, e.left) : undefined
      if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken && lhsKey !== undefined) {
        applyExprMutations(ts, lhsKey.endsWith(".length") ? e : e.right, state, ctx.summaries)
        if (state.closureMutated.size > 0 && hasCallLike(ts, e.right)) invalidateClosureMutated(state)
        bindVar(lhsKey, e.right, state, false)
      } else {
        applyExprMutations(ts, e, state, ctx.summaries)
        if (ts.isBinaryExpression(e) && e.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && e.operatorToken.kind <= ts.SyntaxKind.LastAssignment && lhsKey !== undefined) {
          clearKeyAndDependents(state, lhsKey)
        } else if (
          (ts.isPrefixUnaryExpression(e) || ts.isPostfixUnaryExpression(e)) &&
          (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)
        ) {
          const uk = symKey(ts, e.operand)
          if (uk !== undefined) clearKeyAndDependents(state, uk)
        }
        if (state.closureMutated.size > 0 && hasCallLike(ts, e)) invalidateClosureMutated(state)
      }
      if (callsAlwaysThrows(stmt)) return { ...state, unreachable: true }
      return state
    }
    if (ts.isReturnStatement(stmt)) {
      if (stmt.expression !== undefined) await checkSafetyExpr(scopedCtx, stmt.expression, state)
      return { ...state, unreachable: true }
    }
    if (ts.isThrowStatement(stmt)) {
      await checkSafetyExpr(scopedCtx, stmt.expression, state)
      return { ...state, unreachable: true }
    }
    if (ts.isIfStatement(stmt)) {
      await checkSafetyExpr(scopedCtx, stmt.expression, state)
      applyExprMutations(ts, stmt.expression, state, ctx.summaries)
      if (state.closureMutated.size > 0 && hasCallLike(ts, stmt.expression)) invalidateClosureMutated(state)
      let deadThen = false
      let deadElse = false
      const condVal = evalConstExpr(ts, stmt.expression, state.consts, ctx.summaries)
      if (ctx.enabled.has("ts/unreachable-or-assertion-fail")) {
        if (condVal === false || condVal === 0 || condVal === "" || condVal === null) {
          deadThen = true
          addSafetyFinding(
            scopedCtx,
            "ts/unreachable-or-assertion-fail",
            stmt.expression,
            `Branch condition \`${stmt.expression.getText(sf)}\` is always falsy / unreachable.`,
            "Remove the dead branch or fix the condition logic."
          )
        } else if (condVal === true && stmt.elseStatement !== undefined) {
          deadElse = true
          addSafetyFinding(
            scopedCtx,
            "ts/unreachable-or-assertion-fail",
            stmt.elseStatement,
            `Else branch for constant truthy \`${stmt.expression.getText(sf)}\` is unreachable.`,
            "Remove the dead else branch."
          )
        } else if (isPureSmt(ts, stmt.expression)) {
          const env = createSmtEnv(state.knownCollections, state.smtTypes)
          const f = exprToSmt(ts, stmt.expression, env)
          if (isPredFormula(f) || (f !== undefined && env.vars.has(f) && env.types.get(f) === "Bool")) {
            const res = await runAutoProofSmt(
              scopedCtx,
              "ts/unreachable-or-assertion-fail",
              buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f: f!, env }, state.smtTypes),
              new Map([...state.smtVars, ...env.rev])
            )
            if (res.status === "unsat") {
              deadThen = true
              addSafetyFinding(
                scopedCtx,
                "ts/unreachable-or-assertion-fail",
                stmt.expression,
                `Branch condition \`${stmt.expression.getText(sf)}\` is provably contradictory / unreachable.`,
                "Remove the dead branch or fix the condition logic.",
                undefined,
                "smt-proved"
              )
            } else if (stmt.elseStatement !== undefined && state.smtConds.length > 0) {
              const eRes = await runAutoProofSmt(
                scopedCtx,
                "ts/unreachable-or-assertion-fail",
                buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f: `(not ${f!})`, env }, state.smtTypes),
                new Map([...state.smtVars, ...env.rev])
              )
              if (eRes.status === "unsat") {
                deadElse = true
                addSafetyFinding(
                  scopedCtx,
                  "ts/unreachable-or-assertion-fail",
                  stmt.elseStatement,
                  `Else branch for \`${stmt.expression.getText(sf)}\` is provably contradictory / unreachable.`,
                  "Remove the dead else branch or simplify the conditions.",
                  undefined,
                  "smt-proved"
                )
              }
            }
          }
        }
      }
      const tSt = cloneState(state)
      applyCondAssignments(ts, sf, stmt.expression, tSt, ctx.summaries, true)
      applyGuard(ts, stmt.expression, tSt, true)
      const eSt = cloneState(state)
      applyCondAssignments(ts, sf, stmt.expression, eSt, ctx.summaries, false)
      applyGuard(ts, stmt.expression, eSt, false)
      const tOut = deadThen ? { ...tSt, unreachable: true } : await walkStmt(stmt.thenStatement, tSt)
      const eOut = stmt.elseStatement !== undefined ? (deadElse ? { ...eSt, unreachable: true } : await walkStmt(stmt.elseStatement, eSt)) : eSt
      const tExit = deadThen || stmtExits(ts, stmt.thenStatement) || tOut.unreachable
      const eExit = deadElse || (stmt.elseStatement !== undefined && (stmtExits(ts, stmt.elseStatement) || eOut.unreachable))
      if (tExit && eExit) return { ...state, unreachable: true }
      if (tExit) return eOut
      if (eExit) return tOut
      mergeBranchInto(state, tOut, eOut)
      return state
    }
    if (ts.isForStatement(stmt)) {
      const lSt = cloneState(state)
      invalidateLoopMutations(ts, stmt.statement, lSt, stmt.incrementor)
      if (stmt.condition !== undefined) applyCondAssignments(ts, sf, stmt.condition, lSt, ctx.summaries, true)
      const inv = analyzeForLoop(ts, sf, stmt, lSt.consts)
      if (inv.indexVar.length > 0 && inv.step !== undefined) lSt.loopSteps.set(inv.indexVar, Math.abs(inv.step))
      if (inv.indexVar.length > 0 && inv.isTerminating && !inv.bodyMutated && !inv.collectionMutated) {
        if (inv.lowerBound !== undefined) addFactStr(ts, lSt, `${inv.indexVar} ${inv.lowerInclusive === false ? ">" : ">="} ${inv.lowerBound}`)
        if (inv.upperBound !== undefined) {
          addFactStr(ts, lSt, `${inv.indexVar} ${inv.upperInclusive ? "<=" : "<"} ${inv.upperBound}`)
          const lowVal = inv.lowerBound !== undefined ? evalLoopLowBound(ts, inv.lowerBound, lSt.consts) : undefined
          const lm = /^((?:[A-Za-z_]\w*\.)*[A-Za-z_]\w*\.length)$/.exec(inv.upperBound.trim())
          if (lowVal !== undefined && lm?.[1] !== undefined) {
            const minLen = inv.upperInclusive ? lowVal : lowVal + 1
            if (minLen >= 1) addFactStr(ts, lSt, `${lm[1]} >= ${minLen}`)
          }
        }
      }
      const safeStrideKeys = collectSafeStrideAccessKeys(ts, sf, stmt, inv, ctx.filePath, lSt.consts)
      const prevLen = ctx.findings.length
      await walkStmt(stmt.statement, lSt)
      dropSafeStrideFindings(ctx.findings, prevLen, safeStrideKeys)
      invalidateLoopMutations(ts, stmt.statement, state, stmt.incrementor)
      return state
    }
    if (ts.isWhileStatement(stmt)) {
      const lSt = cloneState(state)
      invalidateLoopMutations(ts, stmt.statement, lSt)
      applyCondAssignments(ts, sf, stmt.expression, lSt, ctx.summaries, true)
      applyGuard(ts, stmt.expression, lSt, true)
      await walkStmt(stmt.statement, lSt)
      invalidateLoopMutations(ts, stmt.statement, state)
      return state
    }
    if (ts.isForOfStatement(stmt) || ts.isForInStatement(stmt) || ts.isDoStatement(stmt)) {
      const lSt = cloneState(state)
      invalidateLoopMutations(ts, stmt.statement, lSt)
      if (ts.isForOfStatement(stmt)) applyForOfElemFacts(ts, stmt, state, lSt)
      await walkStmt(stmt.statement, lSt)
      invalidateLoopMutations(ts, stmt.statement, state)
      return state
    }
    if (ts.isTryStatement(stmt)) {
      const tOut = await walkStmt(stmt.tryBlock, cloneState(state))
      if (stmt.catchClause !== undefined) {
        const cIn = cloneState(state)
        invalidateLoopMutations(ts, stmt.tryBlock, cIn)
        const cOut = await walkStmt(stmt.catchClause.block, cIn)
        mergeBranchInto(state, tOut, cOut)
      } else mergeBranchInto(state, state, tOut)
      if (stmt.finallyBlock !== undefined) return await walkStmt(stmt.finallyBlock, state)
      return state
    }
    return state
  }

  const visitTop = async (node: TsNode): Promise<void> => {
    if (ctx.signal?.aborted) return
    if (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)) {
      await checkNestedFn(node, moduleConsts)
      return
    }
    if (ts.isSourceFile(node)) {
      // Pass 1: collect module-level const arrays & scalar consts, and apply top-level mutations sequentially.
      for (const s of node.statements) {
        if (ts.isVariableStatement(s) && (s.declarationList.flags & ts.NodeFlags.Const) !== 0) {
          for (const d of s.declarationList.declarations) {
            if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
            if (isCollectionType(ts, d.type)) moduleConsts.knownCollections.add(d.name.text)
            applyTupleTypeFacts(ts, d.name.text, d.type, moduleConsts)
            const init = unwrapExpr(ts, d.initializer)
            if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) continue
            bindVar(d.name.text, d.initializer, moduleConsts, true)
          }
        } else if (ts.isExpressionStatement(s)) {
          applyExprMutations(ts, s.expression, moduleConsts, ctx.summaries)
        }
      }
      // Pass 2: verify function bodies and top-level executable statements.
      const top = cloneState(moduleConsts)
      for (const v of collectClosureMutatedVars(ts, node)) top.closureMutated.add(v)
      for (const s of node.statements) {
        if (ts.isFunctionDeclaration(s)) await visitTop(s)
        else if (ts.isVariableStatement(s)) {
          for (const d of s.declarationList.declarations) {
            if (d.initializer !== undefined) {
              const init = unwrapExpr(ts, d.initializer)
              if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) await visitTop(init)
              else {
                await checkSafetyExpr(scopedCtx, d.initializer, top)
                applyExprMutations(ts, d.initializer, top, ctx.summaries)
              }
            }
            if (ts.isIdentifier(d.name)) bindVar(d.name.text, d.initializer, top, (s.declarationList.flags & ts.NodeFlags.Const) !== 0)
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

// Per-expression AST + Z3 QF_LIA/QF_LIRA safety checks for rules 1, 2, 3, 5, and 6.
import type { ReceiptClaim, ReceiptFinding, TrustBoundaryItem } from "../../receipt"
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import type { VcCache } from "../cache"
import { checkAffineBounds } from "./affine"
import { checkOverflowAndNan, type NumCheckReport } from "./expr-checks-num"
import { exprMaybeZero, isElementAccessTruthinessGuard, isOptOrNullishIndexed, parseIdentPlusOffset, parseLenMinusOffset } from "./mutations"
import { applyGuard, cloneState, type PathState } from "./path-state"
import {
  buildSmtQuery,
  canonKey,
  createSmtEnv,
  evalConstExpr,
  exprToSmt,
  isOptionalChain,
  isPredFormula,
  isPureSmt,
  isZeroVal,
  runAutoProofSmt,
  symKey,
  toSmtSym,
} from "./smt-encode"
import type { AutoProofRuleId, FunctionSummary } from "./types"

export interface SafetyCheckCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly filePath: string
  readonly enabled: ReadonlySet<string>
  readonly skipSmt: boolean
  readonly smtTimeoutMs?: number
  readonly cache?: VcCache
  readonly signal?: AbortSignal
  readonly summaries: ReadonlyMap<string, FunctionSummary>
  readonly findings: ReceiptFinding[]
  readonly proved: ReceiptClaim[]
  readonly trustBoundary: TrustBoundaryItem[]
  readonly coveredRuleIds: Set<string>
  readonly reportedKeys: Set<string>
  readonly checkNestedFn?: (fn: import("typescript").FunctionLikeDeclaration, outerState: PathState) => Promise<void>
}

const locOf = (sf: TsSourceFile, node: TsNode) => {
  const lc = sf.getLineAndCharacterOfPosition(node.getStart(sf))
  return { line: lc.line + 1, column: lc.character + 1 }
}

export const addSafetyFinding = (
  ctx: SafetyCheckCtx,
  code: AutoProofRuleId,
  node: TsNode,
  message: string,
  remediation: string,
  ce?: string,
  level: "smt-proved" | "static-ir-proved" = "static-ir-proved"
): void => {
  if (!ctx.enabled.has(code)) return
  const { line, column } = locOf(ctx.sf, node)
  const key = `${code}:${ctx.filePath}:${line}:${column}`
  if (ctx.reportedKeys.has(key)) return
  ctx.reportedKeys.add(key)
  ctx.coveredRuleIds.add(code)
  ctx.findings.push({
    severity: "error",
    code,
    location: `${ctx.filePath}:${line}`,
    column,
    message,
    remediation,
    level,
    ...(ce !== undefined ? { counterexample: ce } : {}),
  })
}

const addProved = (ctx: SafetyCheckCtx, code: AutoProofRuleId, node: TsNode, prop: string, detail: string, level: "smt-proved" | "static-ir-proved" = "smt-proved"): void => {
  if (!ctx.enabled.has(code)) return
  ctx.coveredRuleIds.add(code)
  ctx.proved.push({ subject: `${ctx.filePath}:${locOf(ctx.sf, node).line}`, property: `${code}: ${prop}`, level, detail })
}

const addInconclusive = (ctx: SafetyCheckCtx, code: AutoProofRuleId, node: TsNode, status: string): void => {
  if (!ctx.enabled.has(code)) return
  const { line, column } = locOf(ctx.sf, node)
  const key = `${code}:inc:${ctx.filePath}:${line}:${column}`
  if (ctx.reportedKeys.has(key)) return
  ctx.reportedKeys.add(key)
  ctx.coveredRuleIds.add(code)
  ctx.findings.push({ severity: "inconclusive", code, location: `${ctx.filePath}:${line}`, column, message: `SMT check ${status} for ${code}.` })
}

const numReport: NumCheckReport = { addFinding: addSafetyFinding, addProved }

const isComparedToStringLiteral = (ts: TsModule, node: TsNode): boolean => {
  let cur: TsNode = node
  while (cur.parent !== undefined && ts.isParenthesizedExpression(cur.parent)) cur = cur.parent
  const p = cur.parent
  if (p === undefined || !ts.isBinaryExpression(p)) return false
  const op = p.operatorToken.kind
  if (
    op !== ts.SyntaxKind.EqualsEqualsEqualsToken &&
    op !== ts.SyntaxKind.ExclamationEqualsEqualsToken &&
    op !== ts.SyntaxKind.EqualsEqualsToken &&
    op !== ts.SyntaxKind.ExclamationEqualsToken
  ) {
    return false
  }
  const other = unwrapExpr(ts, p.left === cur ? p.right : p.left)
  return ts.isStringLiteral(other) || ts.isNoSubstitutionTemplateLiteral(other)
}

const checkDivByZero = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState): Promise<void> => {
  const { ts, sf } = ctx
  if (
    !ctx.enabled.has("ts/div-by-zero") ||
    !ts.isBinaryExpression(u) ||
    ![ts.SyntaxKind.SlashToken, ts.SyntaxKind.PercentToken, ts.SyntaxKind.SlashEqualsToken, ts.SyntaxKind.PercentEqualsToken].includes(u.operatorToken.kind)
  ) {
    return
  }
  const lC = evalConstExpr(ts, u.left, state.consts, ctx.summaries)
  const rC = evalConstExpr(ts, u.right, state.consts, ctx.summaries)
  const rK = symKey(ts, u.right)
  const rRoot = rK !== undefined ? (state.aliases.get(rK) ?? rK) : undefined
  if (isZeroVal(lC) && isZeroVal(rC)) return
  if (isZeroVal(rC)) {
    addSafetyFinding(
      ctx,
      "ts/div-by-zero",
      u,
      `Division or modulo by zero in \`${u.getText(sf)}\`.`,
      "Ensure the divisor is non-zero before dividing.",
      `${u.right.getText(sf)} = 0`
    )
  } else if (rK !== undefined && state.nonZero.has(rK)) {
    addProved(ctx, "ts/div-by-zero", u, `${rK} !== 0`, "Dominating guard guarantees non-zero divisor.", "static-ir-proved")
  } else if (rK !== undefined && (state.maybeZero.has(rK) || (rRoot !== undefined && state.maybeZero.has(rRoot)))) {
    const checkSym = state.maybeZero.has(rK) ? rK : rRoot!
    const env = createSmtEnv(state.knownCollections, state.smtTypes)
    const rSmt = exprToSmt(ts, u.right, env)
    if (rSmt !== undefined && state.smtConds.length > 0 && state.maybeZero.has(rK)) {
      const res = await runAutoProofSmt(
        ctx,
        "ts/div-by-zero",
        buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f: `(= ${rSmt} 0)`, env }, state.smtTypes),
        new Map([...state.smtVars, ...env.rev])
      )
      if (res.status === "sat") {
        addSafetyFinding(
          ctx,
          "ts/div-by-zero",
          u,
          `Divisor \`${rK}\` can be 0 on this path in \`${u.getText(sf)}\`.`,
          `Guard \`if (${rK} === 0)\` (or use \`${rK} > 0\`) before dividing.`,
          res.humanCe ?? `${rK} = 0`,
          "smt-proved"
        )
      } else if (res.status === "unsat") {
        addProved(ctx, "ts/div-by-zero", u, `${rK} !== 0`, "Z3 QF_LIA proved divisor cannot be zero.")
      } else {
        addInconclusive(ctx, "ts/div-by-zero", u, res.status)
      }
    } else {
      addSafetyFinding(
        ctx,
        "ts/div-by-zero",
        u,
        `Divisor \`${rK}\`${checkSym !== rK ? ` (alias of \`${checkSym}\`)` : ""} can be 0 on this path in \`${u.getText(sf)}\`.`,
        `Guard \`if (${checkSym} === 0)\` before dividing.`,
        `${checkSym} = 0`
      )
    }
  } else if (rRoot !== undefined && rRoot !== rK && state.nonZero.has(rRoot)) {
    addProved(ctx, "ts/div-by-zero", u, `${rK} !== 0`, `Alias of non-zero \`${rRoot}\`.`, "static-ir-proved")
  } else if (exprMaybeZero(ts, u.right, state, ctx.summaries)) {
    const divText = u.right.getText(sf)
    addSafetyFinding(
      ctx,
      "ts/div-by-zero",
      u,
      `Divisor \`${divText}\` can be 0 on this path in \`${u.getText(sf)}\`.`,
      `Guard \`${divText} !== 0\` before dividing.`,
      `${divText} = 0`
    )
  }
}

const checkBounds = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState): Promise<void> => {
  const { ts, sf } = ctx
  if (!ctx.enabled.has("ts/bounds-out-of-range")) return
  if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression) && u.expression.name.text === "slice" && u.arguments.length === 2) {
    const s = evalConstExpr(ts, u.arguments[0]!, state.consts, ctx.summaries)
    const e = evalConstExpr(ts, u.arguments[1]!, state.consts, ctx.summaries)
    if (typeof s === "number" && typeof e === "number" && s >= 0 && e >= 0 && s > e) {
      addSafetyFinding(
        ctx,
        "ts/bounds-out-of-range",
        u,
        `Inverted slice range \`${u.getText(sf)}\` (${s} > ${e}) always returns empty.`,
        "Swap start and end arguments or verify range bounds.",
        `start = ${s}, end = ${e}`
      )
    }
  }
  if (!ts.isElementAccessExpression(u) || u.argumentExpression === undefined) return
  if (isOptOrNullishIndexed(ts, u) || isElementAccessTruthinessGuard(ts, u)) return
  const tK = symKey(ts, u.expression)
  const iC = evalConstExpr(ts, u.argumentExpression, state.consts, ctx.summaries)
  const iK = symKey(ts, u.argumentExpression)
  const lK = tK !== undefined ? `${tK}.length` : undefined
  if (typeof iC === "number" && Number.isFinite(iC)) {
    const knownLen = tK !== undefined ? state.arrayLengths.get(tK) : undefined
    if (iC < 0) addSafetyFinding(ctx, "ts/bounds-out-of-range", u, `Negative index \`${iC}\` in \`${u.getText(sf)}\`.`, "Use a non-negative index or `.at(...)`.", `index = ${iC}`)
    else if (tK !== undefined && knownLen !== undefined && iC >= knownLen) {
      addSafetyFinding(
        ctx,
        "ts/bounds-out-of-range",
        u,
        `Index \`${iC}\` is out of bounds for \`${tK}\` (length ${knownLen}).`,
        `Keep index in [0, ${knownLen}).`,
        `index = ${iC}, ${tK}.length = ${knownLen}`
      )
    } else if (iC === 0 && tK !== undefined && state.possiblyEmpty.has(tK) && !state.nonEmpty.has(tK)) {
      addSafetyFinding(ctx, "ts/bounds-out-of-range", u, `Indexing \`${tK}[0]\` on a possibly empty array.`, `Return early or guard \`if (${tK}.length > 0)\`.`, `${tK}.length = 0`)
    }
    return
  }
  if (tK !== undefined) {
    const handledAffine = checkAffineBounds(ts, sf, u, tK, state, ctx.summaries, {
      addFinding: (code, node, message, remediation, ce) => addSafetyFinding(ctx, code, node, message, remediation, ce),
      addProved: (code, node, prop, detail) => addProved(ctx, code, node, prop, detail, "static-ir-proved"),
    })
    if (handledAffine) return
    const minus = parseLenMinusOffset(ts, u.argumentExpression)
    if (minus !== undefined && minus.base === tK && state.possiblyEmpty.has(tK) && !state.nonEmpty.has(tK)) {
      addSafetyFinding(
        ctx,
        "ts/bounds-out-of-range",
        u,
        `Indexing \`${u.getText(sf)}\` on a possibly empty array yields a negative index.`,
        `Guard \`if (${tK}.length >= ${minus.offset})\` before indexing.`,
        `${tK}.length = 0, index = -${minus.offset}`
      )
      return
    }
    const plus = parseIdentPlusOffset(ts, u.argumentExpression)
    if (plus !== undefined && lK !== undefined) {
      const guardedKey = `${plus.name}+${plus.offset}`
      if (state.ltBounds.get(guardedKey)?.has(lK)) {
        addProved(ctx, "ts/bounds-out-of-range", u, `${plus.name} + ${plus.offset} < ${lK}`, "Dominating guard proves offset index is within bounds.", "static-ir-proved")
        return
      }
      if (isComparedToStringLiteral(ts, u)) return
      if (state.ltBounds.get(plus.name)?.has(lK) || state.leBounds.get(plus.name)?.has(lK)) {
        const step = state.loopSteps.get(plus.name) ?? 1
        if (step > 1 || plus.offset > 0) {
          addSafetyFinding(
            ctx,
            "ts/bounds-out-of-range",
            u,
            `Offset index \`${u.argumentExpression.getText(sf)}\` can exceed \`${lK}\` in \`${u.getText(sf)}\`.`,
            `Tighten the loop bound to \`${plus.name} + ${plus.offset} < ${lK}\` or guard before indexing.`,
            `${plus.name} = ${lK} - 1, index = ${lK} + ${plus.offset - 1}`
          )
          return
        }
      }
    }
  }
  const resolvedIK = iK !== undefined ? (state.aliases.get(iK) ?? iK) : undefined
  const resolvedTK = tK !== undefined ? (state.aliases.get(tK) ?? tK) : undefined
  const resolvedLK = resolvedTK !== undefined ? `${resolvedTK}.length` : undefined
  if (
    resolvedIK !== undefined &&
    lK !== undefined &&
    (resolvedIK === lK || resolvedIK === resolvedLK || (resolvedIK.endsWith(".length") && resolvedTK === resolvedIK.slice(0, -7)))
  ) {
    const knownLen = tK !== undefined ? state.arrayLengths.get(tK) : undefined
    const witness = knownLen !== undefined ? `${tK}.length = ${knownLen}, index = ${knownLen}` : `${tK}.length = 0, index = 0`
    addSafetyFinding(
      ctx,
      "ts/bounds-out-of-range",
      u,
      `Off-by-one access \`${u.getText(sf)}\`: index equals array length.`,
      `Use \`${tK}[${tK}.length - 1]\` after checking \`${tK}.length > 0\`.`,
      witness
    )
  } else if (iK !== undefined && lK !== undefined) {
    if (state.ltBounds.get(iK)?.has(lK)) {
      addProved(ctx, "ts/bounds-out-of-range", u, `${iK} < ${lK}`, "Loop/branch invariant proves index is within bounds.", "static-ir-proved")
    } else if (state.leBounds.get(iK)?.has(lK)) {
      const env = createSmtEnv(state.knownCollections, state.smtTypes)
      const iSmt = exprToSmt(ts, u.argumentExpression, env)
      const lSmt = toSmtSym(lK)
      env.vars.add(lSmt)
      env.rev.set(lSmt, lK)
      if (tK !== undefined && state.knownCollections.has(tK)) env.lengths.add(lSmt)
      if (iSmt !== undefined && state.smtConds.length > 0) {
        const res = await runAutoProofSmt(
          ctx,
          "ts/bounds-out-of-range",
          buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f: `(or (< ${iSmt} 0) (>= ${iSmt} ${lSmt}))`, env }, state.smtTypes),
          new Map([...state.smtVars, ...env.rev])
        )
        if (res.status === "sat") {
          addSafetyFinding(
            ctx,
            "ts/bounds-out-of-range",
            u,
            `Index \`${iK}\` can reach \`${lK}\` (off-by-one) in \`${u.getText(sf)}\`.`,
            `Change \`${iK} <= ${lK}\` to \`${iK} < ${lK}\`.`,
            res.humanCe,
            "smt-proved"
          )
        } else if (res.status === "unsat") addProved(ctx, "ts/bounds-out-of-range", u, `0 <= ${iK} < ${lK}`, "Z3 QF_LIA proved index is in bounds.")
        else addInconclusive(ctx, "ts/bounds-out-of-range", u, res.status)
      } else {
        addSafetyFinding(
          ctx,
          "ts/bounds-out-of-range",
          u,
          `Index \`${iK}\` can reach \`${lK}\` (off-by-one) in \`${u.getText(sf)}\`.`,
          `Change \`${iK} <= ${lK}\` to \`${iK} < ${lK}\`.`,
          `${tK}.length = 0, ${iK} = 0`
        )
      }
    }
  }
}

const checkNonNull = (ctx: SafetyCheckCtx, expr: TsExpression, state: PathState): void => {
  const { ts, sf } = ctx
  if (!ctx.enabled.has("ts/unsafe-non-null-assertion") || !ts.isNonNullExpression(expr)) return
  const inner = unwrapExpr(ts, expr.expression)
  if (isOptionalChain(ts, inner)) {
    addSafetyFinding(
      ctx,
      "ts/unsafe-non-null-assertion",
      expr,
      `Unsafe non-null assertion on optional chain \`${inner.getText(sf)}\`.`,
      "Handle `undefined` explicitly instead of appending `!`."
    )
    return
  }
  const innerKey = symKey(ts, inner)
  if (ts.isCallExpression(inner) && ts.isPropertyAccessExpression(inner.expression)) {
    const m = inner.expression.name.text
    const recvKey = symKey(ts, inner.expression.expression)
    const firstArg = inner.arguments[0]
    if (m === "get" && firstArg !== undefined && inner.arguments.length === 1 && recvKey !== undefined && !state.hasKeys.has(`${recvKey}::${canonKey(firstArg)}`)) {
      addSafetyFinding(
        ctx,
        "ts/unsafe-non-null-assertion",
        expr,
        `Unsafe non-null assertion on \`${inner.getText(sf)}\` without dominating \`${recvKey}.has(...)\` check.`,
        `Check \`if (${recvKey}.has(key))\` or handle \`undefined\`.`
      )
    } else if (m === "find" || m === "findLast") {
      addSafetyFinding(
        ctx,
        "ts/unsafe-non-null-assertion",
        expr,
        `Unsafe non-null assertion on \`${inner.getText(sf)}\` which may return undefined.`,
        "Check `!== undefined` instead of using `!`."
      )
    } else if ((m === "pop" || m === "shift") && recvKey !== undefined && !state.nonEmpty.has(recvKey)) {
      addSafetyFinding(
        ctx,
        "ts/unsafe-non-null-assertion",
        expr,
        `Unsafe non-null assertion on \`${inner.getText(sf)}\` without dominating \`${recvKey}.length > 0\` check.`,
        `Guard with \`if (${recvKey}.length > 0)\` or \`while (${recvKey}.length > 0)\`.`
      )
    }
  } else if (ts.isElementAccessExpression(inner) && inner.argumentExpression !== undefined) {
    const arrExpr = unwrapExpr(ts, inner.expression)
    const idxC = evalConstExpr(ts, inner.argumentExpression, state.consts, ctx.summaries)
    if (ts.isIdentifier(arrExpr) && typeof idxC === "number" && Number.isInteger(idxC) && idxC >= 0) {
      const arrK = arrExpr.text
      const minLen = state.minLengths.get(arrK) ?? 0
      const exactLen = state.arrayLengths.get(arrK)
      const isOk =
        state.nonNull.has(`${arrK}[${idxC}]`) ||
        (idxC === 0
          ? state.nonEmpty.has(arrK) || minLen > 0 || (exactLen !== undefined && exactLen > 0) || (state.regexMatches.has(arrK) && state.nonNull.has(arrK))
          : minLen > idxC || (exactLen !== undefined && exactLen > idxC))
      if (!isOk) {
        addSafetyFinding(
          ctx,
          "ts/unsafe-non-null-assertion",
          expr,
          `Unsafe non-null assertion on element access \`${inner.getText(sf)}\` without dominating bounds check.`,
          "Verify index is within array bounds before asserting non-null."
        )
      }
    }
  } else if (innerKey !== undefined && !state.nonNull.has(innerKey)) {
    const dot = innerKey.indexOf(".")
    const optProp = dot > 0 && state.optionalProps.get(innerKey.slice(0, dot))?.has(innerKey.slice(dot + 1)) === true
    if (state.nullMaybe.has(innerKey) || state.undefMaybe.has(innerKey) || optProp) {
      const kind = state.nullMaybe.has(innerKey) && (state.undefMaybe.has(innerKey) || optProp) ? "null or undefined" : state.nullMaybe.has(innerKey) ? "null" : "undefined"
      addSafetyFinding(
        ctx,
        "ts/unsafe-non-null-assertion",
        expr,
        `Unsafe non-null assertion \`${innerKey}!\` when \`${innerKey}\` may still be ${kind}.`,
        `Narrow \`${innerKey}\` with \`if (${innerKey} != null)\` before use.`
      )
    }
  }
}

const checkAssertCall = async (ctx: SafetyCheckCtx, u: TsExpression, state: PathState): Promise<void> => {
  const { ts, sf } = ctx
  if (
    !ctx.enabled.has("ts/unreachable-or-assertion-fail") ||
    !ts.isCallExpression(u) ||
    u.arguments.length < 1 ||
    !/^(?:assert|invariant|console\.assert)$/.test(u.expression.getText())
  )
    return
  const cond = u.arguments[0]
  if (cond === undefined) return
  const cv = evalConstExpr(ts, cond, state.consts, ctx.summaries)
  if (cv === false || cv === 0 || cv === "") {
    addSafetyFinding(ctx, "ts/unreachable-or-assertion-fail", u, `Assertion \`${u.getText(sf)}\` always fails.`, "Fix the failing invariant or remove the unreachable assertion.")
  } else if (state.smtConds.length > 0 && isPureSmt(ts, cond)) {
    const env = createSmtEnv(state.knownCollections, state.smtTypes)
    const f = exprToSmt(ts, cond, env)
    if (isPredFormula(f)) {
      const res = await runAutoProofSmt(
        ctx,
        "ts/unreachable-or-assertion-fail",
        buildSmtQuery(state.smtConds, state.smtVars, state.smtLengths, { f, env }, state.smtTypes),
        new Map([...state.smtVars, ...env.rev])
      )
      if (res.status === "unsat") {
        addSafetyFinding(
          ctx,
          "ts/unreachable-or-assertion-fail",
          u,
          `Assertion \`${cond.getText(sf)}\` is contradicted by the enclosing path conditions.`,
          "Strengthen the guard or fix the logic before this assertion.",
          undefined,
          "smt-proved"
        )
      } else if (res.status !== "sat") {
        addInconclusive(ctx, "ts/unreachable-or-assertion-fail", u, res.status)
      }
    }
  }
}

/** Check a single expression (and its sub-expressions) against rules 1, 2, 3, 5, and 6. */
export const checkSafetyExpr = async (ctx: SafetyCheckCtx, expr: TsExpression, state: PathState): Promise<void> => {
  const { ts } = ctx
  if (ctx.signal?.aborted || state.unreachable) return
  const u = unwrapExpr(ts, expr)
  await checkOverflowAndNan(ctx, u, state, numReport)
  await checkDivByZero(ctx, u, state)
  await checkBounds(ctx, u, state)
  checkNonNull(ctx, expr, state)
  await checkAssertCall(ctx, u, state)
  if (ts.isFunctionLike(u)) {
    if (ctx.checkNestedFn !== undefined) await ctx.checkNestedFn(u, state)
    return
  }
  if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
    await checkSafetyExpr(ctx, u.left, state)
    const rhsState = cloneState(state)
    applyGuard(ts, u.left, rhsState, false)
    await checkSafetyExpr(ctx, u.right, rhsState)
    return
  }
  if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    await checkSafetyExpr(ctx, u.left, state)
    const rhsState = cloneState(state)
    applyGuard(ts, u.left, rhsState, true)
    await checkSafetyExpr(ctx, u.right, rhsState)
    return
  }
  if (ts.isConditionalExpression(u)) {
    await checkSafetyExpr(ctx, u.condition, state)
    const tState = cloneState(state)
    applyGuard(ts, u.condition, tState, true)
    await checkSafetyExpr(ctx, u.whenTrue, tState)
    const fState = cloneState(state)
    applyGuard(ts, u.condition, fState, false)
    await checkSafetyExpr(ctx, u.whenFalse, fState)
    return
  }
  const kids: TsExpression[] = []
  ts.forEachChild(u, (c) => {
    if (ts.isExpression(c)) kids.push(c)
  })
  for (const k of kids) await checkSafetyExpr(ctx, k, state)
}

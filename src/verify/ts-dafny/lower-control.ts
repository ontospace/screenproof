// Statement lowering helpers for loops, expression statements, and pure body-expression extraction.
import type { TsModule, TsStatement } from "./../ast-utils"
import type { ParsedContracts } from "./contracts"
import { lowerTsExpr, parseContractExpr, type ExprLowerCtx } from "./lower-expr"
import { isMapExpr, isSetExpr, resolveSwitchDiscriminatedVariant } from "./lower-expr-types"
import { dafnySafeName } from "./lower-stmt-helpers"
import type { TypeEnv } from "./lower-types"
import type { IrExpr, IrStmt } from "./types"

const UNSUPPORTED_MUTATION_METHODS = new Set(["sort", "splice", "fill", "copyWithin"])

export const extractLoopContracts = (
  body: TsStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  loopNode?: TsStatement
): { readonly invs: IrExpr[]; readonly decs: IrExpr[] } => {
  const invs: IrExpr[] = []
  const decs: IrExpr[] = []
  const consume = (dirs: readonly import("./types").ContractDirective[]): void => {
    for (const d of dirs) {
      if (d.kind === "invariant") {
        parsed.markRead([d])
        invs.push(parseContractExpr(d.expr, exprCtx))
      } else if (d.kind === "decreases") {
        parsed.markRead([d])
        decs.push(parseContractExpr(d.expr, exprCtx))
      }
    }
  }
  if (loopNode !== undefined) consume(parsed.forNodeLeading(loopNode))
  if (ts.isBlock(body)) consume(parsed.forBlockStart(body))
  return { invs, decs }
}

export const lowerIncrement = (expr: import("typescript").Expression, ts: TsModule, exprCtx: ExprLowerCtx): readonly IrStmt[] => {
  if ((ts.isPostfixUnaryExpression(expr) || ts.isPrefixUnaryExpression(expr)) && ts.isIdentifier(expr.operand)) {
    if (expr.operator !== ts.SyntaxKind.PlusPlusToken && expr.operator !== ts.SyntaxKind.MinusMinusToken) return []
    const name = exprCtx.localNameMap?.get(expr.operand.text) ?? expr.operand.text
    const op = expr.operator === ts.SyntaxKind.PlusPlusToken ? "+" : "-"
    return [{ kind: "assign", target: name, value: { kind: "binop", op, left: { kind: "var", name }, right: { kind: "int", value: 1 } } }]
  }
  if (ts.isBinaryExpression(expr) && ts.isIdentifier(expr.left)) {
    const name = exprCtx.localNameMap?.get(expr.left.text) ?? expr.left.text
    const k = expr.operatorToken.kind
    const rhs = lowerTsExpr(expr.right, exprCtx)
    if (k === ts.SyntaxKind.EqualsToken) return [{ kind: "assign", target: name, value: rhs }]
    const op =
      k === ts.SyntaxKind.PlusEqualsToken
        ? "+"
        : k === ts.SyntaxKind.MinusEqualsToken
          ? "-"
          : k === ts.SyntaxKind.AsteriskEqualsToken
            ? "*"
            : k === ts.SyntaxKind.SlashEqualsToken
              ? "/"
              : k === ts.SyntaxKind.PercentEqualsToken
                ? "%"
                : undefined
    if (op !== undefined) return [{ kind: "assign", target: name, value: { kind: "binop", op, left: { kind: "var", name }, right: rhs } }]
  }
  return []
}

export const lowerExprStmt = (expr: import("typescript").Expression, ts: TsModule, exprCtx: ExprLowerCtx): readonly IrStmt[] => {
  const inc = lowerIncrement(expr, ts, exprCtx)
  if (inc.length > 0) return inc
  if (ts.isBinaryExpression(expr) && expr.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
    if (ts.isElementAccessExpression(expr.left) && ts.isIdentifier(expr.left.expression)) {
      const target = exprCtx.localNameMap?.get(expr.left.expression.text) ?? expr.left.expression.text
      return [{ kind: "assign", target, index: lowerTsExpr(expr.left.argumentExpression, exprCtx), value: lowerTsExpr(expr.right, exprCtx) }]
    }
    if (ts.isPropertyAccessExpression(expr.left) && ts.isIdentifier(expr.left.expression)) {
      exprCtx.addTrustNote({
        name: expr.left.getText(),
        reason: `Property mutation "${expr.left.getText()} = ..." cannot be soundly lowered.`,
        line: exprCtx.lineOfPos(expr.getStart()),
        filePath: exprCtx.filePath,
        kind: "unsupported-stmt",
      })
      return [{ kind: "expr", expr: { kind: "raw", code: "/* unsupported-prop-assign */ __Unlowerable__" } }]
    }
  }
  if (ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)) {
    const method = expr.expression.name.text
    if (ts.isIdentifier(expr.expression.expression)) {
      const target = exprCtx.localNameMap?.get(expr.expression.expression.text) ?? expr.expression.expression.text
      const args = expr.arguments.map((a) => lowerTsExpr(a, exprCtx))
      if (method === "push") {
        return [{ kind: "assign", target, value: { kind: "binop", op: "+", left: { kind: "var", name: target }, right: { kind: "seq", elems: args } } }]
      }
      if (method === "pop") {
        const v: IrExpr = { kind: "var", name: target }
        return [
          {
            kind: "assign",
            target,
            value: {
              kind: "ternary",
              cond: { kind: "binop", op: ">", left: { kind: "len", target: v }, right: { kind: "int", value: 0 } },
              thenExpr: { kind: "raw", code: `${target}[..|${target}| - 1]` },
              elseExpr: { kind: "seq", elems: [] },
            },
          },
        ]
      }
      if (method === "shift") {
        const v: IrExpr = { kind: "var", name: target }
        return [
          {
            kind: "assign",
            target,
            value: {
              kind: "ternary",
              cond: { kind: "binop", op: ">", left: { kind: "len", target: v }, right: { kind: "int", value: 0 } },
              thenExpr: { kind: "raw", code: `${target}[1..]` },
              elseExpr: { kind: "seq", elems: [] },
            },
          },
        ]
      }
      if (method === "unshift") {
        return [{ kind: "assign", target, value: { kind: "binop", op: "+", left: { kind: "seq", elems: args }, right: { kind: "var", name: target } } }]
      }
      if (method === "set" && args.length === 2) {
        return [{ kind: "assign", target, index: args[0]!, value: args[1]! }]
      }
      if (method === "add" && args.length === 1) {
        return [{ kind: "assign", target, value: { kind: "binop", op: "+", left: { kind: "var", name: target }, right: { kind: "set", elems: [args[0]!] } } }]
      }
      if (method === "reverse" && args.length === 0) {
        exprCtx.usePrelude("SeqReverse")
        return [{ kind: "assign", target, value: { kind: "call", name: "SeqReverse", args: [{ kind: "var", name: target }] } }]
      }
      if (method === "delete" && args.length === 1) {
        const v: IrExpr = { kind: "var", name: target }
        if (isMapExpr(v, exprCtx) || isSetExpr(v, exprCtx)) {
          return [{ kind: "assign", target, value: { kind: "binop", op: "-", left: v, right: { kind: "set", elems: [args[0]!] } } }]
        }
      }
      if (method === "clear" && args.length === 0) {
        const v: IrExpr = { kind: "var", name: target }
        if (isMapExpr(v, exprCtx)) return [{ kind: "assign", target, value: { kind: "map", entries: [] } }]
        if (isSetExpr(v, exprCtx)) return [{ kind: "assign", target, value: { kind: "set", elems: [] } }]
      }
    }
    if (UNSUPPORTED_MUTATION_METHODS.has(method) || method === "delete" || method === "clear") {
      exprCtx.addTrustNote({
        name: `${expr.expression.expression.getText()}.${method}`,
        reason: `Mutating method call ".${method}(...)" cannot be soundly lowered.`,
        line: exprCtx.lineOfPos(expr.getStart()),
        filePath: exprCtx.filePath,
        kind: "unsupported-stmt",
      })
      return [{ kind: "expr", expr: { kind: "raw", code: `/* unsupported-mutation: ${method} */ __Unlowerable__` } }]
    }
  }
  return [{ kind: "expr", expr: lowerTsExpr(expr, exprCtx) }]
}

export type LowerStmtFn = (stmt: TsStatement, ts: TsModule, parsed: ParsedContracts, exprCtx: ExprLowerCtx, tempGen: () => string, env: TypeEnv) => readonly IrStmt[]

export const lowerForStmt = (
  stmt: import("typescript").ForStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: () => string,
  env: TypeEnv,
  lowerStmt: LowerStmtFn
): readonly IrStmt[] => {
  const initStmts: IrStmt[] = []
  let bodyCtx = exprCtx
  if (stmt.initializer !== undefined) {
    if (ts.isVariableDeclarationList(stmt.initializer)) {
      let nextMap: Map<string, string> | undefined
      for (const d of stmt.initializer.declarations) {
        if (ts.isIdentifier(d.name)) {
          const safe = exprCtx.allocLocal ? exprCtx.allocLocal(d.name.text) : dafnySafeName(d.name.text)
          if (safe !== d.name.text) {
            nextMap = nextMap ?? new Map(exprCtx.localNameMap)
            nextMap.set(d.name.text, safe)
          }
          initStmts.push({
            kind: "varDecl",
            name: safe,
            type: { kind: "prim", name: "int" },
            ...(d.initializer !== undefined ? { init: lowerTsExpr(d.initializer, bodyCtx) } : {}),
            mutable: true,
          })
        }
      }
      if (nextMap !== undefined) bodyCtx = { ...exprCtx, localNameMap: nextMap }
    } else {
      initStmts.push(...lowerExprStmt(stmt.initializer, ts, exprCtx))
    }
  }
  const { invs, decs } = extractLoopContracts(stmt.statement, ts, parsed, bodyCtx, stmt)
  const cond: IrExpr = stmt.condition !== undefined ? lowerTsExpr(stmt.condition, bodyCtx) : { kind: "bool", value: true }
  const body = lowerStmt(stmt.statement, ts, parsed, bodyCtx, tempGen, env)
  const step = stmt.incrementor !== undefined ? lowerIncrement(stmt.incrementor, ts, bodyCtx) : []
  return [...initStmts, { kind: "while", cond, invariants: invs, decreases: decs, body, step }]
}

export const lowerForOfStmt = (
  stmt: import("typescript").ForOfStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: () => string,
  env: TypeEnv,
  lowerStmt: LowerStmtFn
): readonly IrStmt[] => {
  const arr = lowerTsExpr(stmt.expression, exprCtx)
  const idxName = tempGen()
  const rawItem =
    ts.isVariableDeclarationList(stmt.initializer) && stmt.initializer.declarations[0] && ts.isIdentifier(stmt.initializer.declarations[0].name)
      ? stmt.initializer.declarations[0].name.text
      : tempGen()
  const itemName = exprCtx.allocLocal ? exprCtx.allocLocal(rawItem) : dafnySafeName(rawItem)
  const bodyCtx = itemName !== rawItem ? { ...exprCtx, localNameMap: new Map([...(exprCtx.localNameMap ?? []), [rawItem, itemName]]) } : exprCtx
  const { invs, decs } = extractLoopContracts(stmt.statement, ts, parsed, bodyCtx, stmt)
  const boundInv: IrExpr = {
    kind: "binop",
    op: "&&",
    left: { kind: "binop", op: "<=", left: { kind: "int", value: 0 }, right: { kind: "var", name: idxName } },
    right: { kind: "binop", op: "<=", left: { kind: "var", name: idxName }, right: { kind: "len", target: arr } },
  }
  const body: IrStmt[] = [
    { kind: "varDecl", name: itemName, init: { kind: "index", target: arr, index: { kind: "var", name: idxName } }, mutable: false },
    ...lowerStmt(stmt.statement, ts, parsed, bodyCtx, tempGen, env),
  ]
  const step: IrStmt[] = [{ kind: "assign", target: idxName, value: { kind: "binop", op: "+", left: { kind: "var", name: idxName }, right: { kind: "int", value: 1 } } }]
  return [
    { kind: "varDecl", name: idxName, type: { kind: "prim", name: "int" }, init: { kind: "int", value: 0 }, mutable: true },
    {
      kind: "while",
      cond: { kind: "binop", op: "<", left: { kind: "var", name: idxName }, right: { kind: "len", target: arr } },
      invariants: [boundInv, ...invs],
      decreases: decs,
      body,
      step,
    },
  ]
}

/** Lower a `do { body } while (cond)` loop with a boolean first-iteration flag and pre-state snapshot so `continue` targets the inner loop. */
export const lowerDoStmt = (
  stmt: import("typescript").DoStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  env: TypeEnv,
  lowerStmt: LowerStmtFn
): readonly IrStmt[] => {
  const { invs, decs } = extractLoopContracts(stmt.statement, ts, parsed, exprCtx, stmt)
  const body = lowerStmt(stmt.statement, ts, parsed, exprCtx, tempGen, env)
  const cond = lowerTsExpr(stmt.expression, exprCtx)
  const flag = tempGen("sp_do")
  const flagVar: IrExpr = { kind: "var", name: flag }
  const mutated = new Set<string>()
  const collectMut = (list: readonly IrStmt[]): void => {
    for (const s of list) {
      if (s.kind === "assign" && s.index === undefined) mutated.add(s.target)
      else if (s.kind === "block") collectMut(s.stmts)
      else if (s.kind === "if") {
        collectMut(s.thenBranch)
        if (s.elseBranch !== undefined) collectMut(s.elseBranch)
      } else if (s.kind === "while") collectMut(s.body)
    }
  }
  collectMut(body)
  const snapDecls: IrStmt[] = []
  const snapEqs: IrExpr[] = []
  for (const v of mutated) {
    const snap = tempGen("sp_do_pre")
    snapDecls.push({ kind: "varDecl", name: snap, init: { kind: "var", name: v }, mutable: false })
    snapEqs.push({ kind: "binop", op: "==", left: { kind: "var", name: v }, right: { kind: "var", name: snap } })
  }
  const loopInvs: IrExpr[] = [
    ...(snapEqs.length > 0
      ? [{ kind: "binop" as const, op: "==>" as const, left: flagVar, right: snapEqs.reduce((a, b) => ({ kind: "binop", op: "&&", left: a, right: b })) }]
      : []),
    ...invs.map((inv): IrExpr => ({ kind: "binop", op: "||", left: flagVar, right: inv })),
  ]
  const condDec: readonly IrExpr[] =
    decs.length > 0
      ? decs
      : cond.kind === "binop" && (cond.op === "<" || cond.op === "<=")
        ? [{ kind: "binop", op: "-", left: cond.right, right: cond.left }]
        : cond.kind === "binop" && (cond.op === ">" || cond.op === ">=")
          ? [{ kind: "binop", op: "-", left: cond.left, right: cond.right }]
          : []
  const loopDecs: readonly IrExpr[] =
    condDec.length > 0 ? [{ kind: "ternary", cond: flagVar, thenExpr: { kind: "int", value: 1 }, elseExpr: { kind: "int", value: 0 } }, ...condDec] : []
  return [
    ...snapDecls,
    { kind: "varDecl", name: flag, type: { kind: "prim", name: "bool" }, init: { kind: "bool", value: true }, mutable: true },
    {
      kind: "while",
      cond: { kind: "binop", op: "||", left: flagVar, right: cond },
      invariants: loopInvs,
      decreases: loopDecs,
      body: [{ kind: "assign", target: flag, value: { kind: "bool", value: false } }, ...body],
    },
  ]
}

/** Extract a pure Dafny expression from a list of return/if statements so contract-bearing helpers can emit as `function`. */
export const extractPureBodyExpr = (stmts: readonly IrStmt[]): IrExpr | undefined => {
  if (stmts.length === 0) return undefined
  const first = stmts[0]!
  if (first.kind === "return") return first.value
  if (first.kind === "if") {
    const thenVal = extractPureBodyExpr(first.thenBranch)
    if (thenVal === undefined) return undefined
    const elseStmts = first.elseBranch !== undefined && first.elseBranch.length > 0 ? first.elseBranch : stmts.slice(1)
    const elseVal = extractPureBodyExpr(elseStmts)
    if (elseVal === undefined) return undefined
    return { kind: "ternary", cond: first.cond, thenExpr: thenVal, elseExpr: elseVal }
  }
  return undefined
}

/** Check whether a switch clause ends with a terminating statement (`break`, `return`, `continue`, or `throw`). */
export const clauseTerminates = (ts: TsModule, cl: import("typescript").CaseOrDefaultClause): boolean => {
  if (cl.statements.length === 0) return false
  const last = cl.statements[cl.statements.length - 1]!
  if (ts.isBreakStatement(last) || ts.isReturnStatement(last) || ts.isContinueStatement(last) || ts.isThrowStatement(last)) return true
  if (ts.isBlock(last) && last.statements.length > 0) {
    const inner = last.statements[last.statements.length - 1]!
    return ts.isBreakStatement(inner) || ts.isReturnStatement(inner) || ts.isContinueStatement(inner) || ts.isThrowStatement(inner)
  }
  return false
}

const MAX_SWITCH_FALLTHROUGH_CLAUSES = 8

const hasNonTrailingBreak = (ts: TsModule, cl: import("typescript").CaseOrDefaultClause): boolean => {
  const trailing = cl.statements[cl.statements.length - 1]
  const allowedBreak: import("typescript").Node | undefined =
    trailing !== undefined && ts.isBreakStatement(trailing)
      ? trailing
      : trailing !== undefined && ts.isBlock(trailing) && trailing.statements.length > 0 && ts.isBreakStatement(trailing.statements[trailing.statements.length - 1]!)
        ? trailing.statements[trailing.statements.length - 1]!
        : undefined
  let found = false
  const visit = (n: import("typescript").Node): void => {
    if (found) return
    if (ts.isBreakStatement(n)) {
      if (n !== allowedBreak) found = true
      return
    }
    if (ts.isForStatement(n) || ts.isForOfStatement(n) || ts.isForInStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n) || ts.isSwitchStatement(n)) return
    if (ts.isFunctionLike(n)) return
    ts.forEachChild(n, visit)
  }
  for (const s of cl.statements) visit(s)
  return found
}

const stripTrailingBreak = (stmts: readonly IrStmt[]): readonly IrStmt[] => (stmts.length > 0 && stmts[stmts.length - 1]!.kind === "break" ? stmts.slice(0, -1) : stmts)

/** Lower a `switch` statement soundly by concatenating fallthrough clauses (up to 8 clauses). */
export const lowerSwitchStmt = (
  stmt: import("typescript").SwitchStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: () => string,
  env: TypeEnv,
  lowerStmt: LowerStmtFn
): readonly IrStmt[] => {
  const rawDisc = lowerTsExpr(stmt.expression, exprCtx)
  const discVariant = resolveSwitchDiscriminatedVariant(rawDisc, exprCtx)
  const needsTemp = discVariant === undefined && rawDisc.kind !== "var" && rawDisc.kind !== "int" && rawDisc.kind !== "bool" && rawDisc.kind !== "string"
  const prefix: IrStmt[] = []
  let disc = rawDisc
  if (needsTemp) {
    const tmp = tempGen()
    prefix.push({ kind: "varDecl", name: tmp, init: rawDisc, mutable: false })
    disc = { kind: "var", name: tmp }
  }
  const clauses = stmt.caseBlock.clauses
  const hasFallthrough = clauses.slice(0, -1).some((cl) => !clauseTerminates(ts, cl))
  const unsafeFallthrough = hasFallthrough && (clauses.length > MAX_SWITCH_FALLTHROUGH_CLAUSES || clauses.some((cl) => hasNonTrailingBreak(ts, cl)))
  if (unsafeFallthrough) {
    exprCtx.addTrustNote({
      name: "switch-fallthrough",
      reason: "Switch fallthrough exceeds safe clause limit or has conditional break; cannot lower soundly as if/else.",
      line: exprCtx.lineOfPos(stmt.getStart()),
      filePath: exprCtx.filePath,
      kind: "unsupported-stmt",
    })
  }
  const loweredBodies = clauses.map((cl) => stripTrailingBreak(cl.statements.flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env))))
  const combined: (readonly IrStmt[])[] = clauses.map((_cl, i) => {
    if (unsafeFallthrough) return loweredBodies[i]!
    const out: IrStmt[] = []
    for (let j = i; j < clauses.length; j += 1) {
      out.push(...loweredBodies[j]!)
      if (clauseTerminates(ts, clauses[j]!)) break
    }
    return out
  })
  const defaultIdx = clauses.findIndex((cl) => ts.isDefaultClause(cl))
  let chain: readonly IrStmt[] | undefined = defaultIdx >= 0 ? combined[defaultIdx] : undefined
  for (let i = clauses.length - 1; i >= 0; i -= 1) {
    const cl = clauses[i]!
    if (ts.isDefaultClause(cl)) continue
    const caseExpr = lowerTsExpr(cl.expression, exprCtx)
    const matchedVariant = discVariant !== undefined && caseExpr.kind === "string" ? discVariant.decl.variants.find((v) => v.tag === caseExpr.value) : undefined
    const cond: IrExpr =
      discVariant !== undefined && matchedVariant !== undefined
        ? { kind: "isVariant", target: discVariant.target, ctorName: matchedVariant.name }
        : { kind: "binop", op: "==", left: disc, right: caseExpr }
    chain = [{ kind: "if", cond, thenBranch: combined[i]!, ...(chain !== undefined ? { elseBranch: chain } : {}) }]
  }
  return [...prefix, ...(chain ?? [])]
}

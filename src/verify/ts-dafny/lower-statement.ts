import type { TsModule, TsStatement } from "../ast-utils"
import type { ParsedContracts } from "./contracts"
import { extractLoopContracts, lowerDoStmt, lowerExprStmt, lowerForOfStmt, lowerForStmt } from "./lower-control"
import { lowerTsExpr, type ExprLowerCtx } from "./lower-expr"
import { lowerJsCondition } from "./lower-js-condition"
import { extractNotNullGuardPaths } from "./lower-soundness"
import { lowerVariableStatement, updateBlockVarCtx } from "./lower-stmt-decls"
import { dafnySafeName, isLoopNode, isSafeTryFinally } from "./lower-stmt-helpers"
import { lowerSwitchStmt } from "./lower-switch"
import type { TypeEnv } from "./lower-types"
import { projectUtf16Value } from "./lower-utf16"
import { lowerProofStatements } from "./proof-statements"
import { deferTransfers, enterRegion, forkFlow, leaveRegion, lowerTransfer, onNormalFlow, unsupportedStatement, type FlowScope } from "./statement-transfers"
import type { SwitchBindings, SwitchSymbol } from "./switch-bindings"
import type { IrExpr, IrStmt } from "./types"

type Try = import("typescript").TryStatement
type StatementEnd = (ctx: ExprLowerCtx) => readonly IrStmt[]

export const lowerStmt = (
  root: TsStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  rootCtx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  env: TypeEnv,
  throwingFns: ReadonlySet<string>,
  symbolOf: SwitchSymbol
): readonly IrStmt[] => {
  const sourceNames = new Set<string>()
  const noteName = (node: import("typescript").Node): void => {
    if (ts.isIdentifier(node)) sourceNames.add(dafnySafeName(node.text))
    ts.forEachChild(node, noteName)
  }
  noteName(root)
  const fresh = (prefix = "sp"): string => {
    let name: string
    do name = tempGen(prefix)
    while (sourceNames.has(name))
    return rootCtx.allocLocal?.(name) ?? name
  }
  const proofEnd =
    (block: import("typescript").Block): StatementEnd =>
    (ctx) =>
      lowerProofStatements(parsed.forBlockEnd(block), parsed, ctx)
  const scopeContext = (ctx: ExprLowerCtx): ExprLowerCtx => ({ ...ctx, ghostBindings: new Set(ctx.ghostBindings) })
  const lowerReturn = (expr: import("typescript").Expression, ctx: ExprLowerCtx): IrExpr => {
    const returnCtx = { ...ctx, expectedType: ctx.resultType ?? ctx.expectedType }
    return projectUtf16Value(lowerTsExpr(expr, returnCtx), returnCtx.expectedType, returnCtx)
  }

  const sequence = (list: readonly TsStatement[], initial: ExprLowerCtx, scope: FlowScope, end?: StatementEnd, bindings?: SwitchBindings): readonly IrStmt[] => {
    let ctx = scopeContext(initial)
    const chunks: { readonly prefix: IrStmt[]; readonly flow: FlowScope }[] = []
    let prefix: IrStmt[] = []
    for (const stmt of list) {
      const flow = forkFlow(scope)
      const lowered = lower(stmt, bindings?.declarationCtx(stmt, ctx) ?? ctx, flow)
      prefix.push(...lowered)
      if (ts.isVariableStatement(stmt)) ctx = updateBlockVarCtx(ts, stmt, lowered, ctx, env)
      if (flow.pending.size) {
        for (const transfer of flow.pending) scope.pending.add(transfer)
        chunks.push({ prefix, flow })
        prefix = []
      }
    }
    if (end) prefix.push(...end(ctx))
    // Keep declarations and their later uses in the same guarded suffix.
    return chunks.reduceRight<readonly IrStmt[]>((rest, chunk) => [...chunk.prefix, ...onNormalFlow(chunk.flow.pending, rest)], prefix)
  }

  const lowerTry = (stmt: Try, ctx: ExprLowerCtx, scope: FlowScope): readonly IrStmt[] => {
    if (!isSafeTryFinally(ts, stmt, ctx.knownFns, throwingFns)) {
      return [unsupportedStatement(stmt, ctx, "try/catch/finally needs a model for exceptions, early returns, or abrupt finally completion.")]
    }
    const flow = deferTransfers(scope)
    const cleanup: IrStmt = { kind: "block", stmts: lower(stmt.finallyBlock!, ctx, scope) }
    const last = stmt.tryBlock.statements.at(-1)
    if (last === undefined || !ts.isReturnStatement(last) || last.expression === undefined) {
      const body = lower(stmt.tryBlock, ctx, flow)
      for (const transfer of flow.pending) scope.pending.add(transfer)
      return [{ kind: "block", stmts: body }, cleanup]
    }

    const name = fresh("spTryReturn")
    const ready = fresh("spTryReturned")
    const expression = last.expression
    const returned: IrStmt = { kind: "return", value: { kind: "var", name } }
    const leading = lowerProofStatements(parsed.forNodeLeading(stmt.tryBlock), parsed, ctx)
    const capture: StatementEnd = (tryCtx) => {
      const proof = lowerProofStatements(parsed.forNodeLeading(last), parsed, tryCtx)
      const value = lowerReturn(expression, tryCtx)
      const end = proofEnd(stmt.tryBlock)(tryCtx)
      return flow.pending.size
        ? [
            ...proof,
            { kind: "assign", target: name, value },
            { kind: "assign", target: ready, value: { kind: "bool", value: true } },
            ...(end.length ? [{ kind: "if" as const, cond: { kind: "unop" as const, op: "!" as const, expr: { kind: "var" as const, name: ready } }, thenBranch: end }] : []),
          ]
        : [...proof, { kind: "varDecl", name, init: value, mutable: false }, cleanup, returned, ...end]
    }
    const body = [...leading, ...sequence(stmt.tryBlock.statements.slice(0, -1), ctx, flow, capture)]
    if (!flow.pending.size) return [{ kind: "block", stmts: body }]
    const returnType = ctx.resultType ?? ctx.expectedType
    if (!returnType || returnType.kind === "unknown" || (returnType.kind === "prim" && returnType.name === "unit")) {
      return [unsupportedStatement(stmt, ctx, "An early jump through finally requires a typed slot for the saved return value.")]
    }
    for (const transfer of flow.pending) scope.pending.add(transfer)
    return [
      { kind: "varDecl", name: ready, type: { kind: "prim", name: "bool" }, init: { kind: "bool", value: false }, mutable: true },
      { kind: "varDecl", name, type: returnType, mutable: true, ready },
      { kind: "block", stmts: body },
      cleanup,
      { kind: "if", cond: { kind: "var", name: ready }, thenBranch: [returned] },
    ]
  }

  const lowerLoop = (stmt: TsStatement, ctx: ExprLowerCtx, scope: FlowScope): readonly IrStmt[] => {
    const nested = (child: TsStatement, _ts: TsModule, _parsed: ParsedContracts, childCtx: ExprLowerCtx) => lower(child, childCtx, scope)
    if (ts.isForStatement(stmt)) {
      if (stmt.initializer && ts.isVariableDeclarationList(stmt.initializer) && !(stmt.initializer.flags & ts.NodeFlags.BlockScoped) && hasControlScope(scope.target)) {
        return [unsupportedStatement(stmt, ctx, "A var initializer in this control region requires a function-scoped binding model.")]
      }
      return lowerForStmt(stmt, ts, parsed, ctx, fresh, env, nested)
    }
    if (ts.isForOfStatement(stmt)) {
      if (ts.isIdentifier(stmt.initializer)) {
        let declaration = symbolOf(stmt.initializer)?.valueDeclaration
        while (declaration && ts.isBindingElement(declaration)) {
          const owner = declaration.parent.parent
          declaration = ts.isVariableDeclaration(owner) || ts.isBindingElement(owner) ? owner : undefined
        }
        if (declaration && ts.isVariableDeclaration(declaration) && declaration.parent.flags & ts.NodeFlags.Const) {
          return [unsupportedStatement(stmt, ctx, "A for...of assignment cannot rebind a const target.")]
        }
      }
      return lowerForOfStmt(stmt, ts, parsed, ctx, fresh, env, nested)
    }
    if (ts.isDoStatement(stmt)) return lowerDoStmt(stmt, ts, parsed, ctx, fresh, env, nested)
    if (ts.isWhileStatement(stmt)) {
      const { invs, invariantClauses, decs } = extractLoopContracts(stmt.statement, ts, parsed, ctx, stmt)
      const cond = lowerJsCondition(lowerTsExpr(stmt.expression, ctx), ctx)
      const body = lower(stmt.statement, ctx, scope)
      return [{ kind: "while", cond, invariants: invs, invariantClauses, explicitDecreases: decs.length > 0, decreases: decs, body }]
    }
    return [unsupportedStatement(stmt, ctx, "for...in needs a JavaScript property enumeration model.")]
  }

  const hasLabel = (target: FlowScope["target"], label: string): boolean => target !== undefined && (target.labels.includes(label) || hasLabel(target.parent, label))
  const hasControlScope = (target: FlowScope["target"]): boolean => target !== undefined && (target.region !== "loop" || target.labels.length > 0 || hasControlScope(target.parent))

  const lower = (stmt: TsStatement, ctx: ExprLowerCtx, scope: FlowScope, labels: readonly string[] = []): readonly IrStmt[] => {
    const proof = lowerProofStatements(parsed.forNodeLeading(stmt), parsed, ctx)
    if (ts.isLabeledStatement(stmt)) {
      const label = stmt.label.text
      const duplicate = labels.includes(label) || hasLabel(scope.target, label)
      if (duplicate) return [...proof, unsupportedStatement(stmt, ctx, `Label "${label}" is already active.`)]
      return [...proof, ...lower(stmt.statement, ctx, scope, [...labels, label])]
    }
    if (isLoopNode(ts, stmt)) {
      const region = enterRegion(scope, "loop", labels)
      return [...proof, ...leaveRegion(scope, region, lowerLoop(stmt, ctx, region))]
    }
    if (ts.isSwitchStatement(stmt)) {
      const region = enterRegion(scope, "switch", labels)
      const body = lowerSwitchStmt(
        stmt,
        ctx,
        fresh,
        region,
        (clause, clauseScope, bindings) => sequence(clause.statements, bindings.ctx, clauseScope, undefined, bindings),
        symbolOf
      )
      return [...proof, ...leaveRegion(scope, region, body)]
    }
    if (!labels.length) return [...proof, ...lowerOrdinary(stmt, ctx, scope)]
    const region = enterRegion(scope, "label", labels)
    return [...proof, ...leaveRegion(scope, region, lowerOrdinary(stmt, ctx, region))]
  }

  const lowerOrdinary = (stmt: TsStatement, ctx: ExprLowerCtx, scope: FlowScope): readonly IrStmt[] => {
    if (ts.isBlock(stmt)) return sequence(stmt.statements, ctx, scope, proofEnd(stmt))
    if (ts.isReturnStatement(stmt)) return [stmt.expression ? { kind: "return", value: lowerReturn(stmt.expression, ctx) } : { kind: "return" }]
    if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) return [lowerTransfer(stmt, ctx, scope, fresh)]
    if (ts.isVariableStatement(stmt)) {
      if (stmt.declarationList.flags & ts.NodeFlags.Using) return [unsupportedStatement(stmt, ctx, "A using declaration requires a disposal model.")]
      if (hasControlScope(scope.target) && !(stmt.declarationList.flags & ts.NodeFlags.BlockScoped)) {
        return [unsupportedStatement(stmt, ctx, "A var declaration in this control region requires a function-scoped binding model.")]
      }
      return lowerVariableStatement(stmt, ts, ctx, fresh, env, lowerTsExpr)
    }
    if (ts.isIfStatement(stmt)) {
      const cond = lowerJsCondition(lowerTsExpr(stmt.expression, ctx), ctx)
      const narrow = (paths: readonly string[]): ExprLowerCtx => (paths.length ? { ...ctx, narrowedOptions: new Set([...(ctx.narrowedOptions ?? []), ...paths]) } : ctx)
      const thenBranch = lower(stmt.thenStatement, narrow(extractNotNullGuardPaths(cond)), scope)
      const elsewhere = cond.kind === "unop" && cond.op === "!" ? extractNotNullGuardPaths(cond.expr) : []
      const elseBranch = stmt.elseStatement && lower(stmt.elseStatement, narrow(elsewhere), scope)
      return [{ kind: "if", cond, thenBranch, ...(elseBranch ? { elseBranch } : {}) }]
    }
    if (ts.isTryStatement(stmt)) return lowerTry(stmt, ctx, scope)
    if (ts.isExpressionStatement(stmt)) return lowerExprStmt(stmt.expression, ts, ctx)
    if (ts.isEmptyStatement(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt)) return []
    const token = stmt.getFirstToken()?.getText() ?? ts.SyntaxKind[stmt.kind]
    return [unsupportedStatement(stmt, ctx, `Statement beginning with "${token}" has no typed control-flow lowering.`)]
  }

  return lower(root, rootCtx, { pending: new Set() })
}

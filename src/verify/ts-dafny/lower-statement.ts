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

type Try = import("../../lang/ts").TryStatement
type StatementEnd = (ctx: ExprLowerCtx) => Promise<readonly IrStmt[]>

export const lowerStmt = async (
  root: TsStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  rootCtx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  env: TypeEnv,
  throwingFns: ReadonlySet<string>,
  symbolOf: SwitchSymbol
): Promise<readonly IrStmt[]> => {
  const sourceNames = new Set<string>()
  const noteName = (node: import("../../lang/ts").Node): void => {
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
    (block: import("../../lang/ts").Block): StatementEnd =>
    async (ctx) =>
      await lowerProofStatements(parsed.forBlockEnd(block), parsed, ctx)
  const scopeContext = (ctx: ExprLowerCtx): ExprLowerCtx => ({ ...ctx, ghostBindings: new Set(ctx.ghostBindings) })
  const lowerReturn = async (expr: import("../../lang/ts").Expression, ctx: ExprLowerCtx): Promise<IrExpr> => {
    const returnCtx = { ...ctx, expectedType: ctx.resultType ?? ctx.expectedType }
    return projectUtf16Value(await lowerTsExpr(expr, returnCtx), returnCtx.expectedType, returnCtx)
  }

  const sequence = async (list: readonly TsStatement[], initial: ExprLowerCtx, scope: FlowScope, end?: StatementEnd, bindings?: SwitchBindings): Promise<readonly IrStmt[]> => {
    let ctx = scopeContext(initial)
    const chunks: { readonly prefix: IrStmt[]; readonly flow: FlowScope }[] = []
    let prefix: IrStmt[] = []
    for (const stmt of list) {
      const flow = forkFlow(scope)
      const lowered = await lower(stmt, bindings?.declarationCtx(stmt, ctx) ?? ctx, flow)
      prefix.push(...lowered)
      if (ts.isVariableStatement(stmt)) ctx = await updateBlockVarCtx(ts, stmt, lowered, ctx, env)
      if (flow.pending.size) {
        for (const transfer of flow.pending) scope.pending.add(transfer)
        chunks.push({ prefix, flow })
        prefix = []
      }
    }
    if (end) prefix.push(...(await end(ctx)))
    // Keep declarations and their later uses in the same guarded suffix.
    return chunks.reduceRight<readonly IrStmt[]>((rest, chunk) => [...chunk.prefix, ...onNormalFlow(chunk.flow.pending, rest)], prefix)
  }

  const lowerTry = async (stmt: Try, ctx: ExprLowerCtx, scope: FlowScope): Promise<readonly IrStmt[]> => {
    if (!isSafeTryFinally(ts, stmt, ctx.knownFns, throwingFns)) {
      return [unsupportedStatement(stmt, ctx, "try/catch/finally needs a model for exceptions, early returns, or abrupt finally completion.")]
    }
    const flow = deferTransfers(scope)
    const cleanup: IrStmt = { kind: "block", stmts: await lower(stmt.finallyBlock!, ctx, scope) }
    const last = stmt.tryBlock.statements.at(-1)
    if (last === undefined || !ts.isReturnStatement(last) || last.expression === undefined) {
      const body = await lower(stmt.tryBlock, ctx, flow)
      for (const transfer of flow.pending) scope.pending.add(transfer)
      return [{ kind: "block", stmts: body }, cleanup]
    }

    const name = fresh("spTryReturn")
    const ready = fresh("spTryReturned")
    const expression = last.expression
    const returned: IrStmt = { kind: "return", value: { kind: "var", name } }
    const leading = await lowerProofStatements(parsed.forNodeLeading(stmt.tryBlock), parsed, ctx)
    const capture: StatementEnd = async (tryCtx) => {
      const proof = await lowerProofStatements(parsed.forNodeLeading(last), parsed, tryCtx)
      const value = await lowerReturn(expression, tryCtx)
      const end = await proofEnd(stmt.tryBlock)(tryCtx)
      return flow.pending.size
        ? [
            ...proof,
            { kind: "assign", target: name, value },
            { kind: "assign", target: ready, value: { kind: "bool", value: true } },
            ...(end.length ? [{ kind: "if" as const, cond: { kind: "unop" as const, op: "!" as const, expr: { kind: "var" as const, name: ready } }, thenBranch: end }] : []),
          ]
        : [...proof, { kind: "varDecl", name, init: value, mutable: false }, cleanup, returned, ...end]
    }
    const body = [...leading, ...(await sequence(stmt.tryBlock.statements.slice(0, -1), ctx, flow, capture))]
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

  const lowerLoop = async (stmt: TsStatement, ctx: ExprLowerCtx, scope: FlowScope): Promise<readonly IrStmt[]> => {
    const nested = async (child: TsStatement, _ts: TsModule, _parsed: ParsedContracts, childCtx: ExprLowerCtx) => await lower(child, childCtx, scope)
    if (ts.isForStatement(stmt)) {
      if (stmt.initializer && ts.isVariableDeclarationList(stmt.initializer) && !(stmt.initializer.flags & ts.NodeFlags.BlockScoped) && hasControlScope(scope.target)) {
        return [unsupportedStatement(stmt, ctx, "A var initializer in this control region requires a function-scoped binding model.")]
      }
      return await lowerForStmt(stmt, ts, parsed, ctx, fresh, env, nested)
    }
    if (ts.isForOfStatement(stmt)) {
      if (ts.isIdentifier(stmt.initializer)) {
        let declaration = (await symbolOf(stmt.initializer))?.valueDeclaration
        while (declaration && ts.isBindingElement(declaration)) {
          const owner = declaration.parent.parent
          declaration = ts.isVariableDeclaration(owner) || ts.isBindingElement(owner) ? owner : undefined
        }
        if (declaration && ts.isVariableDeclaration(declaration) && declaration.parent.flags & ts.NodeFlags.Const) {
          return [unsupportedStatement(stmt, ctx, "A for...of assignment cannot rebind a const target.")]
        }
      }
      return await lowerForOfStmt(stmt, ts, parsed, ctx, fresh, env, nested)
    }
    if (ts.isDoStatement(stmt)) return await lowerDoStmt(stmt, ts, parsed, ctx, fresh, env, nested)
    if (ts.isWhileStatement(stmt)) {
      const { invs, invariantClauses, decs } = await extractLoopContracts(stmt.statement, ts, parsed, ctx, stmt)
      const cond = await lowerJsCondition(await lowerTsExpr(stmt.expression, ctx), ctx)
      const body = await lower(stmt.statement, ctx, scope)
      return [{ kind: "while", cond, invariants: invs, invariantClauses, explicitDecreases: decs.length > 0, decreases: decs, body }]
    }
    return [unsupportedStatement(stmt, ctx, "for...in needs a JavaScript property enumeration model.")]
  }

  const hasLabel = (target: FlowScope["target"], label: string): boolean => target !== undefined && (target.labels.includes(label) || hasLabel(target.parent, label))
  const hasControlScope = (target: FlowScope["target"]): boolean => target !== undefined && (target.region !== "loop" || target.labels.length > 0 || hasControlScope(target.parent))

  const lower = async (stmt: TsStatement, ctx: ExprLowerCtx, scope: FlowScope, labels: readonly string[] = []): Promise<readonly IrStmt[]> => {
    const proof = await lowerProofStatements(parsed.forNodeLeading(stmt), parsed, ctx)
    if (ts.isLabeledStatement(stmt)) {
      const label = stmt.label.text
      const duplicate = labels.includes(label) || hasLabel(scope.target, label)
      if (duplicate) return [...proof, unsupportedStatement(stmt, ctx, `Label "${label}" is already active.`)]
      return [...proof, ...(await lower(stmt.statement, ctx, scope, [...labels, label]))]
    }
    if (isLoopNode(ts, stmt)) {
      const region = enterRegion(scope, "loop", labels)
      return [...proof, ...leaveRegion(scope, region, await lowerLoop(stmt, ctx, region))]
    }
    if (ts.isSwitchStatement(stmt)) {
      const region = enterRegion(scope, "switch", labels)
      const body = await lowerSwitchStmt(
        stmt,
        ctx,
        fresh,
        region,
        async (clause, clauseScope, bindings) => await sequence(clause.statements, bindings.ctx, clauseScope, undefined, bindings),
        symbolOf
      )
      return [...proof, ...leaveRegion(scope, region, body)]
    }
    if (!labels.length) return [...proof, ...(await lowerOrdinary(stmt, ctx, scope))]
    const region = enterRegion(scope, "label", labels)
    return [...proof, ...leaveRegion(scope, region, await lowerOrdinary(stmt, ctx, region))]
  }

  const lowerOrdinary = async (stmt: TsStatement, ctx: ExprLowerCtx, scope: FlowScope): Promise<readonly IrStmt[]> => {
    if (ts.isBlock(stmt)) return await sequence(stmt.statements, ctx, scope, proofEnd(stmt))
    // Mixed-I/O analysis has checked the pure operand and its constructor binding.
    if (ts.isThrowStatement(stmt)) return [{ kind: "throw" }]
    if (ts.isReturnStatement(stmt)) return [stmt.expression ? { kind: "return", value: await lowerReturn(stmt.expression, ctx) } : { kind: "return" }]
    if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) return [lowerTransfer(stmt, ctx, scope, fresh)]
    if (ts.isVariableStatement(stmt)) {
      if (stmt.declarationList.flags & ts.NodeFlags.Using) return [unsupportedStatement(stmt, ctx, "A using declaration requires a disposal model.")]
      if (hasControlScope(scope.target) && !(stmt.declarationList.flags & ts.NodeFlags.BlockScoped)) {
        return [unsupportedStatement(stmt, ctx, "A var declaration in this control region requires a function-scoped binding model.")]
      }
      return await lowerVariableStatement(stmt, ts, ctx, fresh, env, lowerTsExpr)
    }
    if (ts.isIfStatement(stmt)) {
      const cond = await lowerJsCondition(await lowerTsExpr(stmt.expression, ctx), ctx)
      const narrow = (paths: readonly string[]): ExprLowerCtx => (paths.length ? { ...ctx, narrowedOptions: new Set([...(ctx.narrowedOptions ?? []), ...paths]) } : ctx)
      const thenBranch = await lower(stmt.thenStatement, narrow(extractNotNullGuardPaths(cond)), scope)
      const elsewhere = cond.kind === "unop" && cond.op === "!" ? extractNotNullGuardPaths(cond.expr) : []
      const elseBranch = stmt.elseStatement && (await lower(stmt.elseStatement, narrow(elsewhere), scope))
      return [{ kind: "if", cond, thenBranch, ...(elseBranch ? { elseBranch } : {}) }]
    }
    if (ts.isTryStatement(stmt)) return await lowerTry(stmt, ctx, scope)
    if (ts.isExpressionStatement(stmt)) return await lowerExprStmt(stmt.expression, ts, ctx)
    if (ts.isEmptyStatement(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt)) return []
    const token = stmt.getFirstToken()?.getText() ?? ts.SyntaxKind[stmt.kind]
    return [unsupportedStatement(stmt, ctx, `Statement beginning with "${token}" has no typed control-flow lowering.`)]
  }

  return await lower(root, rootCtx, { pending: new Set() })
}

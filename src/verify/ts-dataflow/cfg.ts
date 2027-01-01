// Explicit basic-block CFG builder and natural-loop finder backed by DataflowProgram symbols.
import { unwrapExpr, type TsExpression, type TsNode, type TsStatement } from "../ast-utils"
import { collectExprOps, emitBindingDefs, type CfgOp } from "./cfg-expr"
import type { DataflowProgram } from "./program"

export type { CfgOp }

export type CfgEdgeKind = "seq" | "true" | "false" | "catch" | "finally" | "break" | "continue" | "back"

export interface CfgEdge {
  readonly to: number
  readonly kind: CfgEdgeKind
  readonly assume?: { readonly condExpr: TsExpression; readonly negated: boolean }
}

export interface CfgBlock {
  readonly id: number
  ops: CfgOp[]
  succs: CfgEdge[]
  preds: number[]
  isExit: boolean
  isThrowExit: boolean
  inLoop: boolean
  inTry: boolean
}

export interface CfgGraph {
  readonly entryId: number
  readonly exitIds: readonly number[]
  readonly throwExitIds: readonly number[]
  readonly blocks: readonly CfgBlock[]
  readonly fnNode: TsNode
  readonly loopGuards: ReadonlyMap<number, TsExpression | undefined>
}

export interface CfgLoop {
  readonly header: number
  readonly bodyBlocks: readonly number[]
  readonly backEdgeSources: readonly number[]
  readonly exitBlocks: readonly number[]
  readonly guardExpr: TsExpression | undefined
}

interface LoopTarget {
  readonly label?: string
  readonly breakId: number
  readonly continueId?: number
}

interface TryTarget {
  readonly catchId?: number
  readonly finallyId?: number
}

/** Build an explicit basic-block CFG for a function, method, or arrow declaration body. */
export const buildCfg = async (prog: DataflowProgram, fn: import("../../lang/ts").FunctionLikeDeclaration): Promise<CfgGraph> => {
  const { ts } = prog
  const blocks: CfgBlock[] = []
  const loopStack: LoopTarget[] = []
  const tryStack: TryTarget[] = []
  const loopGuards = new Map<number, TsExpression | undefined>()
  let loopDepth = 0
  let tryDepth = 0

  const newBlock = (opts?: { isExit?: boolean; isThrowExit?: boolean }): CfgBlock => {
    const b: CfgBlock = {
      id: blocks.length,
      ops: [],
      succs: [],
      preds: [],
      isExit: opts?.isExit ?? false,
      isThrowExit: opts?.isThrowExit ?? false,
      inLoop: loopDepth > 0,
      inTry: tryDepth > 0,
    }
    blocks.push(b)
    return b
  }

  const addEdge = (from: number, to: number, kind: CfgEdgeKind, assume?: { readonly condExpr: TsExpression; readonly negated: boolean }): void => {
    const fb = blocks[from]
    const tb = blocks[to]
    if (!fb || !tb) return
    fb.succs.push(assume ? { to, kind, assume } : { to, kind })
    tb.preds.push(from)
  }

  const connectTryTargets = (blockId: number): void => {
    const active = tryStack[tryStack.length - 1]
    if (!active) return
    const target = active.catchId ?? active.finallyId
    if (target !== undefined) addEdge(blockId, target, active.catchId !== undefined ? "catch" : "finally")
  }

  const routeThroughFinally = (fromId: number, kind: "return" | "throw"): number => {
    for (let i = tryStack.length - 1; i >= 0; i--) {
      const f = tryStack[i]?.finallyId
      if (f !== undefined) {
        addEdge(fromId, f, "finally")
        return f
      }
    }
    const exit = newBlock(kind === "return" ? { isExit: true } : { isThrowExit: true })
    addEdge(fromId, exit.id, "seq")
    return exit.id
  }

  const lowerExprStmt = async (expr: TsExpression, curId: number): Promise<number> => {
    const u = unwrapExpr(ts, expr)
    if (ts.isConditionalExpression(u)) {
      await collectExprOps(prog, u.condition, blocks[curId]!.ops, false)
      const c = await prog.isKnownConstantBool(u.condition)
      const merge = newBlock()
      if (c !== false) {
        const tb = newBlock()
        tb.ops.push({ kind: "assume", node: u.condition, condExpr: u.condition, negated: false })
        addEdge(curId, tb.id, "true", { condExpr: u.condition, negated: false })
        addEdge(await lowerExprStmt(u.whenTrue, tb.id), merge.id, "seq")
      }
      if (c !== true) {
        const fb = newBlock()
        fb.ops.push({ kind: "assume", node: u.condition, condExpr: u.condition, negated: true })
        addEdge(curId, fb.id, "false", { condExpr: u.condition, negated: true })
        addEdge(await lowerExprStmt(u.whenFalse, fb.id), merge.id, "seq")
      }
      return merge.id
    }
    if (
      ts.isBinaryExpression(u) &&
      (u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ||
        u.operatorToken.kind === ts.SyntaxKind.BarBarToken ||
        u.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken)
    ) {
      await collectExprOps(prog, u.left, blocks[curId]!.ops, false)
      const isAnd = u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken
      const merge = newBlock()
      const rhs = newBlock()
      rhs.ops.push({ kind: "assume", node: u.left, condExpr: u.left, negated: !isAnd })
      addEdge(curId, rhs.id, isAnd ? "true" : "false", { condExpr: u.left, negated: !isAnd })
      addEdge(await lowerExprStmt(u.right, rhs.id), merge.id, "seq")
      addEdge(curId, merge.id, isAnd ? "false" : "true", { condExpr: u.left, negated: isAnd })
      return merge.id
    }
    await collectExprOps(prog, expr, blocks[curId]!.ops, false)
    return curId
  }

  const lowerStmt = async (stmt: TsStatement, curId: number, label?: string): Promise<number | undefined> => {
    if (ts.isLabeledStatement(stmt)) return await lowerStmt(stmt.statement, curId, stmt.label.text)
    if (ts.isBlock(stmt)) {
      let c: number | undefined = curId
      for (const s of stmt.statements) {
        if (c === undefined) break
        c = await lowerStmt(s, c)
      }
      return c
    }
    if (ts.isEmptyStatement(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isFunctionDeclaration(stmt) || ts.isClassDeclaration(stmt)) {
      return curId
    }
    if (ts.isVariableStatement(stmt)) {
      const ops = blocks[curId]!.ops
      for (const decl of stmt.declarationList.declarations) {
        const info = decl.initializer ? await collectExprOps(prog, decl.initializer, ops, false) : { fromCall: false }
        const awaited = decl.initializer ? ts.isAwaitExpression(unwrapExpr(ts, decl.initializer)) : false
        await emitBindingDefs(prog, decl.name, decl, decl.initializer, awaited, info.fromCall, ops)
      }
      return curId
    }
    if (ts.isExpressionStatement(stmt)) return await lowerExprStmt(stmt.expression, curId)
    if (ts.isReturnStatement(stmt)) {
      const ops = blocks[curId]!.ops
      if (stmt.expression) await collectExprOps(prog, stmt.expression, ops, false)
      ops.push({ kind: "return", node: stmt, expr: stmt.expression })
      routeThroughFinally(curId, "return")
      return undefined
    }
    if (ts.isThrowStatement(stmt)) {
      const ops = blocks[curId]!.ops
      await collectExprOps(prog, stmt.expression, ops, false)
      ops.push({ kind: "throw", node: stmt, expr: stmt.expression })
      const active = tryStack[tryStack.length - 1]
      if (active?.catchId !== undefined) addEdge(curId, active.catchId, "catch")
      else routeThroughFinally(curId, "throw")
      return undefined
    }
    if (ts.isBreakStatement(stmt)) {
      const tgt = stmt.label ? [...loopStack].reverse().find((l) => l.label === stmt.label!.text) : loopStack[loopStack.length - 1]
      if (tgt) addEdge(curId, tgt.breakId, "break")
      return undefined
    }
    if (ts.isContinueStatement(stmt)) {
      const tgt = stmt.label
        ? [...loopStack].reverse().find((l) => l.label === stmt.label!.text && l.continueId !== undefined)
        : [...loopStack].reverse().find((l) => l.continueId !== undefined)
      if (tgt?.continueId !== undefined) addEdge(curId, tgt.continueId, "continue")
      return undefined
    }
    if (ts.isIfStatement(stmt)) {
      await collectExprOps(prog, stmt.expression, blocks[curId]!.ops, false)
      const c = await prog.isKnownConstantBool(stmt.expression)
      const merge = newBlock()
      if (c !== false) {
        const tb = newBlock()
        tb.ops.push({ kind: "assume", node: stmt.expression, condExpr: stmt.expression, negated: false })
        addEdge(curId, tb.id, "true", { condExpr: stmt.expression, negated: false })
        const thenEnd = await lowerStmt(stmt.thenStatement, tb.id)
        if (thenEnd !== undefined) addEdge(thenEnd, merge.id, "seq")
      }
      if (c !== true) {
        if (stmt.elseStatement) {
          const fb = newBlock()
          fb.ops.push({ kind: "assume", node: stmt.expression, condExpr: stmt.expression, negated: true })
          addEdge(curId, fb.id, "false", { condExpr: stmt.expression, negated: true })
          const elseEnd = await lowerStmt(stmt.elseStatement, fb.id)
          if (elseEnd !== undefined) addEdge(elseEnd, merge.id, "seq")
        } else {
          addEdge(curId, merge.id, "false", { condExpr: stmt.expression, negated: true })
        }
      }
      return merge.preds.length > 0 ? merge.id : undefined
    }
    if (ts.isSwitchStatement(stmt)) {
      await collectExprOps(prog, stmt.expression, blocks[curId]!.ops, false)
      const merge = newBlock()
      loopStack.push({ label, breakId: merge.id })
      let prevBodyEnd: number | undefined
      let testId = curId
      let hasDefault = false
      for (const clause of stmt.caseBlock.clauses) {
        const body = newBlock()
        if (prevBodyEnd !== undefined) addEdge(prevBodyEnd, body.id, "seq")
        if (ts.isCaseClause(clause)) {
          const tb = newBlock()
          addEdge(testId, tb.id, "false")
          await collectExprOps(prog, clause.expression, tb.ops, false)
          addEdge(tb.id, body.id, "true", { condExpr: clause.expression, negated: false })
          testId = tb.id
        } else {
          hasDefault = true
          addEdge(testId, body.id, "false")
        }
        let c: number | undefined = body.id
        for (const s of clause.statements) {
          if (c === undefined) break
          c = await lowerStmt(s, c)
        }
        prevBodyEnd = c
      }
      if (!hasDefault) addEdge(testId, merge.id, "false")
      if (prevBodyEnd !== undefined) addEdge(prevBodyEnd, merge.id, "seq")
      loopStack.pop()
      return merge.preds.length > 0 ? merge.id : undefined
    }
    if (ts.isWhileStatement(stmt) || ts.isForStatement(stmt) || ts.isForOfStatement(stmt) || ts.isForInStatement(stmt)) {
      if (ts.isForStatement(stmt) && stmt.initializer) {
        if (ts.isVariableDeclarationList(stmt.initializer)) {
          for (const d of stmt.initializer.declarations) {
            if (d.initializer) await collectExprOps(prog, d.initializer, blocks[curId]!.ops, false)
            await emitBindingDefs(prog, d.name, d, d.initializer, false, false, blocks[curId]!.ops)
          }
        } else {
          await collectExprOps(prog, stmt.initializer, blocks[curId]!.ops, false)
        }
      } else if (ts.isForOfStatement(stmt) || ts.isForInStatement(stmt)) {
        await collectExprOps(prog, stmt.expression, blocks[curId]!.ops, false)
      }
      const exit = newBlock()
      loopDepth++
      const header = newBlock()
      addEdge(curId, header.id, "seq")
      const guard = ts.isWhileStatement(stmt) ? stmt.expression : ts.isForStatement(stmt) ? stmt.condition : undefined
      loopGuards.set(header.id, guard)
      if (guard) await collectExprOps(prog, guard, header.ops, false)
      if ((ts.isForOfStatement(stmt) || ts.isForInStatement(stmt)) && ts.isVariableDeclarationList(stmt.initializer)) {
        const isAwait = ts.isForOfStatement(stmt) && Boolean(stmt.awaitModifier)
        for (const d of stmt.initializer.declarations) await emitBindingDefs(prog, d.name, d, stmt.expression, isAwait, false, header.ops)
      }
      const c = guard ? await prog.isKnownConstantBool(guard) : undefined
      const incrId = ts.isForStatement(stmt) && stmt.incrementor ? newBlock().id : undefined
      loopStack.push({ label, breakId: exit.id, continueId: incrId ?? header.id })
      if (c !== false) {
        const body = newBlock()
        if (guard) {
          body.ops.push({ kind: "assume", node: guard, condExpr: guard, negated: false })
          addEdge(header.id, body.id, "true", { condExpr: guard, negated: false })
        } else {
          addEdge(header.id, body.id, "true")
        }
        const bodyEnd = await lowerStmt(stmt.statement, body.id)
        if (incrId !== undefined) {
          if (bodyEnd !== undefined) addEdge(bodyEnd, incrId, "seq")
          if (ts.isForStatement(stmt) && stmt.incrementor) await collectExprOps(prog, stmt.incrementor, blocks[incrId]!.ops, false)
          addEdge(incrId, header.id, "back")
        } else if (bodyEnd !== undefined) {
          addEdge(bodyEnd, header.id, "back")
        }
      }
      if (c !== true) addEdge(header.id, exit.id, "false", guard ? { condExpr: guard, negated: true } : undefined)
      loopStack.pop()
      loopDepth--
      return exit.preds.length > 0 ? exit.id : undefined
    }
    if (ts.isDoStatement(stmt)) {
      const exit = newBlock()
      loopDepth++
      const body = newBlock()
      const condBlock = newBlock()
      addEdge(curId, body.id, "seq")
      loopGuards.set(body.id, stmt.expression)
      loopStack.push({ label, breakId: exit.id, continueId: condBlock.id })
      const bodyEnd = await lowerStmt(stmt.statement, body.id)
      if (bodyEnd !== undefined) addEdge(bodyEnd, condBlock.id, "seq")
      await collectExprOps(prog, stmt.expression, condBlock.ops, false)
      const c = await prog.isKnownConstantBool(stmt.expression)
      if (c !== false) addEdge(condBlock.id, body.id, "back", { condExpr: stmt.expression, negated: false })
      if (c !== true) addEdge(condBlock.id, exit.id, "false", { condExpr: stmt.expression, negated: true })
      loopStack.pop()
      loopDepth--
      return exit.preds.length > 0 ? exit.id : undefined
    }
    if (ts.isTryStatement(stmt)) {
      const merge = newBlock()
      tryDepth++
      const catchBlock = stmt.catchClause ? newBlock() : undefined
      const finallyBlock = stmt.finallyBlock ? newBlock() : undefined
      tryStack.push({ catchId: catchBlock?.id, finallyId: finallyBlock?.id })
      const tryEntry = newBlock()
      addEdge(curId, tryEntry.id, "seq")
      const tryEnd = await lowerStmt(stmt.tryBlock, tryEntry.id)
      connectTryTargets(tryEntry.id)
      if (tryEnd !== undefined && tryEnd !== tryEntry.id) connectTryTargets(tryEnd)
      tryStack.pop()
      const afterTry = finallyBlock?.id ?? merge.id
      if (tryEnd !== undefined) addEdge(tryEnd, afterTry, finallyBlock ? "finally" : "seq")
      if (catchBlock && stmt.catchClause) {
        if (stmt.catchClause.variableDeclaration) {
          await emitBindingDefs(prog, stmt.catchClause.variableDeclaration.name, stmt.catchClause.variableDeclaration, undefined, false, false, catchBlock.ops)
        }
        if (finallyBlock) tryStack.push({ finallyId: finallyBlock.id })
        const catchEnd = await lowerStmt(stmt.catchClause.block, catchBlock.id)
        if (finallyBlock) tryStack.pop()
        if (catchEnd !== undefined) addEdge(catchEnd, afterTry, finallyBlock ? "finally" : "seq")
      }
      if (finallyBlock && stmt.finallyBlock) {
        const finEnd = await lowerStmt(stmt.finallyBlock, finallyBlock.id)
        if (finEnd !== undefined) addEdge(finEnd, merge.id, "seq")
      }
      tryDepth--
      return merge.preds.length > 0 ? merge.id : undefined
    }
    if (ts.isWithStatement(stmt)) {
      blocks[curId]!.ops.push({ kind: "unmodeled", node: stmt, reason: "with statement" })
      return await lowerStmt(stmt.statement, curId)
    }
    blocks[curId]!.ops.push({ kind: "unmodeled", node: stmt, reason: `unsupported statement ${ts.SyntaxKind[stmt.kind]}` })
    return curId
  }

  const entry = newBlock()
  if (fn.body) {
    let endId: number | undefined
    if (ts.isBlock(fn.body)) {
      endId = await lowerStmt(fn.body, entry.id)
    } else {
      await collectExprOps(prog, fn.body, entry.ops, false)
      entry.ops.push({ kind: "return", node: fn.body, expr: fn.body })
      addEdge(entry.id, newBlock({ isExit: true }).id, "seq")
    }
    if (endId !== undefined) addEdge(endId, newBlock({ isExit: true }).id, "seq")
  } else {
    entry.isExit = true
  }

  return {
    entryId: entry.id,
    exitIds: blocks.filter((b) => b.isExit).map((b) => b.id),
    throwExitIds: blocks.filter((b) => b.isThrowExit).map((b) => b.id),
    blocks,
    fnNode: fn,
    loopGuards,
  }
}

const computeDominators = (graph: CfgGraph): Map<number, Set<number>> => {
  const reachable = new Set<number>()
  const queue = [graph.entryId]
  while (queue.length > 0) {
    const id = queue.shift()!
    if (reachable.has(id)) continue
    reachable.add(id)
    for (const e of graph.blocks[id]?.succs ?? []) if (!reachable.has(e.to)) queue.push(e.to)
  }
  const dom = new Map<number, Set<number>>()
  for (const id of reachable) dom.set(id, id === graph.entryId ? new Set([id]) : new Set(reachable))
  let changed = true
  while (changed) {
    changed = false
    for (const id of reachable) {
      if (id === graph.entryId) continue
      const preds = (graph.blocks[id]?.preds ?? []).filter((p) => reachable.has(p))
      if (preds.length === 0) continue
      const next = new Set(dom.get(preds[0]!) ?? [])
      for (let i = 1; i < preds.length; i++) {
        const pd = dom.get(preds[i]!) ?? new Set()
        for (const x of [...next]) if (!pd.has(x)) next.delete(x)
      }
      next.add(id)
      const prev = dom.get(id)!
      if (next.size !== prev.size || [...next].some((x) => !prev.has(x))) {
        dom.set(id, next)
        changed = true
      }
    }
  }
  return dom
}

/** Identify natural loops using dominator back-edges. */
export const findLoops = (graph: CfgGraph): CfgLoop[] => {
  const dom = computeDominators(graph)
  const byHeader = new Map<number, Set<number>>()
  for (const b of graph.blocks) {
    const bDom = dom.get(b.id)
    if (!bDom) continue
    for (const e of b.succs) {
      if (bDom.has(e.to)) {
        const srcs = byHeader.get(e.to) ?? new Set<number>()
        srcs.add(b.id)
        byHeader.set(e.to, srcs)
      }
    }
  }
  const loops: CfgLoop[] = []
  for (const [header, srcs] of [...byHeader.entries()].sort((a, b) => a[0] - b[0])) {
    const body = new Set<number>([header])
    const stack = [...srcs]
    while (stack.length > 0) {
      const n = stack.pop()!
      if (body.has(n)) continue
      body.add(n)
      for (const p of graph.blocks[n]?.preds ?? []) if (!body.has(p)) stack.push(p)
    }
    const exits = new Set<number>()
    for (const bid of body) {
      for (const e of graph.blocks[bid]?.succs ?? []) if (!body.has(e.to)) exits.add(e.to)
    }
    let guardExpr = graph.loopGuards.get(header) ?? graph.blocks[header]?.succs.find((e) => e.assume !== undefined)?.assume?.condExpr
    if (!guardExpr) {
      for (const s of srcs) {
        const backEdge = graph.blocks[s]?.succs.find((e) => e.to === header && e.assume !== undefined)
        if (backEdge?.assume) {
          guardExpr = backEdge.assume.condExpr
          break
        }
      }
    }
    loops.push({ header, bodyBlocks: [...body].sort((a, b) => a - b), backEdgeSources: [...srcs].sort((a, b) => a - b), exitBlocks: [...exits].sort((a, b) => a - b), guardExpr })
  }
  return loops
}

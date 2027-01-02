// A concrete synchronous return of the current direct target forwards
// the caller's continuation. Keep an activation for lexical captures,
// argument evaluation, thrown completions and recursion checks. Only a
// pending continuation consumes interprocedural continuation depth.
import { symbolCell, type CallNode, type FloatModel, type FlowState, type Fn, type Frame } from "./float-model"

export const forwardsResult = async (m: FloatModel, s: FlowState, owner: Frame, call: CallNode, callee: Fn) => {
  const { ts: t } = m
  if (!m.replayingInput || !m.replayStarted || !s.concrete || s.gaps.size || s.effects || !t.isCallExpression(call) || call.questionDotToken || !t.isIdentifier(call.expression))
    return false
  for (const fn of [owner.fn, callee]) {
    if (!(t.isArrowFunction(fn) || t.isFunctionDeclaration(fn) || t.isFunctionExpression(fn)) || fn.asteriskToken || t.getCombinedModifierFlags(fn) & t.ModifierFlags.Async)
      return false
  }
  const body = owner.fn.body
  // The return must be directly in the body. A try/catch, finally,
  // iterator close or resource scope has work after this call.
  if (call !== body) {
    const stmt = call.parent
    if (!body || !t.isBlock(body) || !t.isReturnStatement(stmt) || stmt.expression !== call || stmt.parent !== body) return false
    if (body.statements.some((x) => t.isVariableStatement(x) && x.declarationList.flags & t.NodeFlags.Using)) return false
  }
  const key = await symbolCell(m, call.expression)
  const loaded = key === undefined ? undefined : s.cells.get(key)
  return loaded?.kind === "fn" && loaded.fn === callee
}

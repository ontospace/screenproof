import { uninitialized } from "./float-ambient"
import { observe } from "./float-demand"
// Lower statements to explicit normal, loop, return, and exceptional completion paths.
import { compress } from "./float-summary"
import { joinPaths } from "./float-join"
import { bindPattern } from "./float-binding"
import { type TsNode, type TsStatement } from "../ast-utils"
import { evaluate, type ExprHost } from "./float-expr"
import { classCell, defineClass, hasClassModifier, moduleDefaultCell } from "./float-classes"
import { cloneFlow, equalValues, fork, OBJECT, symbolCell, truthOf, UNDEF, value, type Flow, type FlowState, type Frame } from "./float-model"
import { constOf, FALSE, knownGuard, not, type Term } from "./float-terms"
import type { AutoProofRuleId } from "./types"

export type LoopNode =
  | import("typescript").ForStatement
  | import("typescript").WhileStatement
  | import("typescript").DoStatement
  | import("typescript").ForOfStatement
  | import("typescript").ForInStatement
export interface StatementHost extends ExprHost {
  readonly loop: (node: LoopNode, state: FlowState, frame?: Frame, label?: string) => readonly Flow[]
}

export const normal = (state: FlowState): Flow => ({ state, completion: "next" })
export const isDeclaration = (host: ExprHost, n: TsStatement): boolean => {
  const { ts } = host.model
  return (
    ts.isFunctionDeclaration(n) || ts.isImportDeclaration(n) || ts.isExportDeclaration(n) || ts.isInterfaceDeclaration(n) || ts.isTypeAliasDeclaration(n) || ts.isEmptyStatement(n)
  )
}

const summarizeMissing = (host: ExprHost, n: TsNode, s: FlowState, reason: string, frame?: Frame): void => {
  const m = host.model
  const { ts } = m
  if (ts.isFunctionLike(n)) return
  m.incompleteSites.add(n)
  if (ts.isIfStatement(n)) m.incompleteSites.add(n.expression)
  let code: AutoProofRuleId | undefined
  if (ts.isBinaryExpression(n) && ["/", "%", "/=", "%="].includes(n.operatorToken.getText())) code = "ts/div-by-zero"
  else if (ts.isElementAccessExpression(n)) code = "ts/bounds-out-of-range"
  else if (ts.isNonNullExpression(n)) code = "ts/unsafe-non-null-assertion"
  else if (ts.isForStatement(n) || ts.isWhileStatement(n) || ts.isDoStatement(n) || ts.isForOfStatement(n) || ts.isForInStatement(n)) code = "ts/non-termination"
  else if (ts.isIfStatement(n)) code = "ts/unreachable-or-assertion-fail"
  else if (ts.isNewExpression(n) && ts.isIdentifier(n.expression) && n.expression.text.endsWith("Array")) code = "ts/integer-overflow-nan"
  if (code !== undefined)
    m.offer(
      s,
      {
        node: ts.isIfStatement(n) ? n.expression : n,
        ...(ts.isIfStatement(n) ? { branchGuard: true as const } : {}),
        code,
        property: n.getText(),
        message: reason,
        remediation: "Use a supported expression and control-flow form for this check.",
        why: reason,
      },
      frame
    )
  ts.forEachChild(n, (c) => summarizeMissing(host, c, s, reason, frame))
}
export { summarizeMissing }

export const hoistFunctions = (host: ExprHost, statements: readonly TsStatement[], state: FlowState): void => {
  const { model: m } = host
  const { ts } = m
  for (const n of statements) {
    if (ts.isFunctionDeclaration(n) && n.body !== undefined && n.name !== undefined) {
      const key = symbolCell(m, n.name)
      if (key !== undefined) state.cells.set(key, value({ kind: "fn", fn: n }))
    }
  }
}

export const runStatements = (host: StatementHost, block: readonly TsStatement[], starting: FlowState, frame?: Frame): Flow[] => {
  hoistFunctions(host, block, starting)
  let paths: Flow[] = [normal(starting)]
  for (const [i, n] of block.entries()) {
    const next = paths.filter((p) => p.completion === "next")
    const complete = paths.filter((p) => p.completion !== "next")
    if (next.length === 0) {
      if (isDeclaration(host, n)) continue
      if (!complete.length || complete.some((p) => p.state.gaps.size > 0)) return paths
      const m = host.model
      m.offer(
        starting,
        {
          node: n,
          code: "ts/unreachable-or-assertion-fail",
          bad: FALSE,
          unreachable: true,
          property: "statement reachability",
          message: `Unreachable statement \`${n.getText().split("\n")[0]}\` after a control-flow exit.`,
          remediation: "Remove the dead code or correct the preceding control-flow exit.",
        },
        frame
      )
      return paths
    }
    if (!frame?.secondary || host.model.directHelpers.has(frame.fn)) host.model.entered.add(n)
    if (!host.model.canStep(next[0]!.state)) {
      const capped = next[0]!.state
      capped.gaps.add("path exploration bound exhausted")
      for (const pending of block.slice(i)) summarizeMissing(host, pending, capped, "path exploration bound exhausted", frame)
      return [...complete, normal(capped)]
    }
    // Keep small loop backedge partitions separate. Ranking functions can
    // use different linear constraints on either side of the branch.
    const successors = next.flatMap((p) => runStatement(host, n, p.state, frame))
    const out = successors.length > 3 ? joinPaths(successors) : successors
    paths = compress(host.model, [...complete, ...out])
  }
  return paths
}

export const runDeclarations = (host: StatementHost, statements: readonly import("typescript").VariableDeclaration[], state: FlowState, frame?: Frame): Flow[] => {
  let paths: Flow[] = [normal(state)]
  for (const n of statements) {
    paths = paths.flatMap((p) => {
      if (p.completion !== "next") return [p]
      const initial =
        n.initializer === undefined ? [{ state: p.state, value: uninitialized(host.model, p.state, n), thrown: false }] : evaluate(host, n.initializer, p.state, frame)
      return initial.flatMap((out): Flow[] => {
        if (out.thrown) return [{ state: out.state, completion: "throw", value: out.value }]
        return bindPattern(host, out.state, n.name, out.value, frame).map((v): Flow => (v.thrown ? { state: v.state, completion: "throw", value: v.value } : normal(v.state)))
      })
    })
  }
  return paths
}

const branchStmt = (host: StatementHost, stmt: import("typescript").IfStatement, s: FlowState, frame?: Frame): Flow[] =>
  evaluate(host, stmt.expression, s, frame).flatMap((r): Flow[] => {
    if (r.thrown) return [{ state: r.state, completion: "throw", value: r.value }]
    const guard = truthOf(observe(r.value))
    const m = host.model
    const check = (target: TsNode, branch: Term, name: string): void =>
      m.offer(
        r.state,
        {
          node: target,
          code: "ts/unreachable-or-assertion-fail",
          bad: branch,
          ...(name === "then" ? { branchGuard: true as const } : {}),
          unreachable: true,
          property: `${name} branch is reachable`,
          message: `The ${name} branch of \`${stmt.expression.getText()}\` is unreachable.`,
          remediation: "Correct the conditions or remove the dead branch.",
        },
        frame
      )
    check(stmt.expression, guard, "then")
    if (stmt.elseStatement !== undefined) check(stmt.elseStatement, not(guard), "else")
    const cond = knownGuard(r.state.facts, guard)
    const yes = cond !== false ? runStatement(host, stmt.thenStatement, cond === true ? r.state : fork(r.state, guard), frame) : []
    const no =
      cond !== true
        ? stmt.elseStatement !== undefined
          ? runStatement(host, stmt.elseStatement, cond === false ? r.state : fork(r.state, not(guard)), frame)
          : [normal(cond === false ? r.state : fork(r.state, not(guard)))]
        : []
    return [...yes, ...no]
  })

const switchStmt = (host: StatementHost, stmt: import("typescript").SwitchStatement, s: FlowState, frame?: Frame): Flow[] => {
  const m = host.model
  const { ts } = m
  const runClause = (i: number, st: FlowState): Flow[] => {
    let paths: Flow[] = [normal(st)]
    for (const clause of stmt.caseBlock.clauses.slice(i)) {
      paths = paths.flatMap((p) => (p.completion === "next" ? runStatements(host, clause.statements, p.state, frame) : [p]))
    }
    return paths.map((p) => (p.completion === "break" && p.label === undefined ? normal(p.state) : p))
  }
  return evaluate(host, stmt.expression, s, frame).flatMap((entered): Flow[] => {
    if (entered.thrown) return [{ state: entered.state, completion: "throw", value: entered.value }]
    let rest = [entered.state]
    const out: Flow[] = []
    let fallback: number | undefined
    for (const [i, clause] of stmt.caseBlock.clauses.entries()) {
      if (ts.isDefaultClause(clause)) {
        fallback = i
        continue
      }
      rest = rest.flatMap((st) =>
        evaluate(host, clause.expression, st, frame).flatMap((pattern) => {
          if (pattern.thrown) {
            out.push({ state: pattern.state, completion: "throw", value: pattern.value })
            return []
          }
          const eq = equalValues(entered.value, pattern.value) ?? m.fresh("switch discriminant comparison", "Bool", false)
          if (constOf(eq) !== false) out.push(...runClause(i, fork(pattern.state, eq)))
          return constOf(eq) !== true ? [fork(pattern.state, not(eq))] : []
        })
      )
    }
    return [...out, ...rest.flatMap((st) => (fallback !== undefined ? runClause(fallback, st) : [normal(st)]))]
  })
}

const tryStmt = (host: StatementHost, stmt: import("typescript").TryStatement, state: FlowState, frame?: Frame): Flow[] => {
  const s = cloneFlow(state)
  s.catchDepth++
  const attempted = runStatement(host, stmt.tryBlock, s, frame)
  const caught = attempted.flatMap((a) => {
    a.state.catchDepth--
    if (a.completion !== "throw" || stmt.catchClause === undefined) return [a]
    const decl = stmt.catchClause.variableDeclaration
    const block = stmt.catchClause.block
    if (!decl) return runStatement(host, block, a.state, frame)
    return bindPattern(host, a.state, decl.name, a.value ?? OBJECT, frame).flatMap((v): Flow[] =>
      v.thrown ? [{ state: v.state, completion: "throw", value: v.value }] : runStatement(host, block, v.state, frame)
    )
  })
  return stmt.finallyBlock === undefined
    ? caught
    : caught.flatMap((p) => runStatement(host, stmt.finallyBlock!, p.state, frame).map((f) => (f.completion === "next" ? { ...p, state: f.state } : f)))
}

export const runStatement = (host: StatementHost, stmt: TsStatement, state: FlowState, frame?: Frame, label?: string): Flow[] => {
  const { model: m } = host
  const { ts } = m
  if (isDeclaration(host, stmt)) return [normal(state)]
  if (ts.isBlock(stmt)) return runStatements(host, stmt.statements, state, frame)
  if (ts.isVariableStatement(stmt)) return runDeclarations(host, stmt.declarationList.declarations, state, frame)
  if (ts.isExpressionStatement(stmt)) {
    return evaluate(host, stmt.expression, state, frame).map((p) => (p.thrown ? { state: p.state, completion: "throw", value: p.value } : normal(p.state)))
  }
  if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) {
    if (stmt.expression === undefined) return [{ state, completion: ts.isThrowStatement(stmt) ? "throw" : "return", value: UNDEF }]
    // An explicit branch guard already carries this reachability check.
    // A join can lose its last guard even when the concrete siblings kept theirs.
    // Reachability is existential: include that predecessor in the disjunction.
    if (ts.isReturnStatement(stmt) && ts.isBlock(stmt.parent) && !ts.isIfStatement(stmt.parent.parent)) {
      m.offer(
        state,
        {
          node: stmt,
          code: "ts/unreachable-or-assertion-fail",
          unreachable: true,
          pathOnly: true,
          property: "return is reachable",
          message: `Return \`${stmt.getText()}\` is unreachable along the preceding conditions.`,
          remediation: "Correct the preceding conditions or remove the dead fallback.",
        },
        frame
      )
    }
    return evaluate(host, stmt.expression, state, frame).map((p) => ({
      state: p.state,
      completion: p.thrown || ts.isThrowStatement(stmt) ? "throw" : "return",
      value: p.value,
    }))
  }
  if (ts.isIfStatement(stmt)) return branchStmt(host, stmt, state, frame)
  if (ts.isSwitchStatement(stmt)) return switchStmt(host, stmt, state, frame)
  if (ts.isTryStatement(stmt)) return tryStmt(host, stmt, state, frame)
  if (ts.isForStatement(stmt) || ts.isWhileStatement(stmt) || ts.isDoStatement(stmt) || ts.isForOfStatement(stmt) || ts.isForInStatement(stmt)) {
    return [...host.loop(stmt, state, frame, label)]
  }
  if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) {
    return [{ state, completion: ts.isBreakStatement(stmt) ? "break" : "continue", ...(stmt.label !== undefined ? { label: stmt.label.text } : {}) }]
  }
  if (ts.isLabeledStatement(stmt)) {
    return runStatement(host, stmt.statement, state, frame, stmt.label.text).map((f) => (f.completion === "break" && f.label === stmt.label.text ? normal(f.state) : f))
  }
  if (ts.isClassDeclaration(stmt)) {
    if (hasClassModifier(m, stmt, ts.ModifierFlags.Ambient)) return [normal(state)]
    return defineClass(host, stmt, state, frame).map((p) => {
      if (p.thrown) return { state: p.state, completion: "throw", value: p.value }
      const key = classCell(m, stmt)
      if (key !== undefined) p.state.cells.set(key, p.value)
      return normal(p.state)
    })
  }
  if (ts.isExportAssignment(stmt)) {
    return evaluate(host, stmt.expression, state, frame).map((p) => {
      if (p.thrown) return { state: p.state, completion: "throw", value: p.value }
      p.state.cells.set(moduleDefaultCell(stmt), p.value)
      return normal(p.state)
    })
  }
  const why = `statement ${ts.SyntaxKind[stmt.kind]} is unmodelled`
  state.gaps.add(why)
  summarizeMissing(host, stmt, state, why, frame)
  return [normal(state)]
}

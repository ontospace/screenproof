import { flatMapAsync, mapAsync } from "../../lang/ts/async"
import { runEnum } from "./float-enum"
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
  | import("../../lang/ts").ForStatement
  | import("../../lang/ts").WhileStatement
  | import("../../lang/ts").DoStatement
  | import("../../lang/ts").ForOfStatement
  | import("../../lang/ts").ForInStatement
export interface StatementHost extends ExprHost {
  readonly loop: (node: LoopNode, state: FlowState, frame?: Frame, label?: string) => Promise<readonly Flow[]>
}

export const normal = (state: FlowState): Flow => ({ state, completion: "next" })
export const isDeclaration = (host: ExprHost, n: TsStatement): boolean => {
  const { ts } = host.model
  return (
    (ts.isEnumDeclaration(n) && (ts.getCombinedModifierFlags(n) & (ts.ModifierFlags.Ambient | ts.ModifierFlags.Const)) !== 0) ||
    ts.isFunctionDeclaration(n) ||
    ts.isImportDeclaration(n) ||
    ts.isExportDeclaration(n) ||
    ts.isInterfaceDeclaration(n) ||
    ts.isTypeAliasDeclaration(n) ||
    ts.isEmptyStatement(n)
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

export const hoistFunctions = async (host: ExprHost, statements: readonly TsStatement[], state: FlowState): Promise<void> => {
  const { model: m } = host
  const { ts } = m
  for (const n of statements) {
    if (ts.isFunctionDeclaration(n) && n.body !== undefined && n.name !== undefined) {
      const key = await symbolCell(m, n.name)
      if (key !== undefined) state.cells.set(key, value({ kind: "fn", fn: n }))
    }
  }
}

export const runStatements = async (host: StatementHost, block: readonly TsStatement[], starting: FlowState, frame?: Frame): Promise<Flow[]> => {
  await hoistFunctions(host, block, starting)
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
    const successors = await flatMapAsync(next, async (p) => await runStatement(host, n, p.state, frame))
    const out = successors.length > 3 ? joinPaths(successors) : successors
    paths = compress(host.model, [...complete, ...out])
  }
  return paths
}

export const runDeclarations = async (
  host: StatementHost,
  statements: readonly import("../../lang/ts").VariableDeclaration[],
  state: FlowState,
  frame?: Frame
): Promise<Flow[]> => {
  let paths: Flow[] = [normal(state)]
  for (const n of statements) {
    paths = await flatMapAsync(paths, async (p) => {
      if (p.completion !== "next") return [p]
      const initial: readonly (Awaited<ReturnType<typeof evaluate>>[number] | { state: FlowState; value: NonNullable<Flow["value"]>; thrown: false })[] =
        n.initializer === undefined
          ? [{ state: p.state, value: await uninitialized(host.model, p.state, n), thrown: false as const }]
          : await evaluate(host, n.initializer, p.state, frame)
      return await flatMapAsync(initial, async (out): Promise<Flow[]> => {
        if (out.thrown) return [{ state: out.state, completion: "throw", value: out.value }]
        return (await bindPattern(host, out.state, n.name, out.value, frame)).map((v): Flow =>
          v.thrown ? { state: v.state, completion: "throw", value: v.value } : normal(v.state)
        )
      })
    })
  }
  return paths
}

const branchStmt = async (host: StatementHost, stmt: import("../../lang/ts").IfStatement, s: FlowState, frame?: Frame): Promise<Flow[]> =>
  await flatMapAsync(await evaluate(host, stmt.expression, s, frame), async (r): Promise<Flow[]> => {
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
    const yes = cond !== false ? await runStatement(host, stmt.thenStatement, cond === true ? r.state : fork(r.state, guard), frame) : []
    const no =
      cond !== true
        ? stmt.elseStatement !== undefined
          ? await runStatement(host, stmt.elseStatement, cond === false ? r.state : fork(r.state, not(guard)), frame)
          : [normal(cond === false ? r.state : fork(r.state, not(guard)))]
        : []
    return [...yes, ...no]
  })

const switchStmt = async (host: StatementHost, stmt: import("../../lang/ts").SwitchStatement, s: FlowState, frame?: Frame): Promise<Flow[]> => {
  const m = host.model
  const { ts } = m
  const runClause = async (i: number, st: FlowState): Promise<Flow[]> => {
    let paths: Flow[] = [normal(st)]
    for (const clause of stmt.caseBlock.clauses.slice(i)) {
      paths = await flatMapAsync(paths, async (p) => (p.completion === "next" ? await runStatements(host, clause.statements, p.state, frame) : [p]))
    }
    return paths.map((p) => (p.completion === "break" && p.label === undefined ? normal(p.state) : p))
  }
  return await flatMapAsync(await evaluate(host, stmt.expression, s, frame), async (entered): Promise<Flow[]> => {
    if (entered.thrown) return [{ state: entered.state, completion: "throw", value: entered.value }]
    let rest = [entered.state]
    const out: Flow[] = []
    let fallback: number | undefined
    for (const [i, clause] of stmt.caseBlock.clauses.entries()) {
      if (ts.isDefaultClause(clause)) {
        fallback = i
        continue
      }
      rest = await flatMapAsync(
        rest,
        async (st) =>
          await flatMapAsync(await evaluate(host, clause.expression, st, frame), async (pattern) => {
            if (pattern.thrown) {
              out.push({ state: pattern.state, completion: "throw", value: pattern.value })
              return []
            }
            const eq = equalValues(entered.value, pattern.value) ?? m.fresh("switch discriminant comparison", "Bool", false)
            if (constOf(eq) !== false) out.push(...(await runClause(i, fork(pattern.state, eq))))
            return constOf(eq) !== true ? [fork(pattern.state, not(eq))] : []
          })
      )
    }
    return [...out, ...(await flatMapAsync(rest, async (st) => (fallback !== undefined ? await runClause(fallback, st) : [normal(st)])))]
  })
}

const tryStmt = async (host: StatementHost, stmt: import("../../lang/ts").TryStatement, state: FlowState, frame?: Frame): Promise<Flow[]> => {
  const s = cloneFlow(state)
  s.catchDepth++
  const attempted = await runStatement(host, stmt.tryBlock, s, frame)
  const caught = await flatMapAsync(attempted, async (a) => {
    a.state.catchDepth--
    if (a.completion !== "throw" || stmt.catchClause === undefined) return [a]
    const decl = stmt.catchClause.variableDeclaration
    const block = stmt.catchClause.block
    if (!decl) return await runStatement(host, block, a.state, frame)
    return await flatMapAsync(await bindPattern(host, a.state, decl.name, a.value ?? OBJECT, frame), async (v): Promise<Flow[]> =>
      v.thrown ? [{ state: v.state, completion: "throw", value: v.value }] : await runStatement(host, block, v.state, frame)
    )
  })
  return stmt.finallyBlock === undefined
    ? caught
    : await flatMapAsync(caught, async (p) => (await runStatement(host, stmt.finallyBlock!, p.state, frame)).map((f) => (f.completion === "next" ? { ...p, state: f.state } : f)))
}

export const runStatement = async (host: StatementHost, stmt: TsStatement, state: FlowState, frame?: Frame, label?: string): Promise<Flow[]> => {
  const { model: m } = host
  const { ts } = m
  if (isDeclaration(host, stmt)) return [normal(state)]
  if (ts.isBlock(stmt)) return await runStatements(host, stmt.statements, state, frame)
  if (ts.isVariableStatement(stmt)) return await runDeclarations(host, stmt.declarationList.declarations, state, frame)
  if (ts.isExpressionStatement(stmt)) {
    return (await evaluate(host, stmt.expression, state, frame)).map((p) => (p.thrown ? { state: p.state, completion: "throw", value: p.value } : normal(p.state)))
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
    return (await evaluate(host, stmt.expression, state, frame)).map((p) => ({
      state: p.state,
      completion: p.thrown || ts.isThrowStatement(stmt) ? "throw" : "return",
      value: p.value,
    }))
  }
  if (ts.isIfStatement(stmt)) return await branchStmt(host, stmt, state, frame)
  if (ts.isSwitchStatement(stmt)) return await switchStmt(host, stmt, state, frame)
  if (ts.isTryStatement(stmt)) return await tryStmt(host, stmt, state, frame)
  if (ts.isForStatement(stmt) || ts.isWhileStatement(stmt) || ts.isDoStatement(stmt) || ts.isForOfStatement(stmt) || ts.isForInStatement(stmt)) {
    return [...(await host.loop(stmt, state, frame, label))]
  }
  if (ts.isBreakStatement(stmt) || ts.isContinueStatement(stmt)) {
    return [{ state, completion: ts.isBreakStatement(stmt) ? "break" : "continue", ...(stmt.label !== undefined ? { label: stmt.label.text } : {}) }]
  }
  if (ts.isLabeledStatement(stmt)) {
    return (await runStatement(host, stmt.statement, state, frame, stmt.label.text)).map((f) => (f.completion === "break" && f.label === stmt.label.text ? normal(f.state) : f))
  }
  if (ts.isEnumDeclaration(stmt)) return await runEnum(host, stmt, state, frame)
  if (ts.isClassDeclaration(stmt)) {
    if (hasClassModifier(m, stmt, ts.ModifierFlags.Ambient)) return [normal(state)]
    return await mapAsync(await defineClass(host, stmt, state, frame), async (p) => {
      if (p.thrown) return { state: p.state, completion: "throw", value: p.value }
      const key = await classCell(m, stmt)
      if (key !== undefined) p.state.cells.set(key, p.value)
      return normal(p.state)
    })
  }
  if (ts.isExportAssignment(stmt)) {
    return (await evaluate(host, stmt.expression, state, frame)).map((p) => {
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

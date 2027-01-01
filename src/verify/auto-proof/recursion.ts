// Direct and mutually recursive (SCC) termination analyzer for auto-proof.
import { unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { getLC, isIdent, mutatedNames, signedNum } from "./mutation-guards"
import type { RecursionIssue, RecursionProof } from "./types"

type FnNode = import("typescript").FunctionDeclaration | import("typescript").FunctionExpression | import("typescript").ArrowFunction | import("typescript").MethodDeclaration

const smallerMeasure = (ts: TsModule, arg: TsExpression, param: string): string | undefined => {
  const u = unwrapExpr(ts, arg)
  if (ts.isBinaryExpression(u)) {
    const l = unwrapExpr(ts, u.left)
    const r = signedNum(ts, u.right)
    if (
      isIdent(ts, l) &&
      l.text === param &&
      r !== undefined &&
      ((u.operatorToken.kind === ts.SyntaxKind.MinusToken && r > 0) || (u.operatorToken.kind === ts.SyntaxKind.SlashToken && r >= 2))
    )
      return param
  }
  if (ts.isCallExpression(u) && ts.isPropertyAccessExpression(u.expression)) {
    const m = u.expression.name.text
    if ((m === "floor" || m === "trunc") && u.arguments.length === 1 && u.expression.expression.getText() === "Math") return smallerMeasure(ts, u.arguments[0]!, param)
    const recv = unwrapExpr(ts, u.expression.expression)
    if (m === "slice" && isIdent(ts, recv) && recv.text === param && u.arguments.length >= 1 && (signedNum(ts, u.arguments[0]!) ?? 0) > 0) return `${param}.length`
  }
  if (
    ts.isPropertyAccessExpression(u) &&
    isIdent(ts, unwrapExpr(ts, u.expression)) &&
    (unwrapExpr(ts, u.expression) as import("typescript").Identifier).text === param &&
    /^(?:next|left|right|parent|children)$/.test(u.name.text)
  ) {
    return `${param} (structural)`
  }
  return undefined
}

const containsCallTo = (ts: TsModule, root: TsNode, targetNames: ReadonlySet<string>): boolean => {
  let found = false
  const scan = (n: TsNode): void => {
    if (found || (ts.isFunctionLike(n) && n !== root)) return
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && targetNames.has(n.expression.text)) {
      found = true
      return
    }
    ts.forEachChild(n, scan)
  }
  scan(root)
  return found
}

const hasExitSkippingSet = (ts: TsModule, root: TsNode, targetNames: ReadonlySet<string>): boolean => {
  if (ts.isReturnStatement(root) || ts.isThrowStatement(root)) return !containsCallTo(ts, root, targetNames)
  if (ts.isBlock(root)) {
    return root.statements.some((s) => (ts.isReturnStatement(s) || ts.isThrowStatement(s)) && !containsCallTo(ts, s, targetNames))
  }
  return false
}

const checkFnRec = (ts: TsModule, sf: TsSourceFile, name: string, fn: FnNode, issues: RecursionIssue[], proofs: RecursionProof[]): void => {
  if (fn.body === undefined || !ts.isBlock(fn.body)) return
  const params = fn.parameters.map((p) => (ts.isIdentifier(p.name) ? p.name.text : "")).filter((s) => s.length > 0)
  const selfSet = new Set([name])
  const calls: { readonly node: import("typescript").CallExpression; readonly guarded: boolean }[] = []
  let sawBase = false
  let hasFx = false
  const visit = (n: TsNode, g: boolean): void => {
    if (ts.isFunctionLike(n) && n !== fn) return
    if (ts.isAwaitExpression(n) || ts.isYieldExpression(n)) hasFx = true
    if (ts.isIfStatement(n)) {
      if (hasExitSkippingSet(ts, n.thenStatement, selfSet) || (n.elseStatement !== undefined && hasExitSkippingSet(ts, n.elseStatement, selfSet))) sawBase = true
      visit(n.expression, g)
      visit(n.thenStatement, true)
      if (n.elseStatement !== undefined) visit(n.elseStatement, true)
      return
    }
    if (ts.isConditionalExpression(n)) {
      if (!containsCallTo(ts, n.whenTrue, selfSet) || !containsCallTo(ts, n.whenFalse, selfSet)) sawBase = true
      visit(n.condition, g)
      visit(n.whenTrue, true)
      visit(n.whenFalse, true)
      return
    }
    if (ts.isSwitchStatement(n)) {
      if (n.caseBlock.clauses.some((cl) => !containsCallTo(ts, cl, selfSet))) sawBase = true
      ts.forEachChild(n, (c) => visit(c, true))
      return
    }
    if (ts.isForStatement(n) || ts.isWhileStatement(n) || ts.isForOfStatement(n)) {
      sawBase = true
      ts.forEachChild(n, (c) => visit(c, true))
      return
    }
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === name) calls.push({ node: n, guarded: g })
    ts.forEachChild(n, (c) => visit(c, g))
  }
  for (const stmt of fn.body.statements) {
    visit(stmt, false)
    if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) {
      if (!containsCallTo(ts, stmt, selfSet) && calls.every((c) => c.guarded)) sawBase = true
      break
    }
  }
  if (calls.length === 0) return
  const unguarded = calls.find((c) => !c.guarded)
  if (unguarded !== undefined && !sawBase) {
    const lc = getLC(sf, unguarded.node)
    issues.push({ fnName: name, line: lc.line, column: lc.column, reason: `function "${name}" calls itself unconditionally with no base case` })
    return
  }
  const mutated = mutatedNames(ts, fn.body)
  if (
    !hasFx &&
    params.length > 0 &&
    calls.every(
      (c) =>
        c.node.arguments.length === fn.parameters.length &&
        c.node.arguments.every((a, i) => {
          const u = unwrapExpr(ts, a)
          return params[i] !== undefined && isIdent(ts, u) && u.text === params[i] && !mutated.has(params[i]!)
        })
    )
  ) {
    const lc = getLC(sf, calls[0]!.node)
    issues.push({ fnName: name, line: lc.line, column: lc.column, reason: `recursive call "${name}(${params.join(", ")})" passes all parameters unchanged` })
    return
  }
  if (!sawBase && calls.length > 0 && !hasFx) {
    const lastStmt = fn.body.statements[fn.body.statements.length - 1]
    const allGuarded = calls.every((c) => c.guarded)
    const isImplicitVoidBase = allGuarded && (lastStmt === undefined || !(ts.isReturnStatement(lastStmt) || ts.isThrowStatement(lastStmt)))
    if (!isImplicitVoidBase) {
      const lc = getLC(sf, calls[0]!.node)
      issues.push({ fnName: name, line: lc.line, column: lc.column, reason: `function "${name}" has no reachable base case skipping recursion` })
      return
    }
  }
  for (const c of calls) {
    for (let i = 0; i < c.node.arguments.length; i += 1) {
      const m = params[i] !== undefined ? smallerMeasure(ts, c.node.arguments[i]!, params[i]!) : undefined
      if (m !== undefined) {
        proofs.push({ fnName: name, line: getLC(sf, fn).line, rankingExpr: m })
        return
      }
    }
  }
}

const findMutualRecursionSccs = (ts: TsModule, sf: TsSourceFile, fns: ReadonlyMap<string, FnNode>, issues: RecursionIssue[]): void => {
  const edges = new Map<string, Set<string>>()
  for (const [name, fn] of fns) {
    const targets = new Set<string>()
    const scan = (n: TsNode): void => {
      if (ts.isFunctionLike(n) && n !== fn) return
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && fns.has(n.expression.text)) targets.add(n.expression.text)
      ts.forEachChild(n, scan)
    }
    if (fn.body !== undefined) scan(fn.body)
    edges.set(name, targets)
  }
  let idx = 0
  const indices = new Map<string, number>()
  const low = new Map<string, number>()
  const onStack = new Set<string>()
  const stack: string[] = []
  const sccs: string[][] = []
  const strongConnect = (v: string): void => {
    indices.set(v, idx)
    low.set(v, idx)
    idx += 1
    stack.push(v)
    onStack.add(v)
    for (const w of edges.get(v) ?? []) {
      const lowV = low.get(v)
      if (!indices.has(w)) {
        strongConnect(w)
        const nextLowV = low.get(v)
        const lowW = low.get(w)
        if (nextLowV !== undefined && lowW !== undefined) low.set(v, Math.min(nextLowV, lowW))
      } else if (onStack.has(w)) {
        const idxW = indices.get(w)
        if (lowV !== undefined && idxW !== undefined) low.set(v, Math.min(lowV, idxW))
      }
    }
    if (low.get(v) === indices.get(v)) {
      const comp: string[] = []
      while (true) {
        const w = stack.pop()
        if (w === undefined) break
        onStack.delete(w)
        comp.push(w)
        if (w === v) break
      }
      if (comp.length >= 2) sccs.push(comp)
    }
  }
  for (const name of fns.keys()) if (!indices.has(name)) strongConnect(name)

  for (const comp of sccs) {
    const compSet = new Set(comp)
    const hasBaseCase = comp.some((name) => {
      const fn = fns.get(name)
      if (fn === undefined || fn.body === undefined) return false
      if (!ts.isBlock(fn.body)) {
        const bodyExpr = unwrapExpr(ts, fn.body)
        if (ts.isConditionalExpression(bodyExpr)) {
          return !containsCallTo(ts, bodyExpr.whenTrue, compSet) || !containsCallTo(ts, bodyExpr.whenFalse, compSet)
        }
        if (
          ts.isBinaryExpression(bodyExpr) &&
          (bodyExpr.operatorToken.kind === ts.SyntaxKind.BarBarToken || bodyExpr.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)
        ) {
          if (!containsCallTo(ts, bodyExpr.left, compSet)) return true
        }
        return !containsCallTo(ts, bodyExpr, compSet)
      }
      let ok = false
      let sawUnguarded = false
      let sawCall = false
      const scan = (n: TsNode, guarded: boolean): void => {
        if (ok || (ts.isFunctionLike(n) && n !== fn)) return
        if (ts.isIfStatement(n)) {
          if (hasExitSkippingSet(ts, n.thenStatement, compSet) || (n.elseStatement !== undefined && hasExitSkippingSet(ts, n.elseStatement, compSet))) {
            ok = true
            return
          }
          scan(n.expression, guarded)
          scan(n.thenStatement, true)
          if (n.elseStatement !== undefined) scan(n.elseStatement, true)
          return
        }
        if (ts.isForStatement(n) || ts.isWhileStatement(n) || ts.isForOfStatement(n)) {
          ok = true
          return
        }
        if (ts.isConditionalExpression(n)) {
          if (!containsCallTo(ts, n.whenTrue, compSet) || !containsCallTo(ts, n.whenFalse, compSet)) {
            ok = true
            return
          }
          scan(n.condition, guarded)
          scan(n.whenTrue, true)
          scan(n.whenFalse, true)
          return
        }
        if (ts.isBinaryExpression(n) && (n.operatorToken.kind === ts.SyntaxKind.BarBarToken || n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken)) {
          if (!containsCallTo(ts, n.left, compSet)) {
            ok = true
            return
          }
          scan(n.left, guarded)
          scan(n.right, true)
          return
        }
        if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && compSet.has(n.expression.text)) {
          sawCall = true
          if (!guarded) sawUnguarded = true
        }
        ts.forEachChild(n, (c) => scan(c, guarded))
      }
      for (const stmt of fn.body.statements) {
        if (ok) break
        scan(stmt, false)
        if (ts.isReturnStatement(stmt) || ts.isThrowStatement(stmt)) {
          if (!containsCallTo(ts, stmt, compSet) && !sawUnguarded) ok = true
          break
        }
      }
      if (!ok && sawCall && !sawUnguarded) {
        const lastStmt = fn.body.statements[fn.body.statements.length - 1]
        if (lastStmt === undefined || !(ts.isReturnStatement(lastStmt) || ts.isThrowStatement(lastStmt))) ok = true
      }
      return ok
    })
    if (!hasBaseCase) {
      const rep = comp[0]
      const repFn = rep !== undefined ? fns.get(rep) : undefined
      if (rep === undefined || repFn === undefined) continue
      const lc = getLC(sf, repFn)
      issues.push({
        fnName: rep,
        line: lc.line,
        column: lc.column,
        reason: `mutually recursive cycle (${comp.join(" -> ")} -> ${rep}) has no base case`,
      })
    }
  }
}

const collectScopeFunctions = (ts: TsModule, stmts: readonly import("typescript").Statement[]): Map<string, FnNode> => {
  const scopeFns = new Map<string, FnNode>()
  for (const s of stmts) {
    if (ts.isFunctionDeclaration(s) && s.name !== undefined) {
      scopeFns.set(s.name.text, s)
    } else if (ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations) {
        if (ts.isIdentifier(d.name) && d.initializer !== undefined) {
          const init = unwrapExpr(ts, d.initializer)
          if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) scopeFns.set(d.name.text, init)
        }
      }
    }
  }
  return scopeFns
}

/** Detect non-terminating direct/mutual recursion and terminating structural/numeric recursion. */
export const analyzeRecursionInFile = (ts: TsModule, sf: TsSourceFile): { readonly issues: readonly RecursionIssue[]; readonly proofs: readonly RecursionProof[] } => {
  const issues: RecursionIssue[] = []
  const proofs: RecursionProof[] = []
  const visit = (n: TsNode): void => {
    if (ts.isSourceFile(n) || ts.isBlock(n)) {
      const scopeFns = collectScopeFunctions(ts, n.statements)
      if (scopeFns.size >= 2) findMutualRecursionSccs(ts, sf, scopeFns, issues)
    }
    if (ts.isFunctionDeclaration(n) && n.name !== undefined) {
      checkFnRec(ts, sf, n.name.text, n, issues, proofs)
    } else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const init = unwrapExpr(ts, n.initializer)
      if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) {
        checkFnRec(ts, sf, n.name.text, init, issues, proofs)
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(sf)
  return { issues, proofs }
}

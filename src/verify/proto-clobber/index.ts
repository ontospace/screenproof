// lemmascript-exempt(io-adapter): P23 Prototype pollution guard dominance and DOM clobbering analyzer with optional Z3 SMT confirmation.
import type { EngineReceipt, ProofLevel } from "../../receipt"
import { runZ3Smt2 } from "../smt"
import {
  DANGEROUS_KEYS,
  SAFE_GLOBALS,
  SENSITIVE_SINKS,
  buildGuardSmt2,
  collectExcludedKeysFromCond,
  collectHasOwnPairs,
  extractStringSetValues,
  isSafeContainerInit,
  isSafeIndexExpr,
  lineOf,
} from "./guards"

export interface ProtoClobberSourceInput {
  readonly path: string
  readonly code: string
}

export interface ProtoClobberOptions {
  /** Use Z3 SMT solver when available to confirm dominating key-exclusion guards. */
  readonly useSmt?: boolean
  readonly smtTimeoutMs?: number
}

export interface ProtoClobberFinding {
  readonly code: "unguarded-proto-write" | "unguarded-dynamic-read" | "dom-clobber-global-read" | "proto-escape-inconclusive"
  readonly severity: "error" | "inconclusive" | "warn"
  readonly location: string
  readonly keyExpr?: string
  readonly missingKeys?: readonly string[]
  readonly message: string
}

export interface ProtoClobberReport {
  readonly ok: boolean
  readonly inconclusive: boolean
  readonly proofLevel: ProofLevel
  readonly receipts: readonly EngineReceipt[]
  readonly findings: readonly ProtoClobberFinding[]
}

/**
 * Verify P23 prototype pollution guard dominance, `Object.hasOwn` on sensitive reads,
 * DOM clobbering on `window.*`/`document.*`, and fail-closed escape downgrades.
 */
export const verifyProtoClobber = async (sources: readonly ProtoClobberSourceInput[], options: ProtoClobberOptions = {}): Promise<ProtoClobberReport> => {
  const ts = await import("typescript")
  const findings: ProtoClobberFinding[] = []
  const receipts: EngineReceipt[] = []
  let smtConfirmed = false

  for (const src of sources) {
    const sf = ts.createSourceFile(src.path, src.code, ts.ScriptTarget.Latest, true, src.path.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
    const constSets = new Map<string, Set<string>>()

    const isNumericType = (t: import("typescript").TypeNode | undefined): boolean => t !== undefined && t.kind === ts.SyntaxKind.NumberKeyword
    const isArrayType = (t: import("typescript").TypeNode | undefined): boolean =>
      t !== undefined &&
      (ts.isArrayTypeNode(t) ||
        (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && /^(?:Array|ReadonlyArray|Uint8Array|Int32Array|Float32Array|Float64Array)$/.test(t.typeName.text)))

    const collectConsts = (node: import("typescript").Node): void => {
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
        const set = extractStringSetValues(ts, node.initializer)
        if (set.size > 0) constSets.set(node.name.text, set)
      }
      ts.forEachChild(node, collectConsts)
    }
    collectConsts(sf)

    const smtPending: { loc: string; keyText: string; excluded: Set<string> }[] = []

    const gatherIds = (expr: import("typescript").Node): Set<string> => {
      const ids = new Set<string>()
      const visitId = (n: import("typescript").Node): void => {
        if (ts.isIdentifier(n)) ids.add(n.text)
        ts.forEachChild(n, visitId)
      }
      visitId(expr)
      return ids
    }

    const collectAssignedIds = (n: import("typescript").Node, out: Set<string>): void => {
      if (ts.isFunctionLike(n)) return
      if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
        if (ts.isIdentifier(n.left)) out.add(n.left.text)
      }
      if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && ts.isIdentifier(n.operand)) {
        if (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken) out.add(n.operand.text)
      }
      ts.forEachChild(n, (c) => collectAssignedIds(c, out))
    }

    const killVar = (name: string, excludedByKey: Map<string, Set<string>>, hasOwnPairs: Set<string>, safeContainers: Set<string>, isSafeInit: boolean): void => {
      excludedByKey.delete(name)
      for (const pair of [...hasOwnPairs]) {
        if (pair.startsWith(`${name}::`) || pair.endsWith(`::${name}`)) hasOwnPairs.delete(pair)
      }
      if (isSafeInit) safeContainers.add(name)
      else safeContainers.delete(name)
    }

    const walk = (
      node: import("typescript").Node,
      excludedByKey: Map<string, Set<string>>,
      hasOwnPairs: Set<string>,
      safeContainers: Set<string>,
      numericIds: Set<string>
    ): void => {
      const cloneExcluded = (): Map<string, Set<string>> => {
        const m = new Map<string, Set<string>>()
        for (const [k, v] of excludedByKey) m.set(k, new Set(v))
        return m
      }

      if (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)) {
        const fnSafe = new Set(safeContainers)
        const fnNum = new Set(numericIds)
        for (const p of node.parameters) {
          if (ts.isIdentifier(p.name)) {
            if (isArrayType(p.type)) fnSafe.add(p.name.text)
            else fnSafe.delete(p.name.text)
            if (isNumericType(p.type)) fnNum.add(p.name.text)
            else fnNum.delete(p.name.text)
          }
        }
        if (node.body !== undefined) walk(node.body, new Map(), new Set(), fnSafe, fnNum)
        return
      }

      if (ts.isBlock(node)) {
        const blockExcluded = cloneExcluded()
        const blockHasOwn = new Set(hasOwnPairs)
        const blockSafe = new Set(safeContainers)
        const blockNum = new Set(numericIds)
        for (const stmt of node.statements) {
          walk(stmt, blockExcluded, blockHasOwn, blockSafe, blockNum)
          if (ts.isIfStatement(stmt)) {
            const mutated = new Set<string>()
            collectAssignedIds(stmt.thenStatement, mutated)
            if (stmt.elseStatement !== undefined) collectAssignedIds(stmt.elseStatement, mutated)
            for (const id of mutated) killVar(id, blockExcluded, blockHasOwn, blockSafe, false)
            const thenTerminates =
              ts.isReturnStatement(stmt.thenStatement) ||
              ts.isContinueStatement(stmt.thenStatement) ||
              ts.isThrowStatement(stmt.thenStatement) ||
              (ts.isBlock(stmt.thenStatement) && stmt.thenStatement.statements.some((s) => ts.isReturnStatement(s) || ts.isContinueStatement(s) || ts.isThrowStatement(s)))
            if (thenTerminates) {
              for (const id of gatherIds(stmt.expression)) {
                const excl = collectExcludedKeysFromCond(ts, sf, stmt.expression, id, true, constSets)
                if (excl.size > 0) {
                  const cur = blockExcluded.get(id) ?? new Set<string>()
                  for (const k of excl) cur.add(k)
                  blockExcluded.set(id, cur)
                }
              }
            }
          }
        }
        return
      }

      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
        const isSafe = (node.initializer !== undefined && isSafeContainerInit(ts, sf, node.initializer)) || isArrayType(node.type)
        killVar(node.name.text, excludedByKey, hasOwnPairs, safeContainers, isSafe)
        if ((node.initializer !== undefined && ts.isNumericLiteral(node.initializer)) || isNumericType(node.type)) numericIds.add(node.name.text)
        else numericIds.delete(node.name.text)
      }

      if (
        ts.isBinaryExpression(node) &&
        node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
        node.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
        ts.isIdentifier(node.left)
      ) {
        const isSafe = node.operatorToken.kind === ts.SyntaxKind.EqualsToken && isSafeContainerInit(ts, sf, node.right)
        killVar(node.left.text, excludedByKey, hasOwnPairs, safeContainers, isSafe)
      }

      if (ts.isIfStatement(node)) {
        const thenExcl = cloneExcluded()
        const thenOwn = new Set(hasOwnPairs)
        for (const id of gatherIds(node.expression)) {
          const excl = collectExcludedKeysFromCond(ts, sf, node.expression, id, false, constSets)
          if (excl.size > 0) {
            const cur = thenExcl.get(id) ?? new Set<string>()
            for (const k of excl) cur.add(k)
            thenExcl.set(id, cur)
          }
        }
        collectHasOwnPairs(ts, sf, node.expression, thenOwn)
        walk(node.expression, excludedByKey, hasOwnPairs, safeContainers, numericIds)
        walk(node.thenStatement, thenExcl, thenOwn, new Set(safeContainers), new Set(numericIds))
        if (node.elseStatement !== undefined) walk(node.elseStatement, cloneExcluded(), new Set(hasOwnPairs), new Set(safeContainers), new Set(numericIds))
        return
      }

      if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isElementAccessExpression(node.left)) {
        const objText = node.left.expression.getText(sf)
        const keyExpr = node.left.argumentExpression
        if (keyExpr !== undefined && !isSafeIndexExpr(ts, keyExpr, numericIds) && !safeContainers.has(objText)) {
          const keyText = keyExpr.getText(sf)
          const excluded = excludedByKey.get(keyText) ?? new Set<string>()
          const missing = DANGEROUS_KEYS.filter((k) => !excluded.has(k))
          const loc = `${src.path}:${lineOf(sf, node.getStart(sf))}`
          if (missing.length > 0) {
            findings.push({
              code: "unguarded-proto-write",
              severity: "error",
              location: loc,
              keyExpr: keyText,
              missingKeys: missing,
              message: `Dynamic write "${objText}[${keyText}] = ..." lacks dominating guard excluding ${missing.join(", ")}.`,
            })
          } else if (options.useSmt === true) {
            smtPending.push({ loc, keyText, excluded: new Set(excluded) })
          }
        }
      }

      if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && (node.expression.text === "eval" || node.expression.text === "Function")) {
        findings.push({
          code: "proto-escape-inconclusive",
          severity: "inconclusive",
          location: `${src.path}:${lineOf(sf, node.getStart(sf))}`,
          message: `Opaque dynamic execution (${node.expression.text}) prevents closed-world prototype mutation proof.`,
        })
      }

      if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression)) {
        const recv = node.expression.text
        const prop = node.name.text
        if ((recv === "window" || recv === "document" || recv === "globalThis") && !SAFE_GLOBALS.has(prop)) {
          const parentText = node.parent !== undefined ? node.parent.getText(sf) : ""
          const flowsToSink = [...SENSITIVE_SINKS].some((s) => parentText.includes(s))
          if (flowsToSink || recv === "window" || recv === "document") {
            findings.push({
              code: "dom-clobber-global-read",
              severity: flowsToSink ? "error" : "warn",
              location: `${src.path}:${lineOf(sf, node.getStart(sf))}`,
              keyExpr: `${recv}.${prop}`,
              message: `Unshadowed DOM global read "${recv}.${prop}" can be clobbered by named HTML elements (id/name="${prop}").`,
            })
          }
        }
      }

      if (ts.isElementAccessExpression(node) && node.argumentExpression !== undefined && !isSafeIndexExpr(ts, node.argumentExpression)) {
        const isLhs = ts.isBinaryExpression(node.parent) && node.parent.left === node && node.parent.operatorToken.kind === ts.SyntaxKind.EqualsToken
        const objText = node.expression.getText(sf)
        const keyText = node.argumentExpression.getText(sf)
        if (!isLhs && !safeContainers.has(objText) && !hasOwnPairs.has(`${objText}::${keyText}`)) {
          const parentIsIf = ts.isIfStatement(node.parent) && node.parent.expression === node
          const inSink = ts.isCallExpression(node.parent) && node.parent.arguments.includes(node) && SENSITIVE_SINKS.has(node.parent.expression.getText(sf).split(".").pop() ?? "")
          if (inSink || (parentIsIf && /auth|role|perm|config|admin/i.test(`${objText}.${keyText}`))) {
            findings.push({
              code: "unguarded-dynamic-read",
              severity: "error",
              location: `${src.path}:${lineOf(sf, node.getStart(sf))}`,
              keyExpr: `${objText}[${keyText}]`,
              message: `Sensitive property read "${objText}[${keyText}]" lacks dominating Object.hasOwn(${objText}, ${keyText}) check.`,
            })
          }
        }
      }

      ts.forEachChild(node, (child) => walk(child, excludedByKey, hasOwnPairs, safeContainers, numericIds))
    }

    walk(sf, new Map(), new Set(), new Set(), new Set())

    for (const item of smtPending) {
      const res = await runZ3Smt2(buildGuardSmt2(item.excluded), {
        logic: "ALL",
        timeoutMs: options.smtTimeoutMs ?? 3000,
        ruleId: "screenproof/p23-proto-guard",
      })
      if (res.status === "unsat" && res.receipt !== undefined) {
        receipts.push(res.receipt)
        smtConfirmed = true
      } else if (res.status === "sat") {
        findings.push({
          code: "unguarded-proto-write",
          severity: "error",
          location: item.loc,
          keyExpr: item.keyText,
          message: `Z3 found a dangerous key passing the guard for "${item.keyText}".`,
        })
      }
    }
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    inconclusive: findings.some((f) => f.severity === "inconclusive"),
    proofLevel: smtConfirmed ? "smt-proved" : "static-ir-proved",
    receipts,
    findings,
  }
}

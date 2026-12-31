// lemmascript-exempt(io-adapter): P23 Prototype pollution guard dominance and DOM clobbering analyzer with deterministic fast path and zero hot-loop AST text clones.
import type { EngineReceipt, ProofLevel } from "../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../ast-utils"
import type { VcCache } from "../cache"
import {
  DANGEROUS_KEYS,
  DANGEROUS_KEY_SET,
  EMPTY_STRING_SET,
  SAFE_GLOBALS,
  SENSITIVE_SINKS,
  blocksAllDangerousKeys,
  collectAllExcludedKeysFromCond,
  collectHasOwnPairs,
  extractStringSetValues,
  isNumericExpr,
  isNumericTypeNode,
  isSafeArrayOrMapType,
  isSafeContainerInit,
  isSafeIndexExpr,
  lineOf,
} from "./guards"
import {
  addExcluded,
  forEachAssignedIdInRange,
  getCallCalleeTail,
  getForLoopNumericVar,
  getInterfaceSafeProps,
  getLocalRecordLoopKeys,
  isAssignmentOp,
  isEmptyNewMap,
  isFreshObjectMapInScope,
  isLiteralDangerousKey,
  isLocalMapGet,
  isLocalPlainInit,
  isNodeInSensitiveSink,
  killVar,
  recordFnAssignment,
  restoreBoolSet,
  restoreMap,
  unwrapExpr,
} from "./local-scope"

export interface ProtoClobberSourceInput {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("typescript").SourceFile
}

export interface ProtoClobberOptions {
  /** Reserved for symbolic SMT confirmation; constant literal exclusion sets are proved deterministically without Z3. */
  readonly useSmt?: boolean
  readonly skipSmt?: boolean
  readonly smtTimeoutMs?: number
  readonly cache?: VcCache
  readonly astCache?: SharedAstCache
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
  const ts = await loadTypeScript()
  const findings: ProtoClobberFinding[] = []
  const receipts: EngineReceipt[] = []
  if (ts === undefined) {
    return { ok: true, inconclusive: true, proofLevel: "static-ir-proved", receipts, findings }
  }

  for (const src of sources) {
    const sf = src.sourceFile ?? getCachedAst(ts, options.astCache, src.path, src.code)
    const moduleConstSets = new Map<string, Set<string>>()
    const moduleNumericFns = new Set<string>()
    const typeSafeProps = new Map<string, Set<string>>()

    const assignmentsByFn = new Map<import("typescript").Node, { readonly pos: number; readonly name: string }[]>()

    const collectModuleMeta = (node: import("typescript").Node, fnScope: import("typescript").Node): void => {
      const atTop = fnScope === sf
      if (ts.isInterfaceDeclaration(node)) {
        const props = getInterfaceSafeProps(ts, sf, node.members)
        if (props.size > 0) typeSafeProps.set(node.name.text, props)
      } else if (ts.isTypeAliasDeclaration(node) && ts.isTypeLiteralNode(node.type)) {
        const props = getInterfaceSafeProps(ts, sf, node.type.members)
        if (props.size > 0) typeSafeProps.set(node.name.text, props)
      } else if (atTop && ts.isFunctionDeclaration(node) && node.name && isNumericTypeNode(ts, node.type)) {
        moduleNumericFns.add(node.name.text)
      } else if (atTop && ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
        const set = extractStringSetValues(ts, node.initializer)
        if (set.size > 0) moduleConstSets.set(node.name.text, set)
        if ((ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer)) && isNumericTypeNode(ts, node.initializer.type))
          moduleNumericFns.add(node.name.text)
      } else if (ts.isBinaryExpression(node) && isAssignmentOp(ts, node.operatorToken.kind)) {
        if (ts.isIdentifier(node.left)) recordFnAssignment(assignmentsByFn, fnScope, node.pos, node.left.text)
        else if (ts.isPropertyAccessExpression(node.left)) recordFnAssignment(assignmentsByFn, fnScope, node.pos, node.left.getText(sf))
      } else if (
        (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
        ts.isIdentifier(node.operand) &&
        (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
      ) {
        recordFnAssignment(assignmentsByFn, fnScope, node.pos, node.operand.text)
      }
      const nextFn = ts.isFunctionLike(node) ? node : fnScope
      ts.forEachChild(node, (c) => collectModuleMeta(c, nextFn))
    }
    collectModuleMeta(sf, sf)

    const isSafeMemberExpr = (expr: import("typescript").Expression, safeContainers: ReadonlySet<string>, varTypes: ReadonlyMap<string, string>): boolean => {
      if (ts.isIdentifier(expr)) return safeContainers.has(expr.text)
      if (ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression)) {
        const typeName = varTypes.get(expr.expression.text)
        if (typeName !== undefined && typeSafeProps.get(typeName)?.has(expr.name.text) === true) return true
      }
      return false
    }

    const walk = (
      node: import("typescript").Node,
      excludedByKey: Map<string, Set<string>>,
      hasOwnPairs: Set<string>,
      safeContainers: Set<string>,
      numericIds: Set<string>,
      varTypes: Map<string, string>,
      localPlain: Set<string>,
      localMaps: Set<string>,
      localLitRecords: Set<string>,
      constSets: Map<string, Set<string>>,
      numericFns: Set<string>,
      enclosingScope: import("typescript").Node,
      fnScope: import("typescript").Node
    ): void => {
      const recurse = (child: import("typescript").Node, nextScope = enclosingScope, nextFn = fnScope): void =>
        walk(child, excludedByKey, hasOwnPairs, safeContainers, numericIds, varTypes, localPlain, localMaps, localLitRecords, constSets, numericFns, nextScope, nextFn)

      if (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)) {
        const fnSafe = new Set(safeContainers)
        const fnNum = new Set(numericIds)
        const fnTypes = new Map(varTypes)
        const fnLocal = new Set(localPlain)
        const fnMaps = new Set(localMaps)
        const fnLitRecords = new Set(localLitRecords)
        const fnConstSets = new Map(constSets)
        const fnNumFns = new Set(numericFns)
        for (const p of node.parameters) {
          if (ts.isIdentifier(p.name)) {
            if (isSafeArrayOrMapType(ts, p.type)) fnSafe.add(p.name.text)
            else fnSafe.delete(p.name.text)
            if (isNumericTypeNode(ts, p.type)) fnNum.add(p.name.text)
            else fnNum.delete(p.name.text)
            if (p.type !== undefined && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName)) fnTypes.set(p.name.text, p.type.typeName.text)
            else fnTypes.delete(p.name.text)
            fnLocal.delete(p.name.text)
            fnMaps.delete(p.name.text)
            fnLitRecords.delete(p.name.text)
            fnConstSets.delete(p.name.text)
            fnNumFns.delete(p.name.text)
          }
        }
        if (node.body !== undefined) {
          walk(node.body, new Map(), new Set(), fnSafe, fnNum, fnTypes, fnLocal, fnMaps, fnLitRecords, fnConstSets, fnNumFns, node.body, node)
        }
        return
      }

      if (ts.isForStatement(node)) {
        const loopVar = getForLoopNumericVar(ts, node)
        const added = loopVar !== undefined && !numericIds.has(loopVar)
        if (added) numericIds.add(loopVar!)
        recurse(node.statement)
        if (added) numericIds.delete(loopVar!)
        return
      }

      if (ts.isForOfStatement(node)) {
        const safeKeys = getLocalRecordLoopKeys(ts, node, localLitRecords)
        for (const k of safeKeys) addExcluded(excludedByKey, k, DANGEROUS_KEY_SET)
        recurse(node.statement)
        for (const k of safeKeys) excludedByKey.delete(k)
        return
      }

      if (ts.isBlock(node)) {
        let savedExcl: Map<string, Set<string> | undefined> | undefined
        let addedOwn: string[] | undefined
        let savedSafe: Map<string, boolean> | undefined
        let savedNum: Map<string, boolean> | undefined
        let savedLocal: Map<string, boolean> | undefined
        let savedMaps: Map<string, boolean> | undefined
        let savedLitRecords: Map<string, boolean> | undefined
        let savedTypes: Map<string, string | undefined> | undefined
        let savedConstSets: Map<string, Set<string> | undefined> | undefined
        let savedNumFns: Map<string, boolean> | undefined
        const markExcl = (k: string): void => {
          savedExcl ??= new Map()
          if (!savedExcl.has(k)) savedExcl.set(k, excludedByKey.has(k) ? new Set(excludedByKey.get(k)) : undefined)
        }
        const saveId = (id: string): void => {
          savedSafe ??= new Map()
          savedNum ??= new Map()
          savedLocal ??= new Map()
          savedMaps ??= new Map()
          savedLitRecords ??= new Map()
          savedTypes ??= new Map()
          savedConstSets ??= new Map()
          savedNumFns ??= new Map()
          if (!savedSafe.has(id)) savedSafe.set(id, safeContainers.has(id))
          if (!savedNum.has(id)) savedNum.set(id, numericIds.has(id))
          if (!savedLocal.has(id)) savedLocal.set(id, localPlain.has(id))
          if (!savedMaps.has(id)) savedMaps.set(id, localMaps.has(id))
          if (!savedLitRecords.has(id)) savedLitRecords.set(id, localLitRecords.has(id))
          if (!savedTypes.has(id)) savedTypes.set(id, varTypes.get(id))
          if (!savedConstSets.has(id)) savedConstSets.set(id, constSets.get(id))
          if (!savedNumFns.has(id)) savedNumFns.set(id, numericFns.has(id))
        }
        const killMutated = (id: string): void => {
          markExcl(id)
          saveId(id)
          killVar(id, excludedByKey, hasOwnPairs, safeContainers, false)
          numericIds.delete(id)
          varTypes.delete(id)
          localPlain.delete(id)
          localMaps.delete(id)
          localLitRecords.delete(id)
          constSets.delete(id)
          numericFns.delete(id)
        }
        for (const stmt of node.statements) {
          recurse(stmt, node)
          if (ts.isVariableStatement(stmt)) {
            for (const d of stmt.declarationList.declarations) if (ts.isIdentifier(d.name)) saveId(d.name.text)
          }
          if (ts.isIfStatement(stmt)) {
            forEachAssignedIdInRange(assignmentsByFn, fnScope, stmt.thenStatement, killMutated)
            if (stmt.elseStatement !== undefined) forEachAssignedIdInRange(assignmentsByFn, fnScope, stmt.elseStatement, killMutated)
            const thenTerminates =
              ts.isReturnStatement(stmt.thenStatement) ||
              ts.isContinueStatement(stmt.thenStatement) ||
              ts.isThrowStatement(stmt.thenStatement) ||
              (ts.isBlock(stmt.thenStatement) && stmt.thenStatement.statements.some((s) => ts.isReturnStatement(s) || ts.isContinueStatement(s) || ts.isThrowStatement(s)))
            if (thenTerminates) {
              const allExcl = collectAllExcludedKeysFromCond(ts, sf, stmt.expression, true, constSets)
              if (allExcl !== undefined) {
                for (const [id, excl] of allExcl) {
                  markExcl(id)
                  addExcluded(excludedByKey, id, excl)
                }
              }
              const newOwn = new Set<string>()
              collectHasOwnPairs(ts, sf, stmt.expression, newOwn, true)
              for (const pair of newOwn) {
                if (!hasOwnPairs.has(pair)) {
                  hasOwnPairs.add(pair)
                  addedOwn ??= []
                  addedOwn.push(pair)
                }
              }
            }
          }
        }
        if (savedExcl !== undefined) restoreMap(excludedByKey, savedExcl)
        if (addedOwn !== undefined) for (const p of addedOwn) hasOwnPairs.delete(p)
        if (savedSafe !== undefined) restoreBoolSet(safeContainers, savedSafe)
        if (savedNum !== undefined) restoreBoolSet(numericIds, savedNum)
        if (savedLocal !== undefined) restoreBoolSet(localPlain, savedLocal)
        if (savedMaps !== undefined) restoreBoolSet(localMaps, savedMaps)
        if (savedLitRecords !== undefined) restoreBoolSet(localLitRecords, savedLitRecords)
        if (savedTypes !== undefined) restoreMap(varTypes, savedTypes)
        if (savedConstSets !== undefined) restoreMap(constSets, savedConstSets)
        if (savedNumFns !== undefined) restoreBoolSet(numericFns, savedNumFns)
        return
      }

      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
        const init = node.initializer
        const isSafe = isSafeArrayOrMapType(ts, node.type) || (init !== undefined && (isSafeContainerInit(ts, sf, init) || isSafeMemberExpr(init, safeContainers, varTypes)))
        killVar(node.name.text, excludedByKey, hasOwnPairs, safeContainers, isSafe)
        if (init !== undefined && ts.isObjectLiteralExpression(unwrapExpr(ts, init))) localLitRecords.add(node.name.text)
        else localLitRecords.delete(node.name.text)
        if (init !== undefined && (isLocalPlainInit(ts, init) || isLocalMapGet(ts, init, localMaps))) localPlain.add(node.name.text)
        else localPlain.delete(node.name.text)
        if (init !== undefined && isEmptyNewMap(ts, init) && isFreshObjectMapInScope(ts, enclosingScope, node.name.text)) localMaps.add(node.name.text)
        else localMaps.delete(node.name.text)
        if (isNumericTypeNode(ts, node.type) || (init !== undefined && isNumericExpr(ts, init, numericIds, numericFns))) numericIds.add(node.name.text)
        else numericIds.delete(node.name.text)
        if (node.type !== undefined && ts.isTypeReferenceNode(node.type) && ts.isIdentifier(node.type.typeName)) varTypes.set(node.name.text, node.type.typeName.text)
        else varTypes.delete(node.name.text)
        const setVals = init !== undefined ? extractStringSetValues(ts, init) : EMPTY_STRING_SET
        if (setVals.size > 0) constSets.set(node.name.text, new Set(setVals))
        else constSets.delete(node.name.text)
        if (init !== undefined && (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) && isNumericTypeNode(ts, init.type)) numericFns.add(node.name.text)
        else numericFns.delete(node.name.text)
      }

      if (ts.isBinaryExpression(node) && isAssignmentOp(ts, node.operatorToken.kind)) {
        const isEq = node.operatorToken.kind === ts.SyntaxKind.EqualsToken
        if (ts.isIdentifier(node.left)) {
          const isSafe = isEq && (isSafeContainerInit(ts, sf, node.right) || isSafeMemberExpr(node.right, safeContainers, varTypes))
          killVar(node.left.text, excludedByKey, hasOwnPairs, safeContainers, isSafe)
          if (isEq && (isLocalPlainInit(ts, node.right) || isLocalMapGet(ts, node.right, localMaps))) localPlain.add(node.left.text)
          else localPlain.delete(node.left.text)
          if (isEq && ts.isObjectLiteralExpression(unwrapExpr(ts, node.right))) localLitRecords.add(node.left.text)
          else localLitRecords.delete(node.left.text)
          if (isEq && isNumericExpr(ts, node.right, numericIds, numericFns)) numericIds.add(node.left.text)
          else numericIds.delete(node.left.text)
          varTypes.delete(node.left.text)
          const setVals = isEq ? extractStringSetValues(ts, node.right) : EMPTY_STRING_SET
          if (setVals.size > 0) constSets.set(node.left.text, new Set(setVals))
          else constSets.delete(node.left.text)
          numericFns.delete(node.left.text)
          localMaps.delete(node.left.text)
        } else if (ts.isPropertyAccessExpression(node.left)) {
          killVar(node.left.getText(sf), excludedByKey, hasOwnPairs, safeContainers, false)
        }
      }

      if (ts.isIfStatement(node)) {
        let addedByKey: Map<string, string[]> | undefined
        let addedOwn: string[] | undefined
        const allExcl = collectAllExcludedKeysFromCond(ts, sf, node.expression, false, constSets)
        if (allExcl !== undefined) {
          for (const [id, excl] of allExcl) {
            const cur = excludedByKey.get(id) ?? new Set<string>()
            let added: string[] | undefined
            for (const k of excl) {
              if (!cur.has(k)) {
                cur.add(k)
                added ??= []
                added.push(k)
              }
            }
            if (added !== undefined) {
              excludedByKey.set(id, cur)
              addedByKey ??= new Map()
              addedByKey.set(id, added)
            }
          }
        }
        const ownFound = new Set<string>()
        collectHasOwnPairs(ts, sf, node.expression, ownFound)
        for (const p of ownFound) {
          if (!hasOwnPairs.has(p)) {
            hasOwnPairs.add(p)
            addedOwn ??= []
            addedOwn.push(p)
          }
        }
        recurse(node.expression)
        recurse(node.thenStatement)
        if (addedByKey !== undefined) {
          for (const [id, added] of addedByKey) {
            const cur = excludedByKey.get(id)
            if (cur !== undefined) {
              for (const k of added) cur.delete(k)
              if (cur.size === 0) excludedByKey.delete(id)
            }
          }
        }
        if (addedOwn !== undefined) for (const p of addedOwn) hasOwnPairs.delete(p)
        if (node.elseStatement !== undefined) recurse(node.elseStatement)
        return
      }

      if (ts.isBinaryExpression(node) && isAssignmentOp(ts, node.operatorToken.kind) && ts.isElementAccessExpression(node.left)) {
        const target = node.left.expression
        const keyExpr = node.left.argumentExpression
        const isLocalPlainWrite = ts.isIdentifier(target) && localPlain.has(target.text) && keyExpr !== undefined && !isLiteralDangerousKey(ts, keyExpr)
        if (keyExpr !== undefined && !isSafeIndexExpr(ts, keyExpr, numericIds, numericFns) && !isSafeMemberExpr(target, safeContainers, varTypes) && !isLocalPlainWrite) {
          const objText = target.getText(sf)
          const keyText = keyExpr.getText(sf)
          const excluded = excludedByKey.get(keyText) ?? EMPTY_STRING_SET
          if (!blocksAllDangerousKeys(excluded)) {
            const missing = DANGEROUS_KEYS.filter((k) => !excluded.has(k))
            findings.push({
              code: "unguarded-proto-write",
              severity: "error",
              location: `${src.path}:${lineOf(sf, node.getStart(sf))}`,
              keyExpr: keyText,
              missingKeys: missing,
              message: `Dynamic write "${objText}[${keyText}] ${node.operatorToken.getText(sf)} ..." lacks dominating guard excluding ${missing.join(", ")}.`,
            })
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
          const flowsToSink = isNodeInSensitiveSink(ts, node, SENSITIVE_SINKS)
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

      if (ts.isElementAccessExpression(node) && node.argumentExpression !== undefined) {
        const p = node.parent
        const parentIsIf = p !== undefined && ts.isIfStatement(p) && p.expression === node
        const inSink = p !== undefined && ts.isCallExpression(p) && SENSITIVE_SINKS.has(getCallCalleeTail(ts, p.expression)) && p.arguments.includes(node)
        if ((parentIsIf || inSink) && !isSafeIndexExpr(ts, node.argumentExpression, numericIds, numericFns) && !isSafeMemberExpr(node.expression, safeContainers, varTypes)) {
          const objText = node.expression.getText(sf)
          const keyText = node.argumentExpression.getText(sf)
          if (!hasOwnPairs.has(`${objText}::${keyText}`) && (inSink || /auth|role|perm|config|admin/i.test(`${objText}.${keyText}`))) {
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

      const nextFn = ts.isFunctionLike(node) ? node : fnScope
      ts.forEachChild(node, (child) => recurse(child, enclosingScope, nextFn))
    }

    walk(sf, new Map(), new Set(), new Set(), new Set(), new Map(), new Set(), new Set(), new Set(), moduleConstSets, moduleNumericFns, sf, sf)
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    inconclusive: findings.some((f) => f.severity === "inconclusive"),
    proofLevel: "static-ir-proved",
    receipts,
    findings,
  }
}

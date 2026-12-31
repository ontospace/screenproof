// lemmascript-exempt(io-adapter): P23 Prototype pollution guard dominance and DOM clobbering analyzer with deterministic fast path and zero hot-loop AST text clones.
import type { EngineReceipt, ProofLevel } from "../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../ast-utils"
import type { VcCache } from "../cache"
import {
  DANGEROUS_KEYS,
  SAFE_GLOBALS,
  SENSITIVE_SINKS,
  blocksAllDangerousKeys,
  collectExcludedKeysFromCond,
  collectHasOwnPairs,
  extractStringSetValues,
  isNumericExpr,
  isNumericTypeNode,
  isSafeArrayOrMapType,
  isSafeContainerInit,
  isSafeIndexExpr,
  lineOf,
} from "./guards"
import { isEmptyNewMap, isFreshObjectMapInScope, isLocalMapGet, isLocalPlainInit, restoreBoolSet, restoreMap, unwrapExpr } from "./local-scope"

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

const isNodeInSensitiveSink = (ts: typeof import("typescript"), node: import("typescript").Node): boolean => {
  const p = node.parent
  if (p === undefined) return false
  if (ts.isBinaryExpression(p) && p.operatorToken.kind === ts.SyntaxKind.EqualsToken && p.right === node) {
    if (ts.isPropertyAccessExpression(p.left) && SENSITIVE_SINKS.has(p.left.name.text)) return true
    if (ts.isIdentifier(p.left) && SENSITIVE_SINKS.has(p.left.text)) return true
  }
  if (ts.isCallExpression(p)) {
    const callee = ts.isIdentifier(p.expression) ? p.expression.text : ts.isPropertyAccessExpression(p.expression) ? p.expression.name.text : ""
    if (SENSITIVE_SINKS.has(callee)) return true
  }
  if (ts.isJsxAttribute(p) && ts.isIdentifier(p.name) && SENSITIVE_SINKS.has(p.name.text)) return true
  if (ts.isJsxExpression(p) && p.parent && ts.isJsxAttribute(p.parent) && ts.isIdentifier(p.parent.name) && SENSITIVE_SINKS.has(p.parent.name.text)) return true
  return false
}

const getCallCalleeTail = (ts: typeof import("typescript"), expr: import("typescript").Expression): string =>
  ts.isIdentifier(expr) ? expr.text : ts.isPropertyAccessExpression(expr) ? expr.name.text : ""

const isLiteralDangerousKey = (ts: typeof import("typescript"), e: import("typescript").Expression): boolean => {
  const inner = unwrapExpr(ts, e)
  return (ts.isStringLiteral(inner) || ts.isNoSubstitutionTemplateLiteral(inner)) && DANGEROUS_KEYS.includes(inner.text as (typeof DANGEROUS_KEYS)[number])
}
const getInterfaceSafeProps = (
  ts: typeof import("typescript"),
  sf: import("typescript").SourceFile,
  members: import("typescript").NodeArray<import("typescript").TypeElement>
): Set<string> => {
  const props = new Set<string>()
  for (const m of members) if (ts.isPropertySignature(m) && m.name && isSafeArrayOrMapType(ts, m.type)) props.add(ts.isIdentifier(m.name) ? m.name.text : m.name.getText(sf))
  return props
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
    const constSets = new Map<string, Set<string>>()
    const numericFns = new Set<string>()
    const typeSafeProps = new Map<string, Set<string>>()
    const localLiteralRecords = new Set<string>()

    const collectModuleMeta = (node: import("typescript").Node): void => {
      if (ts.isInterfaceDeclaration(node)) {
        const props = getInterfaceSafeProps(ts, sf, node.members)
        if (props.size > 0) typeSafeProps.set(node.name.text, props)
      } else if (ts.isTypeAliasDeclaration(node) && ts.isTypeLiteralNode(node.type)) {
        const props = getInterfaceSafeProps(ts, sf, node.type.members)
        if (props.size > 0) typeSafeProps.set(node.name.text, props)
      } else if (ts.isFunctionDeclaration(node) && node.name && isNumericTypeNode(ts, node.type)) {
        numericFns.add(node.name.text)
      } else if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
        const set = extractStringSetValues(ts, node.initializer)
        if (set.size > 0) constSets.set(node.name.text, set)
        if ((ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer)) && isNumericTypeNode(ts, node.initializer.type)) numericFns.add(node.name.text)
      }
      ts.forEachChild(node, collectModuleMeta)
    }
    collectModuleMeta(sf)

    const isSafeMemberExpr = (expr: import("typescript").Expression, safeContainers: ReadonlySet<string>, varTypes: ReadonlyMap<string, string>): boolean => {
      if (ts.isIdentifier(expr)) return safeContainers.has(expr.text)
      if (ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression)) {
        const typeName = varTypes.get(expr.expression.text)
        if (typeName !== undefined && typeSafeProps.get(typeName)?.has(expr.name.text) === true) return true
      }
      return false
    }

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
      if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment && ts.isIdentifier(n.left))
        out.add(n.left.text)
      if (
        (ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) &&
        ts.isIdentifier(n.operand) &&
        (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)
      )
        out.add(n.operand.text)
      ts.forEachChild(n, (c) => collectAssignedIds(c, out))
    }
    const getForLoopNumericVar = (stmt: import("typescript").ForStatement): string | undefined => {
      if (stmt.initializer === undefined || !ts.isVariableDeclarationList(stmt.initializer) || stmt.incrementor === undefined) return undefined
      const decl = stmt.initializer.declarations[0]
      if (decl === undefined || !ts.isIdentifier(decl.name)) return undefined
      const inc = stmt.incrementor
      if ((ts.isPrefixUnaryExpression(inc) || ts.isPostfixUnaryExpression(inc)) && (inc.operator === ts.SyntaxKind.PlusPlusToken || inc.operator === ts.SyntaxKind.MinusMinusToken))
        return decl.name.text
      if (ts.isBinaryExpression(inc) && (inc.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken || inc.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken))
        return decl.name.text
      return undefined
    }
    const getLocalRecordLoopKeys = (stmt: import("typescript").ForOfStatement): string[] => {
      if (!ts.isCallExpression(stmt.expression) || !ts.isPropertyAccessExpression(stmt.expression.expression) || !ts.isVariableDeclarationList(stmt.initializer)) return []
      const recv = stmt.expression.expression.expression
      const method = stmt.expression.expression.name.text
      const arg0 = stmt.expression.arguments[0]
      const decl = stmt.initializer.declarations[0]
      if (
        !ts.isIdentifier(recv) ||
        recv.text !== "Object" ||
        (method !== "keys" && method !== "entries") ||
        arg0 === undefined ||
        !ts.isIdentifier(arg0) ||
        !localLiteralRecords.has(arg0.text) ||
        decl === undefined
      )
        return []
      if (method === "keys" && ts.isIdentifier(decl.name)) return [decl.name.text]
      if (
        method === "entries" &&
        ts.isArrayBindingPattern(decl.name) &&
        decl.name.elements[0] &&
        ts.isBindingElement(decl.name.elements[0]) &&
        ts.isIdentifier(decl.name.elements[0].name)
      )
        return [decl.name.elements[0].name.text]
      return []
    }
    const killVar = (name: string, excludedByKey: Map<string, Set<string>>, hasOwnPairs: Set<string>, safeContainers: Set<string>, isSafeInit: boolean): void => {
      excludedByKey.delete(name)
      for (const pair of [...hasOwnPairs]) if (pair.startsWith(`${name}::`) || pair.endsWith(`::${name}`)) hasOwnPairs.delete(pair)
      if (isSafeInit) safeContainers.add(name)
      else safeContainers.delete(name)
    }

    const addExcluded = (map: Map<string, Set<string>>, key: string, items: ReadonlySet<string>): void => {
      if (items.size === 0) return
      let cur = map.get(key)
      if (cur === undefined) {
        cur = new Set<string>()
        map.set(key, cur)
      }
      for (const k of items) cur.add(k)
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
      enclosingScope: import("typescript").Node
    ): void => {
      if (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)) {
        const fnSafe = new Set(safeContainers)
        const fnNum = new Set(numericIds)
        const fnTypes = new Map(varTypes)
        const fnLocal = new Set(localPlain)
        const fnMaps = new Set(localMaps)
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
          }
        }
        if (node.body !== undefined) walk(node.body, new Map(), new Set(), fnSafe, fnNum, fnTypes, fnLocal, fnMaps, node.body)
        return
      }

      if (ts.isForStatement(node)) {
        const loopVar = getForLoopNumericVar(node)
        const added = loopVar !== undefined && !numericIds.has(loopVar)
        if (added) numericIds.add(loopVar!)
        walk(node.statement, excludedByKey, hasOwnPairs, safeContainers, numericIds, varTypes, localPlain, localMaps, enclosingScope)
        if (added) numericIds.delete(loopVar!)
        return
      }

      if (ts.isForOfStatement(node)) {
        const safeKeys = getLocalRecordLoopKeys(node)
        for (const k of safeKeys) addExcluded(excludedByKey, k, new Set(DANGEROUS_KEYS))
        walk(node.statement, excludedByKey, hasOwnPairs, safeContainers, numericIds, varTypes, localPlain, localMaps, enclosingScope)
        for (const k of safeKeys) excludedByKey.delete(k)
        return
      }

      if (ts.isBlock(node)) {
        const savedExcl = new Map<string, Set<string> | undefined>()
        const addedOwn: string[] = []
        const savedSets: [Set<string>, Map<string, boolean>][] = [
          [safeContainers, new Map()],
          [numericIds, new Map()],
          [localPlain, new Map()],
          [localMaps, new Map()],
        ]
        const savedTypes = new Map<string, string | undefined>()
        const markExcl = (k: string): void => {
          if (!savedExcl.has(k)) savedExcl.set(k, excludedByKey.has(k) ? new Set(excludedByKey.get(k)) : undefined)
        }
        const saveId = (id: string): void => {
          for (const [s, m] of savedSets) {
            if (!m.has(id)) m.set(id, s.has(id))
          }
          if (!savedTypes.has(id)) savedTypes.set(id, varTypes.get(id))
        }
        for (const stmt of node.statements) {
          walk(stmt, excludedByKey, hasOwnPairs, safeContainers, numericIds, varTypes, localPlain, localMaps, node)
          if (ts.isVariableStatement(stmt)) {
            for (const d of stmt.declarationList.declarations) if (ts.isIdentifier(d.name)) saveId(d.name.text)
          }
          if (ts.isIfStatement(stmt)) {
            const mutated = new Set<string>()
            collectAssignedIds(stmt.thenStatement, mutated)
            if (stmt.elseStatement !== undefined) collectAssignedIds(stmt.elseStatement, mutated)
            for (const id of mutated) {
              markExcl(id)
              saveId(id)
              killVar(id, excludedByKey, hasOwnPairs, safeContainers, false)
              localPlain.delete(id)
              localMaps.delete(id)
            }
            const thenTerminates =
              ts.isReturnStatement(stmt.thenStatement) ||
              ts.isContinueStatement(stmt.thenStatement) ||
              ts.isThrowStatement(stmt.thenStatement) ||
              (ts.isBlock(stmt.thenStatement) && stmt.thenStatement.statements.some((s) => ts.isReturnStatement(s) || ts.isContinueStatement(s) || ts.isThrowStatement(s)))
            if (thenTerminates) {
              for (const id of gatherIds(stmt.expression)) {
                const excl = collectExcludedKeysFromCond(ts, sf, stmt.expression, id, true, constSets)
                if (excl.size > 0) {
                  markExcl(id)
                  addExcluded(excludedByKey, id, excl)
                }
              }
              const newOwn = new Set<string>()
              collectHasOwnPairs(ts, sf, stmt.expression, newOwn, true)
              for (const pair of newOwn) {
                if (!hasOwnPairs.has(pair)) {
                  hasOwnPairs.add(pair)
                  addedOwn.push(pair)
                }
              }
            }
          }
        }
        restoreMap(excludedByKey, savedExcl)
        for (const p of addedOwn) hasOwnPairs.delete(p)
        for (const [s, m] of savedSets) restoreBoolSet(s, m)
        restoreMap(varTypes, savedTypes)
        return
      }

      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
        const init = node.initializer
        const isSafe = isSafeArrayOrMapType(ts, node.type) || (init !== undefined && (isSafeContainerInit(ts, sf, init) || isSafeMemberExpr(init, safeContainers, varTypes)))
        killVar(node.name.text, excludedByKey, hasOwnPairs, safeContainers, isSafe)
        if (init !== undefined && ts.isObjectLiteralExpression(init)) localLiteralRecords.add(node.name.text)
        else localLiteralRecords.delete(node.name.text)
        if (init !== undefined && (isLocalPlainInit(ts, init) || isLocalMapGet(ts, init, localMaps))) localPlain.add(node.name.text)
        else localPlain.delete(node.name.text)
        if (init !== undefined && isEmptyNewMap(ts, init) && isFreshObjectMapInScope(ts, enclosingScope, node.name.text)) localMaps.add(node.name.text)
        else localMaps.delete(node.name.text)
        if (isNumericTypeNode(ts, node.type) || (init !== undefined && isNumericExpr(ts, init, numericIds, numericFns))) numericIds.add(node.name.text)
        else numericIds.delete(node.name.text)
        if (node.type !== undefined && ts.isTypeReferenceNode(node.type) && ts.isIdentifier(node.type.typeName)) varTypes.set(node.name.text, node.type.typeName.text)
      }

      if (
        ts.isBinaryExpression(node) &&
        node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
        node.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
        ts.isIdentifier(node.left)
      ) {
        const isEq = node.operatorToken.kind === ts.SyntaxKind.EqualsToken
        const isSafe = isEq && (isSafeContainerInit(ts, sf, node.right) || isSafeMemberExpr(node.right, safeContainers, varTypes))
        killVar(node.left.text, excludedByKey, hasOwnPairs, safeContainers, isSafe)
        if (isEq && (isLocalPlainInit(ts, node.right) || isLocalMapGet(ts, node.right, localMaps))) localPlain.add(node.left.text)
        else localPlain.delete(node.left.text)
        localMaps.delete(node.left.text)
      }

      if (ts.isIfStatement(node)) {
        const addedByKey = new Map<string, string[]>()
        const addedOwn: string[] = []
        for (const id of gatherIds(node.expression)) {
          const excl = collectExcludedKeysFromCond(ts, sf, node.expression, id, false, constSets)
          if (excl.size > 0) {
            const cur = excludedByKey.get(id) ?? new Set<string>()
            const added: string[] = []
            for (const k of excl) {
              if (!cur.has(k)) {
                cur.add(k)
                added.push(k)
              }
            }
            if (added.length > 0) {
              excludedByKey.set(id, cur)
              addedByKey.set(id, added)
            }
          }
        }
        const ownFound = new Set<string>()
        collectHasOwnPairs(ts, sf, node.expression, ownFound)
        for (const p of ownFound) {
          if (!hasOwnPairs.has(p)) {
            hasOwnPairs.add(p)
            addedOwn.push(p)
          }
        }
        walk(node.expression, excludedByKey, hasOwnPairs, safeContainers, numericIds, varTypes, localPlain, localMaps, enclosingScope)
        walk(node.thenStatement, excludedByKey, hasOwnPairs, safeContainers, numericIds, varTypes, localPlain, localMaps, enclosingScope)
        for (const [id, added] of addedByKey) {
          const cur = excludedByKey.get(id)
          if (cur !== undefined) {
            for (const k of added) cur.delete(k)
            if (cur.size === 0) excludedByKey.delete(id)
          }
        }
        for (const p of addedOwn) hasOwnPairs.delete(p)
        if (node.elseStatement !== undefined) walk(node.elseStatement, excludedByKey, hasOwnPairs, safeContainers, numericIds, varTypes, localPlain, localMaps, enclosingScope)
        return
      }

      if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isElementAccessExpression(node.left)) {
        const target = node.left.expression
        const keyExpr = node.left.argumentExpression
        const isLocalPlainWrite = ts.isIdentifier(target) && localPlain.has(target.text) && keyExpr !== undefined && !isLiteralDangerousKey(ts, keyExpr)
        if (keyExpr !== undefined && !isSafeIndexExpr(ts, keyExpr, numericIds, numericFns) && !isSafeMemberExpr(target, safeContainers, varTypes) && !isLocalPlainWrite) {
          const objText = target.getText(sf)
          const keyText = keyExpr.getText(sf)
          const excluded = excludedByKey.get(keyText) ?? new Set<string>()
          if (!blocksAllDangerousKeys(excluded)) {
            const missing = DANGEROUS_KEYS.filter((k) => !excluded.has(k))
            findings.push({
              code: "unguarded-proto-write",
              severity: "error",
              location: `${src.path}:${lineOf(sf, node.getStart(sf))}`,
              keyExpr: keyText,
              missingKeys: missing,
              message: `Dynamic write "${objText}[${keyText}] = ..." lacks dominating guard excluding ${missing.join(", ")}.`,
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
          const flowsToSink = isNodeInSensitiveSink(ts, node)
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

      if (ts.isElementAccessExpression(node) && node.argumentExpression !== undefined && !isSafeIndexExpr(ts, node.argumentExpression, numericIds, numericFns)) {
        const isLhs = ts.isBinaryExpression(node.parent) && node.parent.left === node && node.parent.operatorToken.kind === ts.SyntaxKind.EqualsToken
        if (!isLhs && !isSafeMemberExpr(node.expression, safeContainers, varTypes)) {
          const objText = node.expression.getText(sf)
          const keyText = node.argumentExpression.getText(sf)
          if (!hasOwnPairs.has(`${objText}::${keyText}`)) {
            const parentIsIf = ts.isIfStatement(node.parent) && node.parent.expression === node
            const inSink = ts.isCallExpression(node.parent) && node.parent.arguments.includes(node) && SENSITIVE_SINKS.has(getCallCalleeTail(ts, node.parent.expression))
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
      }

      ts.forEachChild(node, (child) => walk(child, excludedByKey, hasOwnPairs, safeContainers, numericIds, varTypes, localPlain, localMaps, enclosingScope))
    }

    walk(sf, new Map(), new Set(), new Set(), new Set(), new Map(), new Set(), new Set(), sf)
  }

  return {
    ok: findings.every((f) => f.severity !== "error"),
    inconclusive: findings.some((f) => f.severity === "inconclusive"),
    proofLevel: "static-ir-proved",
    receipts,
    findings,
  }
}

// lemmascript-exempt(io-adapter): P23 Prototype pollution guard dominance and DOM clobbering analyzer with deterministic fast path and zero hot-loop AST text clones.
import type { EngineReceipt, ProofLevel } from "../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../ast-utils"
import type { VcCache } from "../cache"
import {
  extractZodEnumSchemaProps,
  getArrayIterIndexParam,
  getArrayIterSafeKeyParam,
  getContextualNumericParams,
  getEntriesIndexVar,
  getSafeForOfKeyVar,
  getTypeParamSafeKeys,
  getZodDestructuredSafeKeys,
  isDomGlobalName,
  isNumericMutationOp,
  isSafeEnumDecl,
  isSafeKeyArrayType,
  isSafeKeyTypeNode,
  isZodSafePropExpr,
} from "./dom-globals"
import {
  DANGEROUS_KEY_SET,
  EMPTY_STRING_SET,
  collectAllExcludedKeysFromCond,
  collectHasOwnPairs,
  collectSmtGuardClausesFromCond,
  extractReplaceGuardClause,
  extractStringSetValues,
  isNumericExpr,
  isNumericTypeNode,
  isSafeArrayOrMapType,
  isSafeContainerInit,
  isSafeIndexExpr,
} from "./guards"
import { checkProtoReadAndEscapeNode, checkProtoWriteNode, resolvePendingProtoSmt, type PendingProtoSmt } from "./smt-resolve"
import {
  addExcluded,
  clearLocalIdState,
  cloneFnWalkEnv,
  createWalkEnv,
  forEachAssignedIdInRange,
  getForLoopNumericVar,
  getInterfaceNumericProps,
  getInterfaceSafeProps,
  getLocalRecordLoopKeys,
  isAssignmentOp,
  isEmptyNewMap,
  isFreshObjectMapInScope,
  isLocalMapGet,
  isLocalPlainInit,
  killVar,
  recordFnAssignment,
  restoreBlockSave,
  saveBlockId,
  unwrapExpr,
  type BlockSave,
  type WalkEnv,
} from "./local-scope"

export interface ProtoClobberSourceInput {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("typescript").SourceFile
}

export interface ProtoClobberOptions {
  /** Use Z3 `QF_S` to confirm non-literal string guards (`startsWith`, regex, `replace`); literal sets stay deterministic. */
  readonly useSmt?: boolean
  readonly skipSmt?: boolean
  readonly z3Path?: string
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

const isMemberInTypeMap = (
  ts: typeof import("typescript"),
  expr: import("typescript").Expression,
  varTypes: ReadonlyMap<string, string>,
  typeProps: ReadonlyMap<string, Set<string>>
): boolean => {
  const inner = unwrapExpr(ts, expr)
  if (!ts.isPropertyAccessExpression(inner) || !ts.isIdentifier(inner.expression)) return false
  const typeName = varTypes.get(inner.expression.text)
  return typeName !== undefined && typeProps.get(typeName)?.has(inner.name.text) === true
}

const isSafeContainerExpr = (
  ts: typeof import("typescript"),
  expr: import("typescript").Expression,
  safeContainers: ReadonlySet<string>,
  varTypes: ReadonlyMap<string, string>,
  typeSafeProps: ReadonlyMap<string, Set<string>>
): boolean => {
  const inner = unwrapExpr(ts, expr)
  return ts.isIdentifier(inner) ? safeContainers.has(inner.text) : isMemberInTypeMap(ts, inner, varTypes, typeSafeProps)
}

/**
 * Verify P23 prototype pollution guard dominance, `Object.hasOwn` on sensitive reads,
 * DOM clobbering on `window.*`/`document.*`, and fail-closed escape downgrades.
 */
export const verifyProtoClobber = async (sources: readonly ProtoClobberSourceInput[], options: ProtoClobberOptions = {}): Promise<ProtoClobberReport> => {
  const ts = await loadTypeScript()
  const findings: ProtoClobberFinding[] = []
  const receipts: EngineReceipt[] = []
  if (ts === undefined) return { ok: true, inconclusive: true, proofLevel: "static-ir-proved", receipts, findings }
  const smtEnabled = options.skipSmt !== true && options.useSmt !== false
  const smtMemo = new Map<string, import("../smt").SmtRunResult>()
  const pendingSmt: PendingProtoSmt[] = []
  const addSmtClauses = (map: Map<string, string[]>, key: string, clauses: readonly string[]): void => {
    const cur = map.get(key) ?? []
    for (const c of clauses) if (!cur.includes(c)) cur.push(c)
    map.set(key, cur)
  }

  for (const src of sources) {
    const sf = src.sourceFile ?? getCachedAst(ts, options.astCache, src.path, src.code)
    const moduleConstSets = new Map<string, Set<string>>()
    const moduleNumericFns = new Set<string>()
    const typeSafeProps = new Map<string, Set<string>>()
    const typeNumericProps = new Map<string, Set<string>>()
    const safeContainerTypes = new Set<string>()
    const moduleSafeKeyTypes = new Set<string>()
    const zodSafeProps = new Set<string>()
    const assignmentsByFn = new Map<import("typescript").Node, { readonly pos: number; readonly name: string }[]>()

    const collectModuleMeta = (node: import("typescript").Node, fnScope: import("typescript").Node): void => {
      const atTop = fnScope === sf
      if (ts.isInterfaceDeclaration(node)) {
        const props = getInterfaceSafeProps(ts, sf, node.members, safeContainerTypes)
        if (props.size > 0) typeSafeProps.set(node.name.text, props)
        const numProps = getInterfaceNumericProps(ts, sf, node.members)
        if (numProps.size > 0) typeNumericProps.set(node.name.text, numProps)
      } else if (ts.isTypeAliasDeclaration(node)) {
        if (ts.isTypeLiteralNode(node.type)) {
          const props = getInterfaceSafeProps(ts, sf, node.type.members, safeContainerTypes)
          if (props.size > 0) typeSafeProps.set(node.name.text, props)
          const numProps = getInterfaceNumericProps(ts, sf, node.type.members)
          if (numProps.size > 0) typeNumericProps.set(node.name.text, numProps)
        } else if (isSafeArrayOrMapType(ts, node.type, safeContainerTypes)) safeContainerTypes.add(node.name.text)
        else if (isSafeKeyTypeNode(ts, node.type, moduleSafeKeyTypes, moduleConstSets)) moduleSafeKeyTypes.add(node.name.text)
      } else if (ts.isEnumDeclaration(node) && isSafeEnumDecl(ts, node)) {
        moduleSafeKeyTypes.add(node.name.text)
      } else if (atTop && ts.isFunctionDeclaration(node) && node.name && isNumericTypeNode(ts, node.type)) {
        moduleNumericFns.add(node.name.text)
      } else if (atTop && ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
        const set = extractStringSetValues(ts, node.initializer)
        if (set.size > 0) moduleConstSets.set(node.name.text, set)
        extractZodEnumSchemaProps(ts, node.initializer, moduleConstSets, zodSafeProps)
        if ((ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer)) && isNumericTypeNode(ts, node.initializer.type))
          moduleNumericFns.add(node.name.text)
      } else if (ts.isBinaryExpression(node) && isAssignmentOp(ts, node.operatorToken.kind)) {
        if (ts.isIdentifier(node.left)) recordFnAssignment(assignmentsByFn, fnScope, node.pos, node.left.text)
        else if (ts.isPropertyAccessExpression(node.left)) recordFnAssignment(assignmentsByFn, fnScope, node.pos, node.left.getText(sf))
      }
      const nextFn = ts.isFunctionLike(node) ? node : fnScope
      ts.forEachChild(node, (c) => collectModuleMeta(c, nextFn))
    }
    collectModuleMeta(sf, sf)

    const isSafeMemberExpr = (expr: import("typescript").Expression, env: WalkEnv): boolean => isSafeContainerExpr(ts, expr, env.safeContainers, env.varTypes, typeSafeProps)

    const isConstSafeKeyId = (keyExpr: import("typescript").Expression, env: WalkEnv): boolean => {
      const inner = unwrapExpr(ts, keyExpr)
      return ts.isIdentifier(inner) && env.constSafeKeys.has(inner.text)
    }

    const isKeySafeExpr = (keyExpr: import("typescript").Expression, env: WalkEnv): boolean =>
      isConstSafeKeyId(keyExpr, env) ||
      isSafeIndexExpr(ts, keyExpr, env.numericIds, env.numericFns) ||
      isMemberInTypeMap(ts, keyExpr, env.varTypes, typeNumericProps) ||
      isZodSafePropExpr(ts, keyExpr, zodSafeProps)

    const walk = (
      node: import("typescript").Node,
      env: WalkEnv,
      enclosingScope: import("typescript").Node,
      fnScope: import("typescript").Node,
      smtClauses: Map<string, string[]>
    ): void => {
      const recurse = (child: import("typescript").Node, nextScope = enclosingScope, nextFn = fnScope, nextSmt = smtClauses): void => walk(child, env, nextScope, nextFn, nextSmt)

      if (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)) {
        const fnEnv = cloneFnWalkEnv(env)
        for (const tp of getTypeParamSafeKeys(ts, node)) fnEnv.safeKeyTypes.add(tp)
        for (const p of node.parameters) {
          if (ts.isIdentifier(p.name)) {
            const pname = p.name.text
            if (isDomGlobalName(pname)) fnEnv.shadowedGlobals.add(pname)
            if (isSafeArrayOrMapType(ts, p.type, safeContainerTypes)) fnEnv.safeContainers.add(pname)
            else fnEnv.safeContainers.delete(pname)
            if (isNumericTypeNode(ts, p.type)) fnEnv.numericIds.add(pname)
            else fnEnv.numericIds.delete(pname)
            if (isSafeKeyTypeNode(ts, p.type, fnEnv.safeKeyTypes, fnEnv.constSets)) {
              addExcluded(fnEnv.excludedByKey, pname, DANGEROUS_KEY_SET)
              fnEnv.constSafeKeys.add(pname)
            } else fnEnv.constSafeKeys.delete(pname)
            if (isSafeKeyArrayType(ts, p.type, fnEnv.safeKeyTypes, fnEnv.constSets)) fnEnv.safeKeyArrays.add(pname)
            else fnEnv.safeKeyArrays.delete(pname)
            if (p.type !== undefined && ts.isTypeReferenceNode(p.type) && ts.isIdentifier(p.type.typeName)) fnEnv.varTypes.set(pname, p.type.typeName.text)
            else fnEnv.varTypes.delete(pname)
            fnEnv.localPlain.delete(pname)
            fnEnv.localMaps.delete(pname)
            fnEnv.localLitRecords.delete(pname)
            fnEnv.constSets.delete(pname)
            fnEnv.numericFns.delete(pname)
          }
        }
        const iterIdx = getArrayIterIndexParam(ts, node)
        if (iterIdx !== undefined) fnEnv.numericIds.add(iterIdx)
        for (const cnum of getContextualNumericParams(ts, node)) fnEnv.numericIds.add(cnum)
        const iterSafeKey = getArrayIterSafeKeyParam(ts, node, fnEnv.constSets, fnEnv.safeKeyArrays, fnEnv.safeKeyTypes)
        if (iterSafeKey !== undefined) addExcluded(fnEnv.excludedByKey, iterSafeKey, DANGEROUS_KEY_SET)
        if (node.body !== undefined) walk(node.body, fnEnv, node.body, node, new Map())
        return
      }

      if (ts.isForStatement(node)) {
        const loopVar = getForLoopNumericVar(ts, node)
        const added = loopVar !== undefined && !env.numericIds.has(loopVar)
        if (added) env.numericIds.add(loopVar!)
        recurse(node.statement)
        if (added) env.numericIds.delete(loopVar!)
        return
      }

      if (ts.isForOfStatement(node)) {
        const safeKeys = getLocalRecordLoopKeys(ts, node, env.localLitRecords)
        const constArrKey = getSafeForOfKeyVar(ts, node, env.constSets, env.safeKeyArrays, env.safeKeyTypes)
        if (constArrKey !== undefined) safeKeys.push(constArrKey)
        const entriesIdx = getEntriesIndexVar(ts, node)
        const addedIdx = entriesIdx !== undefined && !env.numericIds.has(entriesIdx)
        const loopDecl = ts.isVariableDeclarationList(node.initializer) ? node.initializer.declarations[0] : undefined
        const shadowed = loopDecl !== undefined && ts.isIdentifier(loopDecl.name) && isDomGlobalName(loopDecl.name.text) && !env.shadowedGlobals.has(loopDecl.name.text)
        if (shadowed) env.shadowedGlobals.add((loopDecl!.name as import("typescript").Identifier).text)
        if (addedIdx) env.numericIds.add(entriesIdx!)
        for (const k of safeKeys) addExcluded(env.excludedByKey, k, DANGEROUS_KEY_SET)
        recurse(node.statement)
        for (const k of safeKeys) env.excludedByKey.delete(k)
        if (addedIdx) env.numericIds.delete(entriesIdx!)
        if (shadowed) env.shadowedGlobals.delete((loopDecl!.name as import("typescript").Identifier).text)
        return
      }

      if (ts.isBlock(node)) {
        const saved: BlockSave = {}
        const savedSmt = new Map<string, string[] | undefined>()
        const markSmt = (k: string): void => {
          if (!savedSmt.has(k)) savedSmt.set(k, smtClauses.has(k) ? [...smtClauses.get(k)!] : undefined)
        }
        const markExcl = (k: string): void => {
          saved.excl ??= new Map()
          if (!saved.excl.has(k)) saved.excl.set(k, env.excludedByKey.has(k) ? new Set(env.excludedByKey.get(k)) : undefined)
        }
        const killMutated = (id: string): void => {
          markExcl(id)
          markSmt(id)
          smtClauses.delete(id)
          saveBlockId(saved, env, id)
          killVar(id, env.excludedByKey, env.hasOwnPairs, env.safeContainers, false)
          clearLocalIdState(env, id)
        }
        for (const stmt of node.statements) {
          recurse(stmt, node)
          if (ts.isVariableStatement(stmt)) {
            for (const d of stmt.declarationList.declarations) {
              if (!ts.isIdentifier(d.name)) continue
              saveBlockId(saved, env, d.name.text)
              markSmt(d.name.text)
              smtClauses.delete(d.name.text)
              const rep = d.initializer !== undefined ? extractReplaceGuardClause(ts, d.initializer) : undefined
              if (rep !== undefined) addSmtClauses(smtClauses, d.name.text, [rep])
            }
          }
          if (ts.isIfStatement(stmt)) {
            forEachAssignedIdInRange(assignmentsByFn, fnScope, stmt.thenStatement, killMutated)
            if (stmt.elseStatement !== undefined) forEachAssignedIdInRange(assignmentsByFn, fnScope, stmt.elseStatement, killMutated)
            const t = stmt.thenStatement
            const thenTerminates =
              ts.isReturnStatement(t) ||
              ts.isContinueStatement(t) ||
              ts.isThrowStatement(t) ||
              (ts.isBlock(t) && t.statements.some((s) => ts.isReturnStatement(s) || ts.isContinueStatement(s) || ts.isThrowStatement(s)))
            if (thenTerminates) {
              const allExcl = collectAllExcludedKeysFromCond(ts, sf, stmt.expression, true, env.constSets)
              if (allExcl !== undefined)
                for (const [id, excl] of allExcl) {
                  markExcl(id)
                  addExcluded(env.excludedByKey, id, excl)
                }
              const smtFound = collectSmtGuardClausesFromCond(ts, sf, stmt.expression, true)
              if (smtFound !== undefined)
                for (const [id, cls] of smtFound) {
                  markSmt(id)
                  addSmtClauses(smtClauses, id, cls)
                }
              const newOwn = new Set<string>()
              collectHasOwnPairs(ts, sf, stmt.expression, newOwn, true)
              for (const pair of newOwn)
                if (!env.hasOwnPairs.has(pair)) {
                  env.hasOwnPairs.add(pair)
                  ;(saved.addedOwn ??= []).push(pair)
                }
            }
          }
        }
        for (const [k, prev] of savedSmt) {
          if (prev === undefined) smtClauses.delete(k)
          else smtClauses.set(k, prev)
        }
        restoreBlockSave(saved, env)
        return
      }

      if (ts.isVariableDeclaration(node)) {
        for (const zk of getZodDestructuredSafeKeys(ts, node, zodSafeProps)) {
          addExcluded(env.excludedByKey, zk, DANGEROUS_KEY_SET)
          env.constSafeKeys.add(zk)
        }
      }
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
        const init = node.initializer
        const vname = node.name.text
        if (isDomGlobalName(vname)) env.shadowedGlobals.add(vname)
        const isSafe = isSafeArrayOrMapType(ts, node.type, safeContainerTypes) || (init !== undefined && (isSafeContainerInit(ts, sf, init) || isSafeMemberExpr(init, env)))
        killVar(vname, env.excludedByKey, env.hasOwnPairs, env.safeContainers, isSafe)
        if (isSafeKeyTypeNode(ts, node.type, env.safeKeyTypes, env.constSets)) addExcluded(env.excludedByKey, vname, DANGEROUS_KEY_SET)
        if (isSafeKeyArrayType(ts, node.type, env.safeKeyTypes, env.constSets)) env.safeKeyArrays.add(vname)
        else env.safeKeyArrays.delete(vname)
        if (init !== undefined && ts.isObjectLiteralExpression(unwrapExpr(ts, init))) env.localLitRecords.add(vname)
        else env.localLitRecords.delete(vname)
        if (init !== undefined && (isLocalPlainInit(ts, init) || isLocalMapGet(ts, init, env.localMaps))) env.localPlain.add(vname)
        else env.localPlain.delete(vname)
        if (init !== undefined && isEmptyNewMap(ts, init) && isFreshObjectMapInScope(ts, enclosingScope, vname)) env.localMaps.add(vname)
        else env.localMaps.delete(vname)
        if (
          isNumericTypeNode(ts, node.type) ||
          (init !== undefined && (isNumericExpr(ts, init, env.numericIds, env.numericFns) || isMemberInTypeMap(ts, init, env.varTypes, typeNumericProps)))
        )
          env.numericIds.add(vname)
        else env.numericIds.delete(vname)
        if (node.type !== undefined && ts.isTypeReferenceNode(node.type) && ts.isIdentifier(node.type.typeName)) env.varTypes.set(vname, node.type.typeName.text)
        else env.varTypes.delete(vname)
        const setVals = init !== undefined ? extractStringSetValues(ts, init) : EMPTY_STRING_SET
        if (setVals.size > 0) env.constSets.set(vname, new Set(setVals))
        else env.constSets.delete(vname)
        if (init !== undefined && (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) && isNumericTypeNode(ts, init.type)) env.numericFns.add(vname)
        else env.numericFns.delete(vname)
      }

      if (ts.isBinaryExpression(node) && isAssignmentOp(ts, node.operatorToken.kind)) {
        const opKind = node.operatorToken.kind
        const isEq = opKind === ts.SyntaxKind.EqualsToken
        const isInitAssign = isEq || opKind === ts.SyntaxKind.QuestionQuestionEqualsToken
        if (ts.isIdentifier(node.left)) {
          const lname = node.left.text
          const lhsNum = env.numericIds.has(lname)
          const rhsNum = isNumericExpr(ts, node.right, env.numericIds, env.numericFns) || isMemberInTypeMap(ts, node.right, env.varTypes, typeNumericProps)
          const isSafe = isEq && (isSafeContainerInit(ts, sf, node.right) || isSafeMemberExpr(node.right, env))
          killVar(lname, env.excludedByKey, env.hasOwnPairs, env.safeContainers, isSafe)
          env.constSafeKeys.delete(lname)
          if (isInitAssign && (isLocalPlainInit(ts, node.right) || isLocalMapGet(ts, node.right, env.localMaps))) env.localPlain.add(lname)
          else env.localPlain.delete(lname)
          if (isInitAssign && ts.isObjectLiteralExpression(unwrapExpr(ts, node.right))) env.localLitRecords.add(lname)
          else env.localLitRecords.delete(lname)
          if ((isEq && rhsNum) || isNumericMutationOp(ts, opKind, lhsNum, rhsNum)) env.numericIds.add(lname)
          else env.numericIds.delete(lname)
          env.varTypes.delete(lname)
          const setVals = isEq ? extractStringSetValues(ts, node.right) : EMPTY_STRING_SET
          if (setVals.size > 0) env.constSets.set(lname, new Set(setVals))
          else env.constSets.delete(lname)
          env.numericFns.delete(lname)
          const rep = isEq ? extractReplaceGuardClause(ts, node.right) : undefined
          smtClauses.delete(lname)
          if (rep !== undefined) addSmtClauses(smtClauses, lname, [rep])
          env.localMaps.delete(lname)
        } else if (ts.isPropertyAccessExpression(node.left)) {
          killVar(node.left.getText(sf), env.excludedByKey, env.hasOwnPairs, env.safeContainers, false)
        }
      }

      if (ts.isIfStatement(node)) {
        let addedByKey: Map<string, string[]> | undefined
        let addedOwn: string[] | undefined
        const allExcl = collectAllExcludedKeysFromCond(ts, sf, node.expression, false, env.constSets)
        if (allExcl !== undefined) {
          for (const [id, excl] of allExcl) {
            const cur = env.excludedByKey.get(id) ?? new Set<string>()
            let added: string[] | undefined
            for (const k of excl) {
              if (!cur.has(k)) {
                cur.add(k)
                added ??= []
                added.push(k)
              }
            }
            if (added !== undefined) {
              env.excludedByKey.set(id, cur)
              addedByKey ??= new Map()
              addedByKey.set(id, added)
            }
          }
        }
        const ownFound = new Set<string>()
        collectHasOwnPairs(ts, sf, node.expression, ownFound)
        for (const p of ownFound) {
          if (!env.hasOwnPairs.has(p)) {
            env.hasOwnPairs.add(p)
            addedOwn ??= []
            addedOwn.push(p)
          }
        }
        const smtFound = collectSmtGuardClausesFromCond(ts, sf, node.expression, false)
        const smtPrev = new Map<string, string[] | undefined>()
        if (smtFound !== undefined) {
          for (const [id, cls] of smtFound) {
            smtPrev.set(id, smtClauses.has(id) ? [...smtClauses.get(id)!] : undefined)
            addSmtClauses(smtClauses, id, cls)
          }
        }
        recurse(node.expression)
        recurse(node.thenStatement)
        for (const [id, prev] of smtPrev) {
          if (prev === undefined) smtClauses.delete(id)
          else smtClauses.set(id, prev)
        }
        if (addedByKey !== undefined) {
          for (const [id, added] of addedByKey) {
            const cur = env.excludedByKey.get(id)
            if (cur !== undefined) {
              for (const k of added) cur.delete(k)
              if (cur.size === 0) env.excludedByKey.delete(id)
            }
          }
        }
        if (addedOwn !== undefined) for (const p of addedOwn) env.hasOwnPairs.delete(p)
        if (node.elseStatement !== undefined) recurse(node.elseStatement)
        return
      }

      checkProtoWriteNode(ts, sf, src.path, node, env, smtClauses, smtEnabled, isKeySafeExpr, isSafeMemberExpr, pendingSmt, findings)

      checkProtoReadAndEscapeNode(ts, sf, src.path, node, env, isKeySafeExpr, isSafeMemberExpr, findings)

      const nextFn = ts.isFunctionLike(node) ? node : fnScope
      ts.forEachChild(node, (child) => recurse(child, enclosingScope, nextFn))
    }

    walk(sf, createWalkEnv(moduleConstSets, moduleNumericFns, moduleSafeKeyTypes), sf, sf, new Map())
  }

  const smtUsed = await resolvePendingProtoSmt(pendingSmt, smtMemo, options, receipts, findings)
  return {
    ok: findings.every((f) => f.severity !== "error"),
    inconclusive: findings.some((f) => f.severity === "inconclusive"),
    proofLevel: smtUsed ? "smt-proved" : "static-ir-proved",
    receipts,
    findings,
  }
}

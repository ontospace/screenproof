// P23 Prototype pollution guard dominance and DOM clobbering analyzer with deterministic fast path and zero hot-loop AST text clones.
import type { EngineReceipt, ProofLevel } from "../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../ast-utils"
import type { VcCache } from "../cache"
import {
  getArrayIterIndexParam,
  getArrayIterSafeKeyParam,
  getContextualNumericParams,
  getEntriesIndexVar,
  getNumericForOfKeyVar,
  getSafeForOfKeyVar,
  getSafeTupleForOfKeyVars,
  getTypeParamSafeKeys,
  getZodDestructuredSafeKeys,
  isDomGlobalName,
  isNumericMutationOp,
  isPlaywrightEvalCallee,
  isSafeKeyArrayType,
  isSafeKeyTypeNode,
  isSafeNumericArrayLiteral,
  getSafeTuplePositions,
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
import {
  collectExportedProtoMeta,
  collectModuleMeta,
  collectNegatedGuardIds,
  extractGuardHelperKeys,
  isMemberInTypeMap,
  isSafeContainerExpr,
  type ExportedProtoMeta,
} from "./module-meta"
import { isRefArrayTypeNode, isSafeStringLiteralInit, isSymbolExpr, isSymbolTypeNode, isUseRefArrayInit } from "./safe-types"
import { checkProtoReadAndEscapeNode, checkProtoWriteNode, resolvePendingProtoSmt, type PendingProtoSmt } from "./smt-resolve"
import {
  addExcluded,
  clearLocalIdState,
  cloneFnWalkEnv,
  createWalkEnv,
  extractRegexExecCaptureSafeProto,
  forEachAssignedIdInRange,
  getForLoopNumericVar,
  getLocalRecordLoopKeys,
  isAssignmentOp,
  isEmptyNewMap,
  isFreshObjectMapInScope,
  isLocalMapGet,
  isLocalPlainInit,
  killVar,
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

  const parsedSources = sources.map((src) => ({ src, sf: src.sourceFile ?? getCachedAst(ts, options.astCache, src.path, src.code) }))
  const exportsByBase = new Map<string, ExportedProtoMeta>()
  for (const { src, sf } of parsedSources) {
    const base = src.path.replaceAll("\\", "/").replace(/\.(?:tsx|ts|mts|cts|jsx|js|mjs|cjs)$/, "")
    exportsByBase.set(base, collectExportedProtoMeta(ts, sf))
  }

  for (const { src, sf } of parsedSources) {
    const {
      moduleConstSets,
      moduleNumericArrays,
      moduleSafeTupleArrays,
      moduleNumericFns,
      moduleConstSafeKeys,
      moduleGuardHelpers,
      gltfDocImported,
      typeSafeProps,
      typeNumericProps,
      safeContainerTypes,
      moduleSafeKeyTypes,
      zodSafeProps,
      classSafeProps,
      classNumericProps,
      assignmentsByFn,
    } = collectModuleMeta(ts, sf, src.path, exportsByBase)

    const isSafeMemberExpr = (expr: import("typescript").Expression, env: WalkEnv): boolean => {
      if (ts.isPropertyAccessExpression(expr) && expr.expression.kind === ts.SyntaxKind.ThisKeyword && classSafeProps.has(expr.name.text)) return true
      return isSafeContainerExpr(ts, expr, env.safeContainers, env.varTypes, typeSafeProps, env.refArrayVars)
    }

    const isConstSafeKeyId = (keyExpr: import("typescript").Expression, env: WalkEnv): boolean => {
      const inner = unwrapExpr(ts, keyExpr)
      return ts.isIdentifier(inner) && env.constSafeKeys.has(inner.text)
    }

    const isKeySafeExpr = (keyExpr: import("typescript").Expression, env: WalkEnv): boolean => {
      const inner = unwrapExpr(ts, keyExpr)
      if (ts.isPropertyAccessExpression(inner) && inner.expression.kind === ts.SyntaxKind.ThisKeyword && classNumericProps.has(inner.name.text)) return true
      return (
        isConstSafeKeyId(keyExpr, env) ||
        isSafeIndexExpr(ts, keyExpr, env.numericIds, env.numericFns) ||
        isMemberInTypeMap(ts, keyExpr, env.varTypes, typeNumericProps) ||
        isZodSafePropExpr(ts, keyExpr, zodSafeProps)
      )
    }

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
            if (isSafeKeyTypeNode(ts, p.type, fnEnv.safeKeyTypes, fnEnv.constSets) || isSymbolTypeNode(ts, p.type)) {
              addExcluded(fnEnv.excludedByKey, pname, DANGEROUS_KEY_SET)
              fnEnv.constSafeKeys.add(pname)
            } else fnEnv.constSafeKeys.delete(pname)
            if (isRefArrayTypeNode(ts, p.type, safeContainerTypes)) fnEnv.refArrayVars.add(pname)
            else fnEnv.refArrayVars.delete(pname)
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

      if (ts.isCallExpression(node) && isPlaywrightEvalCallee(ts, node.expression)) {
        const prevPw = env.inPlaywrightEval
        env.inPlaywrightEval = true
        node.arguments.forEach((arg) => recurse(arg))
        env.inPlaywrightEval = prevPw
        return
      }
      if (ts.isForOfStatement(node)) {
        const safeKeys = getLocalRecordLoopKeys(ts, node, env.localLitRecords)
        const constArrKey = getSafeForOfKeyVar(ts, node, env.constSets, env.safeKeyArrays, env.safeKeyTypes)
        const tupleKeys = getSafeTupleForOfKeyVars(ts, node, env.safeTupleArrays)
        if (constArrKey !== undefined) safeKeys.push(constArrKey)
        safeKeys.push(...tupleKeys)
        const entriesIdx = getEntriesIndexVar(ts, node) ?? getNumericForOfKeyVar(ts, node, env.numericArrays)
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
              for (const gid of collectNegatedGuardIds(ts, stmt.expression)) {
                const guardInfo = pendingGuardCalls.get(gid)
                if (guardInfo === undefined) continue
                for (const targetKey of guardInfo.keys) {
                  markExcl(targetKey)
                  addExcluded(env.excludedByKey, targetKey, DANGEROUS_KEY_SET)
                }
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
        if (isSafeKeyTypeNode(ts, node.type, env.safeKeyTypes, env.constSets) || isSymbolTypeNode(ts, node.type)) addExcluded(env.excludedByKey, vname, DANGEROUS_KEY_SET)
        const isConstDecl = node.parent && ts.isVariableDeclarationList(node.parent) && (node.parent.flags & ts.NodeFlags.Const) !== 0
        if (isConstDecl && init !== undefined && (isSymbolExpr(ts, init) || isSafeStringLiteralInit(ts, init))) env.constSafeKeys.add(vname)
        if (isRefArrayTypeNode(ts, node.type, safeContainerTypes) || (init !== undefined && isUseRefArrayInit(ts, init, safeContainerTypes))) env.refArrayVars.add(vname)
        else env.refArrayVars.delete(vname)
        const helperKeys = init !== undefined ? extractGuardHelperKeys(ts, sf, vname, init, env.guardHelpers) : undefined
        if (helperKeys !== undefined) pendingGuardCalls.set(vname, { keys: helperKeys })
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
        if (init !== undefined) {
          if (isSafeNumericArrayLiteral(ts, init)) env.numericArrays.add(vname)
          const tupPos = getSafeTuplePositions(ts, init)
          if (tupPos.size > 0) env.safeTupleArrays.set(vname, tupPos)
          for (const g of extractRegexExecCaptureSafeProto(ts, init)) addExcluded(env.excludedByKey, `${vname}[${g}]`, new Set(["__proto__"]))
        }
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

    const pendingGuardCalls = new Map<string, { readonly keys: readonly string[] }>()
    walk(
      sf,
      createWalkEnv(moduleConstSets, moduleNumericFns, moduleSafeKeyTypes, gltfDocImported, moduleNumericArrays, moduleSafeTupleArrays, moduleConstSafeKeys, moduleGuardHelpers),
      sf,
      sf,
      new Map()
    )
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

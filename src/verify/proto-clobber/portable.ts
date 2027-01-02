// P23 Prototype pollution guard dominance and DOM clobbering analyzer with deterministic fast path and zero hot-loop AST text clones.
import { mapAsync } from "../../lang/ts/async"
import type { EngineReceipt, ProofLevel } from "../../receipt"
import { getCachedAst, loadTypeScript, type SharedAstCache } from "../ast-utils"
import type { VcCache } from "../cache"
import {
  getArrayIterIndexParam,
  getArrayIterSafeKeyParam,
  getContextualNumericParams,
  getEntriesIndexVar,
  getNumericForOfKeyVar,
  getObjectNumericForOfKeys,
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
  registerInlineTypeLiteral,
} from "./dom-globals"
import {
  DANGEROUS_KEY_SET,
  EMPTY_STRING_SET,
  collectAllExcludedKeysFromCond,
  collectHasOwnPairs,
  collectSmtGuardClausesFromCond,
  extractStringSetValues,
  isNumericExpr,
  isNumericTypeNode,
  isSafeArrayOrMapType,
  isSafeIndexExpr,
} from "./guards"
import {
  collectExportedProtoMeta,
  collectModuleMeta,
  collectNegatedGuardIds,
  extractGuardHelperKeys,
  inferAssignedTypeName,
  isNumericMemberExpr,
  isSafeContainerExprFull,
  type ExportedProtoMeta,
} from "./module-meta"
import { isNumericArrayTypeNode, isRefArrayTypeNode, isSafeLiteralPrefixCall, isSafeStringLiteralInit, isSymbolExpr, isSymbolTypeNode, isUseRefArrayInit } from "./safe-types"
import { checkProtoReadAndEscapeNode, checkProtoWriteNode, resolvePendingProtoSmt, type PendingProtoSmt } from "./smt-resolve"
import {
  addExcluded,
  applyParamTypes,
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
  shadowBindingGlobals,
  shadowImportGlobals,
  unwrapExpr,
  type BlockSave,
  type WalkEnv,
} from "./local-scope"
import { extractReplaceGuardClause } from "./replace-guards"

export interface ProtoClobberSourceInput {
  readonly path: string
  readonly code: string
  readonly sourceFile?: import("../../lang/ts").SourceFile
}

export interface ProtoClobberOptions {
  readonly onlyFiles?: ReadonlySet<string>
  /** Use Z3 `QF_S` to confirm non-literal string guards (`startsWith`, regex, `replace`); literal sets stay deterministic. */
  readonly solve?: typeof import("../smt").runZ3Smt2
  readonly signal?: AbortSignal
  readonly useSmt?: boolean
  readonly skipSmt?: boolean
  readonly z3Path?: string
  readonly smtTimeoutMs?: number
  readonly cache?: VcCache
  readonly astCache?: SharedAstCache
}

export interface ProtoClobberFinding {
  readonly receipt?: EngineReceipt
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
  readonly obligations: number
  readonly receipts: readonly EngineReceipt[]
  readonly findings: readonly ProtoClobberFinding[]
}

/**
 * Verify P23 prototype pollution guard dominance, `Object.hasOwn` on sensitive reads,
 * DOM clobbering on `window.*`/`document.*`, and fail-closed escape downgrades.
 */
export const verifyPortableObjectFlow = async (sources: readonly ProtoClobberSourceInput[], options: ProtoClobberOptions = {}): Promise<ProtoClobberReport> => {
  const ts = await loadTypeScript()
  const findings: ProtoClobberFinding[] = []
  const receipts: EngineReceipt[] = []
  let obligations = 0
  if (ts === undefined) return { ok: false, inconclusive: true, proofLevel: "unverified", receipts, findings, obligations }
  const smtEnabled = !!options.solve && options.skipSmt !== true && options.useSmt !== false
  const smtMemo = new Map<string, import("../smt").SmtRunResult>()
  const pendingSmt: PendingProtoSmt[] = []
  const addSmtClauses = (map: Map<string, string[]>, key: string, clauses: readonly string[]): void => {
    const cur = map.get(key) ?? []
    for (const c of clauses) if (!cur.includes(c)) cur.push(c)
    map.set(key, cur)
  }
  const parsedSources = await mapAsync(sources, async (src) => ({ src, sf: src.sourceFile ?? (await getCachedAst(ts, options.astCache, src.path, src.code)) }))
  const exportsByBase = new Map<string, ExportedProtoMeta>()
  for (const { src, sf } of parsedSources) {
    exportsByBase.set(src.path.replaceAll("\\", "/").replace(/\.(?:tsx|ts|mts|cts|jsx|js|mjs|cjs)$/, ""), collectExportedProtoMeta(ts, sf))
  }
  for (const { src, sf } of parsedSources) {
    if (options.onlyFiles && !options.onlyFiles.has(src.path)) continue
    const meta = collectModuleMeta(ts, sf, src.path, exportsByBase)
    const { safeContainerTypes, zodSafeProps, assignmentsByFn } = meta
    const isSafeMemberExpr = (expr: import("../../lang/ts").Expression, env: WalkEnv): boolean => isSafeContainerExprFull(ts, sf, expr, env, meta)
    const isNumMember =
      (env: WalkEnv) =>
      (e: import("../../lang/ts").Expression): boolean =>
        isNumericMemberExpr(ts, e, env, meta)

    const isKeySafeExpr = (keyExpr: import("../../lang/ts").Expression, env: WalkEnv): boolean => {
      const inner = unwrapExpr(ts, keyExpr)
      const isNum = isNumMember(env)
      const excl = ts.isIdentifier(inner) ? env.excludedByKey.get(inner.text) : undefined
      return (
        (excl !== undefined && excl.has("__proto__") && excl.has("constructor") && excl.has("prototype")) ||
        (ts.isIdentifier(inner) && env.constSafeKeys.has(inner.text)) ||
        isSafeLiteralPrefixCall(ts, keyExpr, env.safePrefixFns) ||
        isSafeIndexExpr(ts, keyExpr, env.numericIds, env.numericFns, isNum) ||
        isNum(keyExpr) ||
        isZodSafePropExpr(ts, keyExpr, zodSafeProps)
      )
    }
    const inlineKey = (t: import("../../lang/ts").TypeNode | undefined): string | undefined =>
      registerInlineTypeLiteral(ts, sf, t, safeContainerTypes, meta.typeSafeProps, meta.typeNumericProps, meta.typeSafeElemProps)

    const walk = (
      node: import("../../lang/ts").Node,
      env: WalkEnv,
      enclosingScope: import("../../lang/ts").Node,
      fnScope: import("../../lang/ts").Node,
      smtClauses: Map<string, string[]>
    ): void => {
      const recurse = (child: import("../../lang/ts").Node, nextScope = enclosingScope, nextFn = fnScope, nextSmt = smtClauses): void =>
        walk(child, env, nextScope, nextFn, nextSmt)

      if (ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node) || ts.isMethodDeclaration(node)) {
        const fnEnv = cloneFnWalkEnv(env)
        for (const tp of getTypeParamSafeKeys(ts, node)) fnEnv.safeKeyTypes.add(tp)
        for (const p of node.parameters) {
          applyParamTypes(
            ts,
            sf,
            p,
            fnEnv,
            safeContainerTypes,
            inlineKey,
            (t) => isNumericArrayTypeNode(ts, t),
            (t) => isSafeKeyTypeNode(ts, t, fnEnv.safeKeyTypes, fnEnv.constSets),
            (t) => isSymbolTypeNode(ts, t),
            (t) => isRefArrayTypeNode(ts, t, safeContainerTypes),
            (t) => isSafeKeyArrayType(ts, t, fnEnv.safeKeyTypes, fnEnv.constSets),
            isDomGlobalName
          )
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
        const addedNums = [
          getEntriesIndexVar(ts, node) ?? getNumericForOfKeyVar(ts, node, env.numericArrays),
          ...getObjectNumericForOfKeys(ts, node, env.objectArrayNumericProps),
        ].filter((k): k is string => k !== undefined && !env.numericIds.has(k))
        const loopDecl = ts.isVariableDeclarationList(node.initializer) ? node.initializer.declarations[0] : undefined
        const shadowed = loopDecl !== undefined && ts.isIdentifier(loopDecl.name) && isDomGlobalName(loopDecl.name.text) && !env.shadowedGlobals.has(loopDecl.name.text)
        if (shadowed) env.shadowedGlobals.add((loopDecl!.name as import("../../lang/ts").Identifier).text)
        for (const k of addedNums) env.numericIds.add(k)
        for (const k of safeKeys) addExcluded(env.excludedByKey, k, DANGEROUS_KEY_SET)
        recurse(node.statement)
        for (const k of safeKeys) env.excludedByKey.delete(k)
        for (const k of addedNums) env.numericIds.delete(k)
        if (shadowed) env.shadowedGlobals.delete((loopDecl!.name as import("../../lang/ts").Identifier).text)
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

      if (ts.isImportDeclaration(node)) shadowImportGlobals(ts, node, env.shadowedGlobals, isDomGlobalName)

      if (ts.isVariableDeclaration(node)) {
        shadowBindingGlobals(ts, node.name, env.shadowedGlobals, isDomGlobalName)
        for (const zk of getZodDestructuredSafeKeys(ts, node, zodSafeProps)) {
          addExcluded(env.excludedByKey, zk, DANGEROUS_KEY_SET)
          env.constSafeKeys.add(zk)
        }
      }
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)) {
        const init = node.initializer
        const vname = node.name.text
        if (isDomGlobalName(vname)) env.shadowedGlobals.add(vname)
        const isSafe = isSafeArrayOrMapType(ts, node.type, safeContainerTypes) || (init !== undefined && isSafeMemberExpr(init, env))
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
        if (isNumericTypeNode(ts, node.type) || (init !== undefined && isNumericExpr(ts, init, env.numericIds, env.numericFns, isNumMember(env)))) env.numericIds.add(vname)
        else env.numericIds.delete(vname)
        if (isNumericArrayTypeNode(ts, node.type)) env.numericArrays.add(vname)
        const vref =
          node.type !== undefined && ts.isTypeReferenceNode(node.type) && ts.isIdentifier(node.type.typeName)
            ? node.type.typeName.text
            : (inlineKey(node.type) ?? (init !== undefined ? inferAssignedTypeName(ts, init, meta) : undefined))
        if (vref !== undefined) env.varTypes.set(vname, vref)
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
          const rhsNum = isNumericExpr(ts, node.right, env.numericIds, env.numericFns, isNumMember(env))
          const isSafe = isEq && isSafeMemberExpr(node.right, env)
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

      if (checkProtoWriteNode(ts, sf, src.path, node, env, smtClauses, smtEnabled, isKeySafeExpr, isSafeMemberExpr, pendingSmt, findings)) obligations++

      checkProtoReadAndEscapeNode(ts, sf, src.path, node, env, isKeySafeExpr, isSafeMemberExpr, findings)

      const nextFn = ts.isFunctionLike(node) ? node : fnScope
      ts.forEachChild(node, (child) => recurse(child, enclosingScope, nextFn))
    }

    const pendingGuardCalls = new Map<string, { readonly keys: readonly string[] }>()
    walk(
      sf,
      createWalkEnv(
        meta.moduleConstSets,
        meta.moduleNumericFns,
        meta.moduleSafeKeyTypes,
        meta.gltfDocImported,
        meta.moduleNumericArrays,
        meta.moduleSafeTupleArrays,
        meta.moduleConstSafeKeys,
        meta.moduleGuardHelpers,
        meta.moduleSafeContainerFns,
        meta.moduleSafePrefixFns,
        meta.moduleObjectArrayNumericProps
      ),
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
    obligations,
    findings,
  }
}

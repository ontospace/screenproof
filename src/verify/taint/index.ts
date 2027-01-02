// P19 inter-procedural PII/Secret taint-to-sink and pre-submit form barrier analyzer over TS/TSX AST.
import { mapAsync } from "../../lang/ts/async"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import { getCachedAst, loadTypeScript } from "../ast-utils"
import { readTaintAnnotation } from "./annotation"
import {
  DEFAULT_DECLASSIFIERS,
  DEFAULT_SINK_MAX_RANK,
  PUBLIC_TAINT,
  classifyIdentifierName,
  formatTaintSet,
  isSensitiveTaint,
  joinTaint,
  matchDeclassifier,
  maxTaintRank,
  taintSetsEqual,
  type TaintLabel,
  type TaintSet,
  type TaintSinkKind,
} from "./lattice"
import {
  calleeName,
  collectBindingNames,
  detectSink,
  getLine,
  hasInlineDeclassifyComment,
  isFormValueAccess,
  isFunctionNode,
  isInPreSubmitHandler,
  isNetworkCall,
  normalizeModulePath,
  resolveFnName,
  resolveImportedPath,
  type BoundParam,
  type FileImports,
} from "./sinks"
import type { DeclassifiedFlow, EvalResult, FnRecord, SourceInput, TaintAnalysisOptions, TaintFinding, TaintReport } from "./types"

export { DEFAULT_DECLASSIFIERS, classifyIdentifierName, formatTaintSet, joinTaint, type DeclassifierSpec, type TaintLabel, type TaintSet, type TaintSinkKind } from "./lattice"
export type { DeclassifiedFlow, FunctionTaintSummary, SourceInput, TaintAnalysisOptions, TaintFinding, TaintReport } from "./types"

/**
 * Verify P19 cross-function PII/Secret taint-to-sink hygiene and pre-submit form barriers
 * across one or more TypeScript/TSX modules using a fixed-point inter-procedural summary pass.
 */
export const verifyTaintHygiene = async (sources: readonly SourceInput[], options: TaintAnalysisOptions = {}): Promise<TaintReport> => {
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return { ok: false, proofLevel: "unverified", obligations: 0, findings: [], declassifiedFlows: [], functionSummaries: [] }
  }
  let obligations = 0
  const declassifiers = options.declassifiers ?? DEFAULT_DECLASSIFIERS
  const sinkMaxRank = { ...DEFAULT_SINK_MAX_RANK, ...options.sinkMaxRank }
  const customSources = new Set((options.customSourceNames ?? []).map((s) => s.toLowerCase()))

  const sourceFiles = await mapAsync(sources, async (s) => ({
    path: s.path,
    sf: s.sourceFile ?? (await getCachedAst(ts, options.astCache, s.path, s.code)),
  }))

  const knownPaths = new Set(sourceFiles.map((s) => normalizeModulePath(s.path)))
  const importsByFile = new Map<string, FileImports>()
  const fnRecords: FnRecord[] = []
  const fnByFileAndName = new Map<string, Map<string, FnRecord[]>>()

  for (const { path, sf } of sourceFiles) {
    const normPath = normalizeModulePath(path)
    const fileImports: FileImports = { named: new Map(), namespaces: new Map() }
    importsByFile.set(normPath, fileImports)
    const localMap = new Map<string, FnRecord[]>()
    fnByFileAndName.set(normPath, localMap)

    for (const stmt of sf.statements) {
      if (ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier) && stmt.importClause && !isTypeOnlyImport(stmt.importClause)) {
        const target = resolveImportedPath(normPath, stmt.moduleSpecifier.text, knownPaths)
        if (target === undefined) continue
        if (stmt.importClause.name) {
          fileImports.named.set(stmt.importClause.name.text, { targetFile: target, exportedName: "default" })
        }
        const nb = stmt.importClause.namedBindings
        if (nb && ts.isNamespaceImport(nb)) {
          fileImports.namespaces.set(nb.name.text, target)
        } else if (nb && ts.isNamedImports(nb)) {
          for (const el of nb.elements) {
            if (!el.isTypeOnly) {
              fileImports.named.set(el.name.text, { targetFile: target, exportedName: (el.propertyName ?? el.name).text })
            }
          }
        }
      }
    }

    const collect = (node: import("../../lang/ts").Node): void => {
      if (isFunctionNode(ts, node)) {
        const name = resolveFnName(ts, node)
        const boundParams: BoundParam[] = []
        node.parameters.forEach((p, idx) => collectBindingNames(ts, p.name, idx, boundParams))
        const rec: FnRecord = {
          key: `${path}:${getLine(sf, node.getStart(sf))}:${name}`,
          name,
          file: path,
          params: node.parameters.map((p) => (ts.isIdentifier(p.name) ? p.name.text : p.name.getText(sf))),
          boundParams,
          node,
          sf,
          preSubmitContext: isInPreSubmitHandler(ts, node) || /^handle(Input|Change)/.test(name),
          returnTaint: PUBLIC_TAINT,
          paramToReturn: new Set(),
          paramToSink: new Map(),
        }
        fnRecords.push(rec)
        const list = localMap.get(name) ?? []
        list.push(rec)
        localMap.set(name, list)
      }
      ts.forEachChild(node, collect)
    }
    collect(sf)
  }

  const resolveCallees = (callerFile: string, callExprName: string): readonly FnRecord[] => {
    const normCaller = normalizeModulePath(callerFile)
    const fileImports = importsByFile.get(normCaller)
    if (callExprName.includes(".")) {
      const dotIdx = callExprName.lastIndexOf(".")
      const obj = callExprName.slice(0, dotIdx)
      const method = callExprName.slice(dotIdx + 1)
      const nsTarget = fileImports?.namespaces.get(obj)
      if (nsTarget !== undefined) return fnByFileAndName.get(nsTarget)?.get(method) ?? []
      return []
    }
    const localHits = fnByFileAndName.get(normCaller)?.get(callExprName)
    if (localHits !== undefined && localHits.length > 0) return localHits
    const imported = fileImports?.named.get(callExprName)
    if (imported !== undefined) {
      const targetMap = fnByFileAndName.get(imported.targetFile)
      if (imported.exportedName === "default") {
        const all = targetMap ? [...targetMap.values()].flat() : []
        return all.filter((f) => f.name === "default" || f.name === callExprName)
      }
      return targetMap?.get(imported.exportedName) ?? []
    }
    return []
  }

  const labelFromName = (name: string): TaintLabel | undefined => (customSources.has(name.toLowerCase()) ? { kind: "pii", tag: name } : classifyIdentifierName(name))

  const findings: TaintFinding[] = []
  const seenFindings = new Set<string>()
  const declassifiedFlows: DeclassifiedFlow[] = []
  const seenDeclass = new Set<string>()

  const pushFinding = (f: TaintFinding): void => {
    const key = `${f.code}|${f.location}|${f.sinkName}|${formatTaintSet(f.taint)}`
    if (seenFindings.has(key)) return
    seenFindings.add(key)
    findings.push(f)
  }

  const analyzeScope = (
    sf: import("../../lang/ts").SourceFile,
    path: string,
    rootNode: import("../../lang/ts").Node,
    fnRec: FnRecord | undefined,
    emitFindings: boolean
  ): boolean => {
    let changed = false
    const varEnv = new Map<string, TaintSet>()
    const paramOrigins = new Map<string, Set<number>>()

    if (fnRec !== undefined) {
      for (const bp of fnRec.boundParams) {
        paramOrigins.set(bp.localName, new Set([bp.paramIndex]))
        const pNode = fnRec.node.parameters[bp.paramIndex]
        const ann = pNode !== undefined ? readTaintAnnotation(ts, sf, pNode) : undefined
        const named = ann === undefined ? (labelFromName(bp.localName) ?? labelFromName(bp.sourceName)) : undefined
        const inferred = ann ?? (named === undefined ? undefined : [named])
        if (inferred !== undefined) varEnv.set(bp.localName, joinTaint(PUBLIC_TAINT, inferred))
      }
    }

    const joinResults = (items: readonly EvalResult[]): EvalResult => {
      let taint = PUBLIC_TAINT
      const params = new Set<number>()
      for (const item of items) {
        taint = joinTaint(taint, item.taint)
        for (const p of item.params) params.add(p)
      }
      return { taint, params }
    }

    const evalExpr = (expr: import("../../lang/ts").Expression): EvalResult => {
      if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isNonNullExpression(expr) || ts.isAwaitExpression(expr)) {
        return evalExpr(expr.expression)
      }
      if (ts.isIdentifier(expr)) {
        const envTaint = varEnv.get(expr.text)
        const nameLbl = envTaint === undefined ? labelFromName(expr.text) : undefined
        return { taint: envTaint ?? (nameLbl !== undefined ? [nameLbl] : PUBLIC_TAINT), params: new Set(paramOrigins.get(expr.text) ?? []) }
      }
      if (isFormValueAccess(ts, expr)) return { taint: [{ kind: "pii", tag: "form-input" }], params: new Set() }
      if (ts.isPropertyAccessExpression(expr)) {
        const base = evalExpr(expr.expression)
        const propLbl = labelFromName(expr.name.text)
        return { taint: propLbl !== undefined ? joinTaint(base.taint, [propLbl]) : base.taint, params: base.params }
      }
      if (ts.isElementAccessExpression(expr)) {
        const base = evalExpr(expr.expression)
        const idx = expr.argumentExpression !== undefined && ts.isStringLiteral(expr.argumentExpression) ? labelFromName(expr.argumentExpression.text) : undefined
        return { taint: idx !== undefined ? joinTaint(base.taint, [idx]) : base.taint, params: base.params }
      }
      if (ts.isTemplateExpression(expr)) return joinResults(expr.templateSpans.map((s) => evalExpr(s.expression)))
      if (ts.isBinaryExpression(expr)) return joinResults([evalExpr(expr.left), evalExpr(expr.right)])
      if (ts.isConditionalExpression(expr)) return joinResults([evalExpr(expr.whenTrue), evalExpr(expr.whenFalse)])
      if (ts.isArrayLiteralExpression(expr)) return joinResults(expr.elements.map(evalExpr))
      if (ts.isObjectLiteralExpression(expr)) {
        const parts: EvalResult[] = []
        for (const prop of expr.properties) {
          if (ts.isPropertyAssignment(prop)) parts.push(evalExpr(prop.initializer))
          else if (ts.isShorthandPropertyAssignment(prop)) parts.push(evalExpr(prop.name))
          else if (ts.isSpreadAssignment(prop)) parts.push(evalExpr(prop.expression))
        }
        return joinResults(parts)
      }
      if (ts.isCallExpression(expr)) {
        const name = calleeName(ts, expr.expression)
        const shortName = name.includes(".") ? (name.split(".").pop() ?? name) : name
        const argResults = expr.arguments.map(evalExpr)
        const combined = joinResults(argResults)
        const decl = matchDeclassifier(shortName, combined.taint, declassifiers) ?? matchDeclassifier(name, combined.taint, declassifiers)
        if (decl !== undefined && isSensitiveTaint(combined.taint)) {
          if (emitFindings) {
            const loc = `${path}:${getLine(sf, expr.getStart(sf))}`
            const dk = `${decl.name}|${loc}`
            if (!seenDeclass.has(dk)) {
              seenDeclass.add(dk)
              declassifiedFlows.push({ declassifier: decl.name, auditRef: decl.auditRef, taint: combined.taint, location: loc })
            }
          }
          return { taint: PUBLIC_TAINT, params: new Set(), declassified: true }
        }
        const callees = resolveCallees(path, name)
        let outTaint = PUBLIC_TAINT
        const outParams = new Set<number>()
        for (const c of callees) {
          outTaint = joinTaint(outTaint, c.returnTaint)
          for (const pIdx of c.paramToReturn) {
            const ar = argResults[pIdx]
            if (ar !== undefined) {
              outTaint = joinTaint(outTaint, ar.taint)
              for (const p of ar.params) outParams.add(p)
            }
          }
        }
        if (callees.length === 0) {
          if (/^(JSON\.stringify|encodeURIComponent|String|template)/.test(name)) return combined
          const lbl = labelFromName(shortName)
          if (lbl !== undefined) outTaint = joinTaint(outTaint, [lbl])
        }
        return { taint: outTaint, params: outParams }
      }
      return { taint: PUBLIC_TAINT, params: new Set() }
    }

    const recordAndEmit = (
      sinkKind: TaintSinkKind,
      sinkName: string,
      res: EvalResult,
      loc: string,
      line: number,
      trace: readonly string[],
      inlineDecl: string | undefined
    ): void => {
      if (fnRec !== undefined) {
        for (const pIdx of res.params) {
          const sk = `${pIdx}|${sinkKind}|${sinkName}`
          if (!fnRec.paramToSink.has(sk)) {
            fnRec.paramToSink.set(sk, { paramIndex: pIdx, sink: sinkKind, sinkName })
            changed = true
          }
        }
      }
      if (emitFindings) obligations++
      if (!emitFindings || maxTaintRank(res.taint) <= sinkMaxRank[sinkKind]) return
      if (inlineDecl !== undefined) {
        const dk = `${inlineDecl}|${loc}`
        if (!seenDeclass.has(dk)) {
          seenDeclass.add(dk)
          declassifiedFlows.push({ declassifier: `comment:${inlineDecl}`, auditRef: inlineDecl, taint: res.taint, location: loc })
        }
        return
      }
      pushFinding({
        code: sinkKind === "pre-submit-network" ? "pre-submit-form-leak" : "taint-sink-leak",
        severity: "error",
        sink: sinkKind,
        sinkName,
        taint: res.taint,
        location: loc,
        message: `${formatTaintSet(res.taint)} flows into ${sinkKind} sink "${sinkName}" without an audited declassifier.`,
        trace: [...trace, `${sinkName}@L${line}`],
      })
    }

    const checkSinkArgs = (node: import("../../lang/ts").CallExpression, name: string, argIndices: readonly number[], sinkKind: TaintSinkKind): void => {
      const inlineDecl = hasInlineDeclassifyComment(sf.text, node.getStart(sf))
      const line = getLine(sf, node.getStart(sf))
      const loc = `${path}:${line}`
      const origin = fnRec !== undefined ? `${fnRec.file}:${fnRec.name}` : path

      for (const idx of argIndices) {
        const arg = node.arguments[idx]
        if (arg !== undefined) recordAndEmit(sinkKind, name, evalExpr(arg), loc, line, [origin], inlineDecl)
      }
      for (const callee of resolveCallees(path, name)) {
        for (const ps of callee.paramToSink.values()) {
          const arg = node.arguments[ps.paramIndex]
          if (arg !== undefined) recordAndEmit(ps.sink, ps.sinkName, evalExpr(arg), loc, line, [origin, `${callee.name}()`], inlineDecl)
        }
      }
    }

    const recordReturn = (expr: import("../../lang/ts").Expression): void => {
      if (fnRec === undefined) return
      const res = evalExpr(expr)
      const merged = joinTaint(fnRec.returnTaint, res.taint)
      if (!taintSetsEqual(merged, fnRec.returnTaint)) {
        fnRec.returnTaint = merged
        changed = true
      }
      for (const pIdx of res.params) {
        if (!fnRec.paramToReturn.has(pIdx)) {
          fnRec.paramToReturn.add(pIdx)
          changed = true
        }
      }
    }

    const walk = (node: import("../../lang/ts").Node): void => {
      if (node !== rootNode && isFunctionNode(ts, node)) return
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
        const res = evalExpr(node.initializer)
        const ann = readTaintAnnotation(ts, sf, node.parent)
        const nameLbl = res.declassified === true ? undefined : labelFromName(node.name.text)
        const prev = varEnv.get(node.name.text) ?? PUBLIC_TAINT
        let next = ann !== undefined ? joinTaint(res.taint, ann) : res.taint
        if (nameLbl !== undefined) next = joinTaint(next, [nameLbl])
        varEnv.set(node.name.text, joinTaint(prev, next))
        if (res.params.size > 0) paramOrigins.set(node.name.text, res.params)
      }
      if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
        const lhsName = calleeName(ts, node.left)
        const rhs = evalExpr(node.right)
        const line = getLine(sf, node.getStart(sf))
        if (/^(window\.)?location(\.href|\.search|\.hash)?$/.test(lhsName)) {
          recordAndEmit(
            "url",
            lhsName,
            rhs,
            `${path}:${line}`,
            line,
            [fnRec !== undefined ? `${fnRec.file}:${fnRec.name}` : path],
            hasInlineDeclassifyComment(sf.text, node.getStart(sf))
          )
        } else if (ts.isIdentifier(node.left)) {
          varEnv.set(node.left.text, joinTaint(varEnv.get(node.left.text) ?? PUBLIC_TAINT, rhs.taint))
        }
      }
      if (ts.isReturnStatement(node) && node.expression !== undefined) {
        recordReturn(node.expression)
      }
      if (ts.isCallExpression(node)) {
        const name = calleeName(ts, node.expression)
        const sink = detectSink(name)
        if (sink !== undefined) checkSinkArgs(node, name, sink.argIndices, sink.kind)
        if (fnRec?.preSubmitContext === true && isNetworkCall(name)) checkSinkArgs(node, name, [0, 1], "pre-submit-network")
        if (sink === undefined && !(fnRec?.preSubmitContext === true && isNetworkCall(name))) checkSinkArgs(node, name, [], "console")
      }
      ts.forEachChild(node, walk)
    }

    const scopeBody = fnRec !== undefined && fnRec.node.body !== undefined ? fnRec.node.body : rootNode
    walk(scopeBody)
    if (fnRec !== undefined && fnRec.node.body !== undefined && !ts.isBlock(fnRec.node.body)) {
      recordReturn(fnRec.node.body)
    }
    return changed
  }

  // Build reverse call graph for caller-worklist fixed-point propagation
  const callersOf = new Map<FnRecord, Set<FnRecord>>()
  for (const fnRec of fnRecords) {
    const body = fnRec.node.body
    if (body === undefined) continue
    const scanCalls = (n: import("../../lang/ts").Node): void => {
      if (n !== fnRec.node && isFunctionNode(ts, n)) return
      if (ts.isCallExpression(n)) {
        const name = calleeName(ts, n.expression)
        for (const callee of resolveCallees(fnRec.file, name)) {
          let callers = callersOf.get(callee)
          if (callers === undefined) {
            callers = new Set()
            callersOf.set(callee, callers)
          }
          callers.add(fnRec)
        }
      }
      ts.forEachChild(n, scanCalls)
    }
    scanCalls(body)
  }

  // Each change adds a source label, a parameter edge or a sink edge.
  // All three universes are finite. Stop only at a fixed point.
  const worklist = [...fnRecords],
    inQueue = new Set(worklist)
  let wlIdx = 0
  while (wlIdx < worklist.length) {
    const fnRec = worklist[wlIdx++]!
    inQueue.delete(fnRec)
    if (analyzeScope(fnRec.sf, fnRec.file, fnRec.node, fnRec, false)) {
      for (const caller of callersOf.get(fnRec) ?? []) {
        if (!inQueue.has(caller)) {
          inQueue.add(caller)
          worklist.push(caller)
        }
      }
    }
  }
  for (const fnRec of fnRecords) analyzeScope(fnRec.sf, fnRec.file, fnRec.node, fnRec, true)
  for (const { path, sf } of sourceFiles) analyzeScope(sf, path, sf, undefined, true)

  return {
    ok: findings.length === 0,
    proofLevel: "static-ir-proved",
    findings,
    declassifiedFlows,
    obligations,
    functionSummaries: fnRecords.map((f) => ({
      name: f.name,
      file: f.file,
      returnTaint: f.returnTaint,
      paramToReturn: [...f.paramToReturn].sort((a, b) => a - b),
      paramToSink: [...f.paramToSink.values()],
    })),
  }
}

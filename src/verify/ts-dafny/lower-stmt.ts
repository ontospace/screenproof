// Lowers TypeScript functions, statements, loops, and mixed-IO modules to Dafny IR.
import { lineOf, unwrapExpr, type TsModule, type TsSourceFile, type TsStatement } from "./../ast-utils"
import { parseContracts, type ParsedContracts } from "./contracts"
import { extractLoopContracts, extractPureBodyExpr, lowerDoStmt, lowerExprStmt, lowerForOfStmt, lowerForStmt, lowerSwitchStmt } from "./lower-control"
import { lowerTsExpr, parseContractExpr, type ExprLowerCtx } from "./lower-expr"
import { rewriteContractExpr } from "./lower-expr-guards"
import { collectFnEntries, lowerVariableStatement, updateBlockVarCtx } from "./lower-stmt-decls"
import {
  collectExprsFromStmts,
  detectAliasedMutation,
  detectFloatIntSoundnessIssues,
  detectNullUndefinedMix,
  detectParamMutation,
  extractNotNullGuardPaths,
  substExprDeep,
} from "./lower-soundness"
import {
  allReturnsAreIntMath,
  collectThrowingFunctions,
  createLocalAllocator,
  dafnySafeName,
  detectImperativeFeatures,
  detectMixedIo,
  hasAsyncModifier,
  isSafeTryFinally,
  moduleNameFromPath,
} from "./lower-stmt-helpers"
import { collectTypeDecls, createTypeEnv, irTypeToClass, lowerTypeNode, subtreeHasFloatLiteral, type TypeEnv } from "./lower-types"
import type { ContractFinding, IrConst, IrExpr, IrFunction, IrModule, IrParam, IrStmt, IrType, TrustBoundaryNote } from "./types"

const lowerStmt = (
  stmt: TsStatement,
  ts: TsModule,
  parsed: ParsedContracts,
  exprCtx: ExprLowerCtx,
  tempGen: (prefix?: string) => string,
  env: TypeEnv,
  throwingFns: ReadonlySet<string>
): readonly IrStmt[] => {
  const lead = parsed.forNodeLeading(stmt)
  const asserts: IrStmt[] = []
  for (const d of lead) {
    if (d.kind === "assert") {
      parsed.markRead([d])
      asserts.push({ kind: "assert", expr: rewriteContractExpr(parseContractExpr(d.expr, exprCtx), exprCtx) })
    } else if (d.kind === "ghost") {
      parsed.markRead([d])
      asserts.push({ kind: "ghost", code: d.expr })
    }
  }
  if (ts.isBlock(stmt)) {
    let curCtx = exprCtx
    const out: IrStmt[] = [...asserts]
    for (const s of stmt.statements) {
      const lowered = lowerStmt(s, ts, parsed, curCtx, tempGen, env, throwingFns)
      out.push(...lowered)
      if (ts.isVariableStatement(s)) {
        curCtx = updateBlockVarCtx(ts, s, lowered, curCtx, env)
      }
    }
    return out
  }
  if (ts.isReturnStatement(stmt)) {
    return [...asserts, stmt.expression !== undefined ? { kind: "return", value: lowerTsExpr(stmt.expression, exprCtx) } : { kind: "return" }]
  }
  if (ts.isBreakStatement(stmt)) return [...asserts, { kind: "break" }]
  if (ts.isContinueStatement(stmt)) return [...asserts, { kind: "continue" }]
  if (ts.isVariableStatement(stmt)) {
    return [...asserts, ...lowerVariableStatement(stmt, ts, exprCtx, tempGen, env, lowerTsExpr)]
  }
  if (ts.isIfStatement(stmt)) {
    const cond = lowerTsExpr(stmt.expression, exprCtx)
    const guardPaths = extractNotNullGuardPaths(cond)
    const thenCtx = guardPaths.length > 0 ? { ...exprCtx, narrowedOptions: new Set([...(exprCtx.narrowedOptions ?? []), ...guardPaths]) } : exprCtx
    const elseNarrow = cond.kind === "unop" && cond.op === "!" ? extractNotNullGuardPaths(cond.expr) : []
    const elseCtx = elseNarrow.length > 0 ? { ...exprCtx, narrowedOptions: new Set([...(exprCtx.narrowedOptions ?? []), ...elseNarrow]) } : exprCtx
    const thenBranch = lowerStmt(stmt.thenStatement, ts, parsed, thenCtx, tempGen, env, throwingFns)
    const elseBranch = stmt.elseStatement !== undefined ? lowerStmt(stmt.elseStatement, ts, parsed, elseCtx, tempGen, env, throwingFns) : undefined
    return [...asserts, { kind: "if", cond, thenBranch, ...(elseBranch !== undefined ? { elseBranch } : {}) }]
  }
  const boundLowerStmt = (s: TsStatement, t: TsModule, p: ParsedContracts, c: ExprLowerCtx, tg: () => string, e: TypeEnv): readonly IrStmt[] =>
    lowerStmt(s, t, p, c, tg, e, throwingFns)
  if (ts.isSwitchStatement(stmt)) return [...asserts, ...lowerSwitchStmt(stmt, ts, parsed, exprCtx, tempGen, env, boundLowerStmt)]
  if (ts.isForStatement(stmt)) return [...asserts, ...lowerForStmt(stmt, ts, parsed, exprCtx, tempGen, env, boundLowerStmt)]
  if (ts.isForOfStatement(stmt)) return [...asserts, ...lowerForOfStmt(stmt, ts, parsed, exprCtx, tempGen, env, boundLowerStmt)]
  if (ts.isForInStatement(stmt)) {
    exprCtx.addTrustNote({
      name: "for-in",
      reason: "for...in loop cannot be soundly lowered to Dafny.",
      line: exprCtx.lineOfPos(stmt.getStart()),
      filePath: exprCtx.filePath,
      kind: "unsupported-stmt",
    })
    return [...asserts, { kind: "expr", expr: { kind: "raw", code: "/* unsupported-stmt: for-in */ __Unlowerable__" } }]
  }
  if (ts.isWhileStatement(stmt)) {
    const { invs, decs } = extractLoopContracts(stmt.statement, ts, parsed, exprCtx, stmt)
    const cond = lowerTsExpr(stmt.expression, exprCtx)
    const body = lowerStmt(stmt.statement, ts, parsed, exprCtx, tempGen, env, throwingFns)
    return [...asserts, { kind: "while", cond, invariants: invs, decreases: decs, body }]
  }
  if (ts.isDoStatement(stmt)) return [...asserts, ...lowerDoStmt(stmt, ts, parsed, exprCtx, tempGen, env, boundLowerStmt)]
  if (ts.isTryStatement(stmt)) {
    if (isSafeTryFinally(ts, stmt, exprCtx.knownFns, throwingFns)) {
      const tryStmts = stmt.tryBlock.statements
      const last = tryStmts[tryStmts.length - 1]
      const finBody = stmt.finallyBlock!.statements.flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env, throwingFns))
      if (last !== undefined && ts.isReturnStatement(last) && last.expression !== undefined) {
        const initBody = tryStmts.slice(0, -1).flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env, throwingFns))
        const retTmp = tempGen("spTryRet")
        const retVal = lowerTsExpr(last.expression, exprCtx)
        return [...asserts, ...initBody, { kind: "varDecl", name: retTmp, init: retVal, mutable: false }, ...finBody, { kind: "return", value: { kind: "var", name: retTmp } }]
      }
      const tryBody = tryStmts.flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env, throwingFns))
      return [...asserts, ...tryBody, ...finBody]
    }
    exprCtx.addTrustNote({
      name: "try-catch-finally",
      reason: "try/catch/finally cannot be soundly lowered (dropping catch/finally changes semantics).",
      line: exprCtx.lineOfPos(stmt.getStart()),
      filePath: exprCtx.filePath,
      kind: "unsupported-stmt",
    })
    const tryBody = stmt.tryBlock.statements.flatMap((s) => lowerStmt(s, ts, parsed, exprCtx, tempGen, env, throwingFns))
    return [...asserts, ...tryBody]
  }
  if (ts.isExpressionStatement(stmt)) return [...asserts, ...lowerExprStmt(stmt.expression, ts, exprCtx)]
  return asserts
}

/** Lower a TypeScript `SourceFile` (plus optional imported helper files) into an `IrModule`. */
export const lowerTsModule = (ts: TsModule, sf: TsSourceFile, extraFiles: readonly TsSourceFile[] = []): IrModule => {
  const parsed = parseContracts(ts, sf)
  const findings: ContractFinding[] = [...parsed.findings]
  const trustNotes: TrustBoundaryNote[] = []
  const options: Record<string, string> = {}
  const preludeSet = new Set<string>()
  const env = createTypeEnv()
  let backend: string | undefined
  let hasMixedIo = false
  let tempCounter = 0
  const tempGen = (prefix = "sp"): string => `${prefix}_${(tempCounter += 1)}`
  const helperFunctions: IrFunction[] = []

  // Process module-level directives (header directives before first function or declare-type / option / backend).
  for (const d of parsed.directives) {
    if (d.kind === "declare-type" && d.typeName !== undefined) {
      env.opaqueTypes.add(d.typeName)
      env.decls.set(d.typeName, { kind: "opaque", name: d.typeName })
      parsed.markRead([d])
    } else if (d.kind === "option") {
      const [k, v] = d.expr.split(/\s+/)
      if (k !== undefined) options[k] = v ?? "true"
      parsed.markRead([d])
    } else if (d.kind === "backend") {
      backend = d.expr.trim()
      parsed.markRead([d])
    } else if (d.kind === "type") {
      if (d.varName !== undefined && (d.typeName === "nat" || d.typeName === "int" || d.typeName === "real")) env.typeHints.set(d.varName, d.typeName)
      parsed.markRead([d])
    } else if (d.kind === "extern" && d.expr.length > 0) {
      parsed.markRead([d])
    }
  }
  // Mark valid LemmaScript annotations attached to non-function top-level declarations (const/type/interface/enum/class).
  for (const stmt of sf.statements) {
    if (ts.isVariableStatement(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isEnumDeclaration(stmt) || ts.isClassDeclaration(stmt)) {
      const lead = parsed.forNodeLeading(stmt)
      parsed.markRead(lead.filter((d) => d.kind === "skip" || d.kind === "type" || d.kind === "extern" || d.kind === "verify"))
    }
  }

  for (const extra of extraFiles) collectTypeDecls(ts, extra, env)
  collectTypeDecls(ts, sf, env)

  const consts: IrConst[] = []
  const constNames = new Set<string>()
  for (const stmt of sf.statements) {
    if (ts.isVariableStatement(stmt) && (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const init = unwrapExpr(ts, d.initializer)
        if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) continue
        if (ts.isNumericLiteral(init) || ts.isStringLiteral(init) || init.kind === ts.SyntaxKind.TrueKeyword || init.kind === ts.SyntaxKind.FalseKeyword) {
          const val: IrExpr = ts.isNumericLiteral(init)
            ? init.text.includes(".")
              ? { kind: "real", value: Number(init.text), raw: init.text }
              : { kind: "int", value: Number(init.text) }
            : ts.isStringLiteral(init)
              ? { kind: "string", value: init.text }
              : { kind: "bool", value: init.kind === ts.SyntaxKind.TrueKeyword }
          const t: IrType = ts.isNumericLiteral(init)
            ? { kind: "prim", name: init.text.includes(".") ? "real" : "int" }
            : ts.isStringLiteral(init)
              ? { kind: "prim", name: "string" }
              : { kind: "prim", name: "bool" }
          consts.push({ name: d.name.text, type: t, value: val, line: lineOf(sf, d) })
          constNames.add(d.name.text)
        }
      }
    }
  }

  const allEntries = [...extraFiles.flatMap((extra) => collectFnEntries(ts, extra, parseContracts(ts, extra))), ...collectFnEntries(ts, sf, parsed)]
  const throwingFns = collectThrowingFunctions(
    ts,
    allEntries.map((e) => ({ name: e.name, body: e.fn.body }))
  )
  const knownFns = new Set(allEntries.map((e) => e.name))
  const fnNameMap = new Map(allEntries.map((e) => [e.name, dafnySafeName(e.name)]))
  const fnReturnTypes = new Map(allEntries.map((e) => [dafnySafeName(e.name), lowerTypeNode(ts, e.fn.type, env, false)]))
  const functions: IrFunction[] = []

  for (const entry of collectFnEntries(ts, sf, parsed)) {
    const { name, fn, leadNode, directives } = entry
    const line = lineOf(sf, leadNode)
    const isSkip = directives.some((d) => d.kind === "skip")
    const externDir = directives.find((d) => d.kind === "extern")
    const contractDirs = directives.filter((d) => d.kind === "requires" || d.kind === "ensures" || d.kind === "decreases")
    const typeDirs = directives.filter((d) => d.kind === "type")
    parsed.markRead(directives.filter((d) => d.kind !== "assume"))

    const markBodyDirectivesRead = (): void => {
      if (fn.body === undefined) return
      const start = fn.body.getStart(sf)
      const end = fn.body.getEnd()
      parsed.markRead(
        parsed.directives.filter(
          (d) =>
            d.pos >= start &&
            d.pos < end &&
            (d.kind === "invariant" || d.kind === "decreases" || d.kind === "assert" || d.kind === "ghost" || d.kind === "type" || d.kind === "skip" || d.kind === "verify")
        )
      )
    }

    if (isSkip) {
      markBodyDirectivesRead()
      trustNotes.push({ name, reason: "Skipped via //@ skip directive.", line, filePath: sf.fileName, kind: "skip" })
      continue
    }
    const ioReason = hasAsyncModifier(ts, fn) ? "async function" : fn.body !== undefined ? detectMixedIo(ts, fn.body, throwingFns) : undefined
    if (externDir !== undefined) {
      markBodyDirectivesRead()
      trustNotes.push({ name, reason: externDir.reason ?? "marked //@ extern", line, filePath: sf.fileName, kind: "extern" })
      continue
    }
    if (ioReason !== undefined) {
      markBodyDirectivesRead()
      hasMixedIo = true
      trustNotes.push({ name, reason: `Mixed-IO extraction skipped "${name}" (${ioReason}).`, line, filePath: sf.fileName, kind: "mixed-io" })
      continue
    }

    const fnReal = (fn.body !== undefined && subtreeHasFloatLiteral(ts, fn.body)) || directives.some((d) => /\d+\.\d+/.test(d.expr))
    const localHints = new Map(env.typeHints)
    for (const td of typeDirs) {
      if (td.varName !== undefined && (td.typeName === "nat" || td.typeName === "int" || td.typeName === "real")) localHints.set(td.varName, td.typeName)
    }
    const explicitReal =
      typeDirs.some((td) => td.typeName === "real") ||
      env.typeHints.get("\\result") === "real" ||
      fn.parameters.some((p) => ts.isIdentifier(p.name) && env.typeHints.get(p.name.text) === "real")
    const destructuredMap = new Map<string, IrExpr>()
    const destructuredDecls: IrStmt[] = []
    const paramNameMap = new Map<string, string>()
    const rawParamNames = new Set<string>()
    const allocLocal = createLocalAllocator()
    const params: IrParam[] = fn.parameters.map((p) => {
      const rawName = ts.isIdentifier(p.name) ? p.name.text : tempGen()
      rawParamNames.add(rawName)
      const pName = allocLocal(rawName)
      if (pName !== rawName) {
        paramNameMap.set(rawName, pName)
        destructuredMap.set(rawName, { kind: "var", name: pName })
      }
      const hint = localHints.get(rawName)
      const baseType = lowerTypeNode(ts, p.type, env, hint === "real" || (hint === undefined && fnReal && p.type?.kind === ts.SyntaxKind.NumberKeyword))
      const finalType: IrType =
        hint === "nat" ? { kind: "prim", name: "nat" } : hint === "real" ? { kind: "prim", name: "real" } : hint === "int" ? { kind: "prim", name: "int" } : baseType
      if (ts.isObjectBindingPattern(p.name)) {
        for (const el of p.name.elements) {
          if (!ts.isIdentifier(el.name)) continue
          const prop = el.propertyName && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name.text
          const localEl = allocLocal(el.name.text)
          const access: IrExpr = { kind: "field", target: { kind: "var", name: pName }, field: prop }
          destructuredMap.set(el.name.text, access)
          destructuredDecls.push({ kind: "varDecl", name: localEl, init: access, mutable: false })
        }
      }
      return { name: pName, type: finalType }
    })
    const retHint = localHints.get("\\result")
    const returnType: IrType =
      retHint === "nat"
        ? { kind: "prim", name: "nat" }
        : retHint === "real"
          ? { kind: "prim", name: "real" }
          : retHint === "int"
            ? { kind: "prim", name: "int" }
            : lowerTypeNode(ts, fn.type, env, fnReal && !allReturnsAreIntMath(ts, fn.body))
    const varTypes = new Map(params.map((p) => [p.name, irTypeToClass(p.type)]))
    const irVarTypes = new Map(params.map((p) => [p.name, p.type]))
    const fnTrust: TrustBoundaryNote[] = []
    const exprCtx: ExprLowerCtx = {
      ts,
      filePath: sf.fileName,
      knownFns,
      fnNameMap,
      constNames,
      usePrelude: (h) => {
        preludeSet.add(h)
      },
      addTrustNote: (note) => {
        fnTrust.push(note)
        trustNotes.push(note)
      },
      lineOfPos: (pos) => lineOf(sf, pos),
      varTypes,
      irVarTypes,
      typeDecls: env.decls,
      typeEnv: env,
      enums: env.enums,
      fnReturnTypes,
      helperReturnTypes: new Map(),
      expectedType: returnType,
      registerHelper: (h) => {
        helperFunctions.push(h)
      },
      realMode: fnReal,
      freshTemp: tempGen,
      allocLocal,
      ...(paramNameMap.size > 0 ? { localNameMap: paramNameMap } : {}),
    }

    const substExpr = (e: IrExpr, dLine = line): IrExpr => rewriteContractExpr(substExprDeep(e, destructuredMap), exprCtx, dLine)
    const reqs = contractDirs.filter((d) => d.kind === "requires").map((d) => substExpr(parseContractExpr(d.expr, exprCtx), d.line))
    const ensDirs = contractDirs.filter((d) => d.kind === "ensures")
    const enss = ensDirs.map((d) => substExpr(parseContractExpr(d.expr, exprCtx), d.line))
    const ensuresText = ensDirs.map((d) => d.expr)
    const decs = contractDirs.filter((d) => d.kind === "decreases").map((d) => substExpr(parseContractExpr(d.expr, exprCtx), d.line))

    const bodyNode = fn.body
    if (bodyNode === undefined) continue
    const paramMutIssue = detectParamMutation(ts, rawParamNames, bodyNode)
    if (paramMutIssue !== undefined) {
      const note: TrustBoundaryNote = { name, reason: paramMutIssue, line, filePath: sf.fileName, kind: "aliasing-mutation" }
      fnTrust.push(note)
      trustNotes.push(note)
    }
    const aliasIssue = detectAliasedMutation(ts, bodyNode)
    if (aliasIssue !== undefined) {
      const note: TrustBoundaryNote = { name, reason: aliasIssue, line, filePath: sf.fileName, kind: "aliasing-mutation" }
      fnTrust.push(note)
      trustNotes.push(note)
    }
    const features = detectImperativeFeatures(ts, bodyNode, name)
    const isMethod =
      destructuredDecls.length > 0 ||
      features.hasLoop ||
      features.hasMutation ||
      features.hasTry ||
      (ts.isBlock(bodyNode) && bodyNode.statements.some((s) => !ts.isReturnStatement(s) && !ts.isIfStatement(s)))

    const rawBody: readonly IrStmt[] = ts.isBlock(bodyNode)
      ? lowerStmt(bodyNode, ts, parsed, exprCtx, tempGen, env, throwingFns)
      : [{ kind: "return", value: lowerTsExpr(bodyNode, exprCtx) }]
    const body: readonly IrStmt[] = destructuredDecls.length > 0 ? [...destructuredDecls, ...rawBody] : rawBody
    const bodyExpr: IrExpr | undefined = !isMethod ? extractPureBodyExpr(rawBody) : undefined

    const allBodyExprs = collectExprsFromStmts(rawBody)
    const nullMixIssue = detectNullUndefinedMix(ts, fn, reqs, enss, allBodyExprs)
    if (nullMixIssue !== undefined) {
      const note: TrustBoundaryNote = { name, reason: nullMixIssue, line, filePath: sf.fileName, kind: "unsupported-stmt" }
      fnTrust.push(note)
      trustNotes.push(note)
    }
    for (const fi of detectFloatIntSoundnessIssues(name, line, sf.fileName, varTypes, reqs, enss, allBodyExprs, rawBody)) {
      fnTrust.push(fi)
      trustNotes.push(fi)
    }

    functions.push({
      name,
      dafnyName: fnNameMap.get(name) ?? dafnySafeName(name),
      params,
      returnType,
      typeParams: (fn.typeParameters ?? []).map((tp) => tp.name.text),
      isMethod: isMethod || bodyExpr === undefined,
      isPure: fnTrust.length === 0,
      isExtern: false,
      isRecursive: features.isRecursive,
      requires: reqs,
      ensures: enss,
      ...(ensuresText.length > 0 ? { ensuresText } : {}),
      decreases: decs,
      body,
      ...(bodyExpr !== undefined ? { bodyExpr } : {}),
      line,
      filePath: sf.fileName,
      hasContracts: contractDirs.length > 0,
      ...(explicitReal ? { explicitReal: true } : {}),
      trustNotes: fnTrust,
      usesPrelude: preludeSet.size > 0,
    })
  }

  findings.push(...parsed.getUnreadFindings(sf.fileName))

  return {
    name: moduleNameFromPath(sf.fileName),
    filePath: sf.fileName,
    types: [...env.decls.values()],
    consts,
    functions,
    ...(helperFunctions.length > 0 ? { helperFunctions } : {}),
    trustNotes,
    findings,
    options,
    ...(backend !== undefined ? { backend } : {}),
    hasMixedIo,
    preludeHelpers: [...preludeSet],
  }
}

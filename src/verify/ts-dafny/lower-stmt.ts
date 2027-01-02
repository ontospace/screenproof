// Lowers TypeScript functions, statements, loops, and mixed-IO modules to Dafny IR.
import { mapAsync } from "../../lang/ts/async"
import { lineOf, type TsModule, type TsSourceFile } from "./../ast-utils"
import { extractPureReturn } from "./fp-control"
import { specializeLiteralFlatMaps, type FlatMapProjection } from "./literal-flat-map"
import type { ImportBindings } from "./cross-module"
import { simpleThrow } from "./abrupt-helpers"
import { createModuleContext } from "./module-context"
import { constantIntegerBounds } from "./module-constants"
import { observationSite, observationParam, bindObservation } from "./lower-observation"
import { extractPureBodyExpr } from "./lower-control"
import { lowerStmt } from "./lower-statement"
import { lowerTsExpr, parseContractExpr, type ExprLowerCtx } from "./lower-expr"
import { rewriteContractExpr } from "./lower-expr-guards"
import { inferExprType } from "./lower-expr-types"
import { recursiveTypeBoundaries } from "./lower-recursive-types"
import { collectLiteralUnionRequires, lowerObjectBindingInit, modelTypeRefinements, resolveRecordFieldType } from "./lower-stmt-decls"
import { collectExprsFromStmts, arrayElementReads, detectAliasedMutation, detectFloatIntSoundnessIssues, detectParamMutation, substExprDeep } from "./lower-soundness"
import { allReturnsAreIntMath, createLocalAllocator, detectImperativeFeatures, detectMixedIo, hasAsyncModifier, moduleNameFromPath } from "./lower-stmt-helpers"
import { acceptsUndefined, defaultParameter, inertDefaultBindings } from "./parameter-defaults"
import { isJavaScript, missingTypeReason, scalarResult, typeofGuards } from "./untyped-params"
import { allowUndefined, irTypeToClass, lowerTypeNode, resolveTypeAlias, subtreeHasFloatLiteral } from "./lower-types"
import { projectUtf16Value } from "./lower-utf16"
import { lowerReferenceCalls } from "./reference-call-graph"
import type { IrExpr, IrFunction, IrModule, IrParam, IrStmt, IrType, TrustBoundaryNote } from "./types"

import { numericDomain } from "./numeric-domain"
import { createUtf16IndexCertification } from "./utf16-integers"
import { exceptionalDomain, lowerCompletions } from "./exceptional-completions"

const utf16IndexReason = "The UTF-16 index or code operand can receive a Number outside the established safe-integer domain."

/** Lower a TypeScript `SourceFile` (plus optional imported helper files) into an `IrModule`. */
export const lowerTsModule = async (
  ts: TsModule,
  main: TsSourceFile,
  extraFiles: readonly TsSourceFile[] = [],
  bindings?: ImportBindings,
  slotValues = false,
  materializeSlots = false
): Promise<IrModule> => {
  const moduleContext = await createModuleContext(ts, main, extraFiles, bindings, slotValues, materializeSlots)
  const { env, intrinsics, consts, constTypes, constNames, fnReturnTypes, root } = moduleContext
  const constantBounds = constantIntegerBounds(consts)
  const stringIndexBindings = (bindings: Iterable<readonly [string, IrType]>, result: IrType): ReadonlySet<string> => {
    const names = new Set<string>()
    const add = (name: string, value: IrType): void => {
      const type = resolveTypeAlias(value, env.decls)
      if (type.kind === "prim" && type.name === "string") names.add(name)
    }
    for (const [name, value] of bindings) add(name, value)
    add("\\result", result)
    return names
  }
  const { findings, parsed: rootParsed } = root
  const trustNotes: TrustBoundaryNote[] = []
  const options: Record<string, string> = {}
  const preludeSet = new Set<string>()
  let backend: string | undefined
  let hasMixedIo = false
  let tempCounter = 0
  const tempGen = (prefix = "sp"): string => `${prefix}_${(tempCounter += 1)}`
  const helperFunctions: IrFunction[] = []
  const utf16StringBindings = new Map<string, ReadonlySet<string>>()

  for (const d of rootParsed.directives) {
    if (d.kind === "option") {
      const [k, v] = d.expr.split(/\s+/)
      if (k !== undefined) options[k] = v ?? "true"
      rootParsed.markRead([d])
    } else if (d.kind === "backend") {
      backend = d.expr.trim()
      rootParsed.markRead([d])
    } else if (d.kind === "extern" && d.expr.length > 0) {
      rootParsed.markRead([d])
    }
  }
  // Mark valid LemmaScript annotations attached to non-function top-level declarations (const/type/interface/enum/class).
  for (const stmt of main.statements) {
    if (ts.isVariableStatement(stmt) || ts.isTypeAliasDeclaration(stmt) || ts.isInterfaceDeclaration(stmt) || ts.isEnumDeclaration(stmt) || ts.isClassDeclaration(stmt)) {
      const lead = rootParsed.forNodeLeading(stmt)
      rootParsed.markRead(lead.filter((d) => d.kind === "skip" || d.kind === "extern" || d.kind === "verify"))
    }
  }

  const functions: IrFunction[] = []
  const inputRefinements = new Map<string, number>()
  const deferredCleanup = new Set<string>()
  const sourceFunctions = new Map<string, IrFunction>()
  const flatMaps = new WeakMap<IrExpr, FlatMapProjection>()
  const referenceContexts = new Map<string, ExprLowerCtx>()

  for (const { scope, entry, dafnyName } of moduleContext.work) {
    const { sf, parsed, annotations, knownFns, fnNameMap, throwingFns } = scope
    const ownsContract = sf === main
    const { name, fn, leadNode, directives } = entry
    const line = lineOf(sf, leadNode)
    const isSkip = directives.some((d) => d.kind === "skip")
    const externDir = directives.find((d) => d.kind === "extern")
    const contractDirs = directives.filter((d) => d.kind === "requires" || d.kind === "ensures" || d.kind === "decreases" || d.kind === "may-throw" || d.kind === "throws-iff")
    const typeDirs = directives.filter((d) => d.kind === "type")
    parsed.markRead([...contractDirs, ...directives.filter((d) => d.kind === "verify" || d.kind === "skip" || d.kind === "extern")])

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
      trustNotes.push({ name, dafnyName, reason: "Skipped via //@ skip directive.", line, filePath: sf.fileName, kind: "skip" })
      continue
    }
    const abruptOnly = scope.abrupt.has(fn)
    const ioReason = hasAsyncModifier(ts, fn)
      ? "async function"
      : !abruptOnly && fn.body !== undefined
        ? await detectMixedIo(
            ts,
            fn.body,
            scope.unresolvedThrows,
            intrinsics.resolve,
            contractDirs.some((d) => d.kind === "throws-iff") ? (e) => simpleThrow(ts, e, intrinsics) : undefined
          )
        : undefined
    if (externDir !== undefined) {
      markBodyDirectivesRead()
      trustNotes.push({ name, dafnyName, reason: externDir.reason ?? "marked //@ extern", line, filePath: sf.fileName, kind: "extern" })
      continue
    }
    if (ioReason !== undefined) {
      if (
        ownsContract &&
        (contractDirs.length > 0 ||
          directives.some((d) => d.kind === "verify") ||
          (fn.body && parsed.forStatementInline(fn.body).some((d) => d.kind === "assert" || d.kind === "invariant")))
      ) {
        findings.push({
          ruleId: "ts/contract-error",
          severity: "inconclusive",
          line,
          column: 1,
          functionName: name,
          filePath: sf.fileName,
          message: "The proof requires a model for " + ioReason + " in " + name + ".",
        })
      }
      markBodyDirectivesRead()
      hasMixedIo = true
      trustNotes.push({ name, dafnyName, reason: `Mixed-IO extraction skipped "${name}" (${ioReason}).`, line, filePath: sf.fileName, kind: "mixed-io" })
      continue
    }

    const fnReal = (fn.body !== undefined && subtreeHasFloatLiteral(ts, fn.body)) || directives.some((d) => /\d+\.\d+/.test(d.expr))
    const explicitReal = typeDirs.some((td) => td.varName !== undefined && td.expr.slice(td.varName.length).trim() === "real")
    const destructuredMap = new Map<string, IrExpr>()
    const destructuredDecls: IrStmt[] = []
    const paramNameMap = new Map<string, string>()
    const rawParamNames = new Set<string>()
    const allocLocal = createLocalAllocator()
    const destructuredSpecs: { readonly paramName: string; readonly paramType: IrType; readonly pattern: import("../../lang/ts").ObjectBindingPattern }[] = []
    const observation = contractDirs.length && contractDirs.every((d) => d.kind === "ensures") ? observationSite(ts, fn) : undefined
    const guards = await typeofGuards(
      ts,
      sf,
      contractDirs.filter((d) => d.kind === "requires")
    )
    const untypedInput = async (p: import("../../lang/ts").ParameterDeclaration, rawName: string): Promise<IrType> => {
      const guarded = guards.typeOf(rawName, fnReal)
      return guarded.kind === "unknown" ? await moduleContext.parameterType(p, fnReal) : guarded
    }
    const params: IrParam[] = await mapAsync(fn.parameters, async (p) => {
      const rawName = ts.isIdentifier(p.name) ? p.name.text : tempGen()
      rawParamNames.add(rawName)
      const pName = allocLocal(rawName)
      if (pName !== rawName) {
        paramNameMap.set(rawName, pName)
        destructuredMap.set(rawName, { kind: "var", name: pName })
      }
      const baseType = p.type
        ? await lowerTypeNode(ts, p.type, env, fnReal && p.type.kind === ts.SyntaxKind.NumberKeyword)
        : !p.initializer && isJavaScript(sf)
          ? await untypedInput(p, rawName)
          : defaultParameter(ts, p)
      const finalType = await observationParam(ts, p, resolveTypeAlias(await annotations.parameter(p, rawName, baseType, typeDirs), env.decls, true), observation, env)
      if (ts.isObjectBindingPattern(p.name)) {
        destructuredSpecs.push({ paramName: pName, paramType: finalType, pattern: p.name })
      }
      return { name: pName, type: acceptsUndefined(p) ? allowUndefined(finalType, env.decls) : finalType }
    })
    const checkedReturn = await moduleContext.returnType(fn, fnReal && !allReturnsAreIntMath(ts, fn.body))
    const inputTypes = new Map(params.map((p, i) => [ts.isIdentifier(fn.parameters[i]!.name) ? fn.parameters[i]!.name.getText(sf) : p.name, p.type] as const))
    const inferredReturn = checkedReturn.kind === "unknown" && !fn.type && isJavaScript(sf) ? scalarResult(ts, fn, inputTypes, fnReal) : checkedReturn
    const returnType = resolveTypeAlias(await annotations.result(fn, inferredReturn, typeDirs), env.decls, true)
    const varTypes = new Map(params.map((p) => [p.name, irTypeToClass(p.type)]))
    const irVarTypes = new Map(params.map((p) => [p.name, p.type]))
    const fnTrust: TrustBoundaryNote[] = []
    const unresolvedParameter = (p: import("../../lang/ts").ParameterDeclaration): boolean => {
      if (p.initializer || p.dotDotDotToken) return true
      if (ts.isIdentifier(p.name)) return false
      if (!ts.isObjectBindingPattern(p.name)) return true
      return p.name.elements.some((el) => el.dotDotDotToken || !ts.isIdentifier(el.name!) || (el.propertyName && !ts.isIdentifier(el.propertyName)))
    }
    if (moduleContext.functionMayRebind(fn)) {
      const note: TrustBoundaryNote = {
        name,
        dafnyName,
        line,
        filePath: sf.fileName,
        kind: "unlowerable-call",
        reason: `A write can replace the implementation bound to "${name}".`,
      }
      fnTrust.push(note)
      trustNotes.push(note)
    }
    const referenceMutationSites = new Set<number>()
    const implicitReads = new Set<IrType>()
    const exprCtx: ExprLowerCtx = {
      ...(observation?.bound ? { observation } : {}),
      contractOwner: { name, dafnyName, line },
      readArraySlot: (type) => implicitReads.add(type),
      ts,
      filePath: sf.fileName,
      knownFns,
      fnNameMap,
      constNames,
      constTypes,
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
      fnReturnTypes,
      helperReturnTypes: new Map(),
      flatMaps,
      expectedType: returnType,
      resultType: returnType,
      variableTypeHint: annotations.variable,
      resolveValue: moduleContext.resolveValue,
      resolveContractValue: async (key, member) => await moduleContext.resolveContractValue(fn, key, member),
      resolveIntrinsic: intrinsics.resolve,
      resolveContractIntrinsic: async (name, member) => await intrinsics.resolveContract(fn, name, member),
      isIntrinsicAliasDeclaration: intrinsics.isAliasDeclaration,
      referenceMutationSites,
      isPureCall: (calleeName) => {
        const target = functions.find((f) => f.dafnyName === calleeName)
        return target !== undefined &&
          target.isPure &&
          !target.isExtern &&
          !target.isMethod &&
          !target.isRecursive &&
          target.trustNotes.length === 0 &&
          !target.requiresText?.length &&
          !target.hasReferenceModel &&
          !target.exceptional &&
          target.returnType.kind !== "unknown"
          ? { params: target.params, requires: target.requires }
          : undefined
      },
      registerHelper: (h, sourceBody) => {
        utf16StringBindings.set(
          h.dafnyName,
          stringIndexBindings(
            h.params.map(({ name, type }) => [name, type] as const),
            h.returnType
          )
        )
        sourceFunctions.set(h.dafnyName, sourceBody ? { ...h, bodyExpr: sourceBody } : h)
        helperFunctions.push(h)
      },
      realMode: fnReal,
      freshTemp: tempGen,
      allocLocal,
      ...(paramNameMap.size > 0 ? { localNameMap: paramNameMap } : {}),
    }

    for (const spec of destructuredSpecs) {
      for (const el of spec.pattern.elements) {
        if (!ts.isIdentifier(el.name!)) continue
        const prop = el.propertyName && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name!.text
        const localEl = allocLocal(el.name!.text)
        const rawAccess: IrExpr = { kind: "field", target: { kind: "var", name: spec.paramName }, field: prop }
        const fieldType = resolveRecordFieldType(spec.paramType, prop, env)
        const rawDefault = el.initializer !== undefined ? substExprDeep(await lowerTsExpr(el.initializer, exprCtx), destructuredMap) : undefined
        const { expr: access, type: resolvedType } = lowerObjectBindingInit(rawAccess, fieldType, rawDefault, exprCtx)
        if (localEl !== el.name!.text) paramNameMap.set(el.name!.text, localEl)
        destructuredMap.set(el.name!.text, access)
        destructuredDecls.push({ kind: "varDecl", name: localEl, init: access, mutable: false })
        if (resolvedType !== undefined && resolvedType.kind !== "unknown") {
          irVarTypes.set(localEl, resolvedType)
          varTypes.set(localEl, irTypeToClass(resolvedType))
        }
      }
    }
    const bodyExprCtx: ExprLowerCtx = paramNameMap.size > 0 ? { ...exprCtx, localNameMap: paramNameMap } : exprCtx
    const literalReqs = await collectLiteralUnionRequires(params, env, tempGen)
    inputRefinements.set(dafnyName, literalReqs.length)
    const substExpr = async (e: IrExpr): Promise<IrExpr> => await rewriteContractExpr(substExprDeep(e, destructuredMap), exprCtx)
    const reqDirs = guards.remaining((key) => inputTypes.get(key))
    const missingType = missingTypeReason(
      ts,
      sf,
      fn,
      name,
      params.map((p) => p.type),
      returnType
    )
    const reqs = [...literalReqs, ...(await mapAsync(reqDirs, async (d) => await substExpr(await parseContractExpr(d.expr, exprCtx))))]
    const ensDirs = contractDirs.filter((d) => d.kind === "ensures")
    const ensExprCtx: ExprLowerCtx =
      !rawParamNames.has("result") && !destructuredMap.has("result") && !constNames.has("result") && !knownFns.has("result") ? { ...exprCtx, allowBareResult: true } : exprCtx
    const enss = [...(await modelTypeRefinements({ kind: "result" }, returnType, env, tempGen))]
    const lowerEnsures = async (rewrite: (e: IrExpr) => IrExpr | Promise<IrExpr>) =>
      enss.push(...(await mapAsync(ensDirs, async (d) => await rewrite(await parseContractExpr(d.expr, ensExprCtx)))))
    if (!observation?.bound) await lowerEnsures(substExpr)
    const ensuresText = ensDirs.map((d) => d.expr)
    const decs = await mapAsync(
      contractDirs.filter((d) => d.kind === "decreases"),
      async (d) => await substExpr(await parseContractExpr(d.expr, exprCtx))
    )

    const bodyNode = fn.body
    if (bodyNode === undefined) {
      trustNotes.push({ name, dafnyName, reason: `No implementation is available for the call to "${name}".`, line, filePath: sf.fileName, kind: "unlowerable-call" })
      continue
    }
    const proofBody = parsed.forStatementInline(bodyNode).some((d) => d.kind === "assert" || d.kind === "invariant" || d.kind === "decreases" || d.kind === "ghost")
    const features = detectImperativeFeatures(ts, bodyNode, name)
    if (features.hasTry) deferredCleanup.add(dafnyName)
    const isMethod =
      proofBody ||
      destructuredDecls.length > 0 ||
      features.hasLoop ||
      features.hasMutation ||
      features.hasTry ||
      (ts.isBlock(bodyNode) && bodyNode.statements.some((s) => !ts.isReturnStatement(s) && !ts.isIfStatement(s)))

    const rawBody: readonly IrStmt[] = abruptOnly
      ? [{ kind: "return", value: { kind: "null", isUndefined: true } }]
      : ts.isBlock(bodyNode)
        ? await lowerStmt(bodyNode, ts, parsed, bodyExprCtx, tempGen, env, throwingFns, intrinsics.sourceBinding)
        : [{ kind: "return", value: projectUtf16Value(await lowerTsExpr(bodyNode, bodyExprCtx), returnType, bodyExprCtx) }]
    const body: readonly IrStmt[] = destructuredDecls.length > 0 ? [...destructuredDecls, ...rawBody] : rawBody
    if (observation?.bound) await lowerEnsures(bindObservation(bodyExprCtx, body, substExpr))
    const bodyExpr: IrExpr | undefined = !isMethod ? extractPureBodyExpr(rawBody) : undefined

    utf16StringBindings.set(dafnyName, stringIndexBindings(irVarTypes, returnType))

    const paramMutIssue = detectParamMutation(ts, rawParamNames, bodyNode, referenceMutationSites)
    if (paramMutIssue !== undefined) {
      const note: TrustBoundaryNote = { name, reason: paramMutIssue, line, filePath: sf.fileName, kind: "aliasing-mutation" }
      fnTrust.push(note)
      trustNotes.push(note)
    }
    const aliasIssue = detectAliasedMutation(ts, bodyNode, referenceMutationSites)
    if (aliasIssue !== undefined) {
      const note: TrustBoundaryNote = { name, reason: aliasIssue, line, filePath: sf.fileName, kind: "aliasing-mutation" }
      fnTrust.push(note)
      trustNotes.push(note)
    }
    const exceptionDirs = contractDirs.filter((d) => d.kind === "may-throw" || d.kind === "throws-iff")
    const exceptional = exceptionDirs.length
      ? exceptionalDomain(exceptionDirs, params, ensuresText, enss, await substExpr(await parseContractExpr(exceptionDirs[0]!.expr, exprCtx)), consts)
      : undefined
    const allBodyExprs = [...collectExprsFromStmts(rawBody), ...(exceptional ? [exceptional.allowed] : [])]
    const resolvedBody = bodyExpr ?? extractPureReturn(body)
    const typeOf = (e: IrExpr): IrType => resolveTypeAlias(inferExprType(e, exprCtx), exprCtx.typeDecls)
    const reads = [...arrayElementReads([...reqs, ...enss, ...decs, ...allBodyExprs], typeOf), ...implicitReads]
    if (reads.length && !slotValues) {
      exprCtx.addTrustNote({
        name,
        dafnyName,
        line,
        filePath: sf.fileName,
        kind: "float-semantics",
        check: "array-presence",
        reason: "An array read requires slot presence and JavaScript absence semantics.",
      })
    }
    const domain = numericDomain(exprCtx, [...reqs, ...enss, ...allBodyExprs])
    if (domain === "mixed") {
      exprCtx.addTrustNote({
        name,
        line,
        filePath: sf.fileName,
        kind: "mixed-numeric",
        reason: "A proof over mixed BigInt and Number operands requires separate numeric domains.",
      })
    }
    if (domain === "number")
      for (const fi of detectFloatIntSoundnessIssues(name, line, sf.fileName, varTypes, constantBounds, reqs, enss, allBodyExprs, rawBody, resolvedBody, typeOf)) {
        fnTrust.push(fi)
        trustNotes.push(fi)
      }

    if (exceptionDirs.length && !exceptional)
      exprCtx.addTrustNote({
        kind: "unsupported-stmt",
        name,
        dafnyName,
        line,
        filePath: sf.fileName,
        reason: exceptionDirs.some((d) => d.kind === "throws-iff")
          ? "Use one throws-iff clause with a pure input predicate and at least one postcondition."
          : "A may-throw clause needs one input-only predicate and one ensures implication with a pure input guard.",
      })
    const semantics: IrFunction = {
      ...(abruptOnly ? { abruptOnly: true as const } : {}),
      ...(exceptional ? { exceptional } : {}),
      ...(reads.length ? { arrayElementReads: reads } : {}),
      name,
      dafnyName,
      params,
      returnType,
      typeParams: (fn.typeParameters ?? []).map((tp) => tp.name.text),
      ...(domain === "bigint" ? { bigintArithmetic: true } : {}),
      isMethod: isMethod || bodyExpr === undefined,
      isPure: fnTrust.length === 0,
      isExtern: false,
      isRecursive: features.isRecursive,
      requires: reqs,
      ...(reqDirs.length > 0 ? { requiresText: reqDirs.map((d) => d.expr) } : {}),
      ensures: enss,
      ...(ensuresText.length > 0 ? { ensuresText } : {}),
      decreases: decs,
      body,
      ...(bodyExpr !== undefined ? { bodyExpr } : {}),
      line,
      filePath: sf.fileName,
      hasContracts: ownsContract && (contractDirs.length > 0 || proofBody || directives.some((d) => d.kind === "verify")),
      ...(explicitReal ? { explicitReal: true } : {}),
      ...(missingType ? { missingType } : {}),
      ...(!observation?.bound && (await inertDefaultBindings(ts, fn, params, moduleContext.resolveValue, consts)) ? { inertDefaultBindings: true as const } : {}),
      ...(observation?.bound || fn.parameters.some(unresolvedParameter) ? { unresolvedCallParameters: true } : {}),
      trustNotes: fnTrust,
      usesPrelude: preludeSet.size > 0,
    }
    sourceFunctions.set(dafnyName, semantics)
    referenceContexts.set(dafnyName, exprCtx)
    functions.push(specializeLiteralFlatMaps(semantics, flatMaps))
  }

  findings.push(...rootParsed.getUnreadFindings(main.fileName))
  const certifyIndexInputs = createUtf16IndexCertification(sourceFunctions, utf16StringBindings)
  const withIndexCertification = (fn: IrFunction): IrFunction => {
    const uncertifiedUtf16Inputs = certifyIndexInputs(fn)
    if (uncertifiedUtf16Inputs.size === 0) return fn
    const { name, dafnyName, line, filePath } = fn
    const note: TrustBoundaryNote = { name, dafnyName, line, filePath, kind: "utf16-index", reason: utf16IndexReason }
    trustNotes.push(note)
    const checked = { ...fn, uncertifiedUtf16Inputs, isPure: false, trustNotes: [...fn.trustNotes, note] }
    sourceFunctions.set(dafnyName, { ...sourceFunctions.get(dafnyName)!, uncertifiedUtf16Inputs, isPure: false, trustNotes: checked.trustNotes })
    return checked
  }
  const indexedFunctions = functions.map(withIndexCertification)
  const indexedHelpers = helperFunctions.map(withIndexCertification)
  const completions = await lowerCompletions(indexedFunctions, indexedHelpers, preludeSet, trustNotes, deferredCleanup)
  const referenceFunctions = await lowerReferenceCalls(completions, referenceContexts, trustNotes, inputRefinements, indexedHelpers)
  const recursiveNotes = recursiveTypeBoundaries(referenceFunctions, env)
  trustNotes.push(...recursiveNotes.values())
  const loweredFunctions = referenceFunctions.map((fn) => {
    const note = recursiveNotes.get(fn.dafnyName)
    return note === undefined ? fn : { ...fn, isPure: false, trustNotes: [...fn.trustNotes, note] }
  })

  return {
    name: moduleNameFromPath(main.fileName),
    filePath: main.fileName,
    types: [...env.decls.values()],
    consts,
    sourceFunctions,
    functions: loweredFunctions,
    ...(indexedHelpers.length > 0 ? { helperFunctions: indexedHelpers } : {}),
    trustNotes,
    findings,
    options,
    ...(backend !== undefined ? { backend } : {}),
    hasMixedIo,
    preludeHelpers: [...preludeSet],
  }
}

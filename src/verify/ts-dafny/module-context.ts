import { forEachChildAsync, mapAsync } from "../../lang/ts/async"
import { JS_VALUE_SYMBOLS } from "./js-value-model"
import { abruptHelper, simpleThrow } from "./abrupt-helpers"
import { unwrapExpr, type TsModule, type TsNode, type TsSourceFile } from "../ast-utils"
import { isExportTarget } from "./commonjs-exports"
import { parseContracts } from "./contracts"
import type { ImportBindings } from "./cross-module"
import { fpPredicate, fpUnary } from "./fp-numeric"
import { createIntrinsicResolver } from "./intrinsic-bindings"
import { allowUndefined } from "./lower-type-aliases"
import { collectFnEntries, type FnNode } from "./lower-stmt-decls"
import { collectThrowingFunctions, createLocalAllocator, dafnySafeName } from "./lower-stmt-helpers"
import { toDafnyIdent } from "./lower-type-shapes"
import { createTypeEnv, lowerTypeNode, registerTypeDecls, resolveTypeDecls, typeReferenceSource, typeReferenceScope, type EnumMemberInfo } from "./lower-types"
import { findConstInit } from "./lower-type-query"
import { lowerConstants } from "./module-constants"
import { mutableEnumObjects } from "./module-enum-reads"
import { externalTypeModels } from "./module-external-types"
import { declarationKey, type EnumMemberSite } from "./module-symbols"
import { acceptsUndefined } from "./parameter-defaults"
import { PRELUDE_SNIPPETS } from "./prelude-snippets"
import { configureTypeAnnotations } from "./type-annotations"
import type { ContractFinding, IrConst, IrType } from "./types"

export type ModuleValue =
  | {
      readonly kind: "function"
      readonly name: string
      readonly parameters: readonly IrType[]
      readonly optional?: readonly boolean[]
      readonly typeParameters?: readonly string[]
      readonly returnType?: IrType
    }
  | { readonly kind: "constant"; readonly name: string }
  | { readonly kind: "enum-member"; readonly member: EnumMemberInfo }
  | { readonly kind: "unresolved-enum"; readonly property: string; readonly reason: string }

// Source declarations and built-in operations share the emitted namespace.
const internalSymbols = [
  ...JS_VALUE_SYMBOLS,
  ...Object.keys(PRELUDE_SNIPPETS),
  ...Object.keys(fpPredicate),
  ...Object.keys(fpUnary),
  "JsSameValue",
  "JsNullishCoalesce",
  "SeqToSet",
  "Some",
  "None",
  "Null",
  "Ok",
  "Err",
  "SpUtf16NaN",
  "SpUtf16Int",
  "StrCodePoint",
  "StrUpperMapping",
  "StrLowerMapping",
  "StrIsCased",
  "StrIsCaseIgnorable",
  "StrFollowedByCased",
  "StrToLowerAt",
  ...Array.from({ length: 10 }, (_, i) => `SpSpacing${i + 1}`),
]

const bindingNode = (ts: TsModule, fn: FnNode): TsNode => {
  if (ts.isFunctionDeclaration(fn)) return fn
  let n: TsNode = fn
  while (n.parent && !ts.isVariableDeclaration(n) && !ts.isSourceFile(n)) n = n.parent
  return n
}

/** Build lexical scopes before lowering. The worklist initially contains the
 * entry module only. A resolved call schedules its implementation, including
 * its pre/postconditions, at most once, even on cyclic import graphs. */
export const createModuleContext = async (
  ts: TsModule,
  main: TsSourceFile,
  extra: readonly TsSourceFile[],
  bindings?: ImportBindings,
  slotValues = false,
  materializeSlots = false
) => {
  const env = createTypeEnv()
  env.slotValues = slotValues
  env.materializeSlots = materializeSlots
  const intrinsics = createIntrinsicResolver(ts, main, extra, bindings)
  const { symbols } = intrinsics
  env.resolveBrand = symbols.declaredBrand
  env.opaqueBigInt = symbols.opaqueBigInt
  const sources = [main, ...extra]
  const fresh = createLocalAllocator()
  for (const name of new Set(internalSymbols)) fresh(name)
  const types = new Map<string, string>()
  const allocatedTypes = new Set<string>()
  env.declarationName = (node, raw) => {
    const existing = types.get(declarationKey(node))
    if (existing !== undefined) return existing
    const name = fresh(toDafnyIdent(raw))
    types.set(declarationKey(node), name)
    allocatedTypes.add(name)
    return name
  }
  const sourceByPath = new Map<string, TsSourceFile>(sources.map((s) => [s.fileName, s]))
  env.resolveConstInit = (sf, name) => {
    const edges = bindings?.get(sf.fileName)
    if (!edges) return undefined
    for (const stmt of sf.statements) {
      if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) continue
      const named = stmt.importClause?.namedBindings
      if (!named || !ts.isNamedImports(named)) continue
      const hit = named.elements.find((el) => el.name.text === name)
      if (!hit) continue
      const targetPath = edges.get(stmt.moduleSpecifier.text)
      const targetSf = targetPath ? sourceByPath.get(targetPath) : undefined
      if (!targetSf) return undefined
      const expr = findConstInit(ts, targetSf, (hit.propertyName ?? hit.name).text)
      return expr ? { sf: targetSf, expr } : undefined
    }
    return undefined
  }
  for (const sf of sources) await registerTypeDecls(ts, sf, env)
  env.resolveName = async (node, raw) => {
    const sf = typeReferenceSource(node, env)
    const site = await symbols.typeDeclaration(sf, raw, typeReferenceScope(node, env))
    const resolved = site && types.get(site)
    if (resolved) return resolved
    // An unbound name must never resolve to an unrelated imported declaration.
    if (allocatedTypes.has(toDafnyIdent(raw))) return "spUnbound_" + toDafnyIdent(raw)
    return undefined
  }
  const scopes = await mapAsync(sources, async (sf, index) => {
    const parsed = parseContracts(ts, sf)
    const findings: ContractFinding[] = [...parsed.findings]
    const annotations = await configureTypeAnnotations(ts, sf, parsed, env, findings)
    const entries = collectFnEntries(ts, sf, parsed)
    const throwingFns = await collectThrowingFunctions(
      ts,
      entries.map((e) => ({ name: e.name, body: e.fn.body })),
      intrinsics.resolve
    )
    const prefix = index === 0 ? "" : "spImport" + index + "_"
    const fnNameMap = new Map(entries.map((e) => [e.name, fresh(prefix + e.name)]))
    const knownFns = new Set(fnNameMap.keys())
    return { sf, parsed, findings, annotations, entries, throwingFns, unresolvedThrows: throwingFns, abrupt: new Set<FnNode>(), fnNameMap, knownFns, prefix }
  })
  env.resolveExternalType = await externalTypeModels(sources, bindings, symbols, env)
  // Inherit `//@ declare-type` shapes from directly imported modules when this file has no local declaration.
  for (const scope of scopes) {
    const direct = new Set(bindings?.get(scope.sf.fileName)?.values() ?? [])
    const existing = env.annotationNames?.get(scope.sf)
    if (!existing || direct.size === 0) continue
    const merged = new Map(existing)
    let changed = false
    for (const dep of scopes) {
      if (dep.sf === scope.sf || !direct.has(dep.sf.fileName)) continue
      for (const [raw, dafnyName] of env.annotationNames?.get(dep.sf) ?? []) {
        if (merged.has(raw) || (await symbols.typeDeclaration(scope.sf, raw)) !== undefined) continue
        merged.set(raw, dafnyName)
        changed = true
      }
    }
    if (changed) env.annotationNames?.set(scope.sf, merged)
  }
  const functionBindings = new Set(scopes.flatMap(({ entries }) => entries.map(({ fn }) => declarationKey(bindingNode(ts, fn)))))
  for (const sf of sources) for (const stmt of sf.statements) if (ts.isClassDeclaration(stmt)) functionBindings.add(declarationKey(stmt))
  const writtenFunctions = new Set<string>()
  const markWrite = async (target: import("../../lang/ts").Expression): Promise<void> => {
    const e = unwrapExpr(ts, target)
    if (isExportTarget(ts, e)) return
    if (ts.isIdentifier(e) || ts.isPropertyAccessExpression(e) || ts.isElementAccessExpression(e)) {
      await intrinsics.recordGlobalWrite(e)
      const site = await symbols.expression(e)
      if (site && functionBindings.has(site)) writtenFunctions.add(site)
    } else if (ts.isArrayLiteralExpression(e)) {
      for (const element of e.elements) await markWrite(ts.isSpreadElement(element) ? element.expression : element)
    } else if (ts.isObjectLiteralExpression(e)) {
      for (const field of e.properties) {
        if (ts.isPropertyAssignment(field)) await markWrite(field.initializer)
        else if (ts.isShorthandPropertyAssignment(field)) await markWrite(field.name)
        else if (ts.isSpreadAssignment(field)) await markWrite(field.expression)
      }
    } else if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      await markWrite(e.left)
    }
  }
  const visitWrites = async (node: TsNode): Promise<void> => {
    if (ts.isBinaryExpression(node) && node.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && node.operatorToken.kind <= ts.SyntaxKind.LastAssignment)
      await markWrite(node.left)
    if (
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
    )
      await markWrite(node.operand)
    if ((ts.isForInStatement(node) || ts.isForOfStatement(node)) && !ts.isVariableDeclarationList(node.initializer)) await markWrite(node.initializer)
    await forEachChildAsync(node, visitWrites)
  }
  for (const source of sources) await visitWrites(source)
  const abrupt = abruptHelper(ts, sources, intrinsics, writtenFunctions)
  for (const scope of scopes) {
    if (!scope.throwingFns.size) continue
    for (const { fn, directives } of scope.entries) {
      if (directives.length || !fn.body || !(await abrupt(fn))) continue
      const { body } = fn
      if (!scope.parsed.directives.some((d) => d.pos >= body.getStart() && d.pos < body.getEnd())) scope.abrupt.add(fn)
    }
    // A try/finally still needs to know about every possible throw. The
    // mixed-I/O exclusion alone can defer pure terminal throws to lowering.
    const pending = scope.entries
      .filter((e) => !scope.abrupt.has(e.fn))
      .map(({ name, fn, directives }) => {
        const exact = directives.some((d) => d.kind === "throws-iff") && !directives.some((d) => d.kind === "skip" || d.kind === "extern")
        return { name, body: fn.body, ...(exact ? { lowerThrow: (operand: import("../../lang/ts").Expression) => simpleThrow(ts, operand, intrinsics) } : {}) }
      })
    if (scope.abrupt.size || pending.some((e) => e.lowerThrow)) scope.unresolvedThrows = await collectThrowingFunctions(ts, pending, intrinsics.resolve)
  }
  await resolveTypeDecls(env)
  const mutableEnums = env.enums.size > 0 ? await mutableEnumObjects(ts, sources, symbols.enumObject) : new Set<string>()
  for (const scope of scopes) await scope.annotations.validate()
  const returnType = async (fn: FnNode, real: boolean) => (fn.type ? await lowerTypeNode(ts, fn.type, env, real) : await symbols.returnType(fn, real))
  const fnReturnTypes = new Map<string, IrType>()
  const consts: IrConst[] = []
  const values = new Map<string, () => Promise<ModuleValue>>()
  type Scope = (typeof scopes)[number]
  type Task = { scope: Scope; entry: Scope["entries"][number]; dafnyName: string }
  const work: Task[] = []
  const scheduled = new Set<FnNode>()
  const sourceNames = new Set<string>()
  const declaredConstants = new Set<string>()
  const reserve = (node: TsNode): void => {
    if (ts.isIdentifier(node)) sourceNames.add(dafnySafeName(node.text))
    ts.forEachChild(node, reserve)
  }
  for (const source of sources) reserve(source)
  let constIndex = 0
  const constName = (): string => {
    let name: string
    do {
      name = fresh(`spConst_${++constIndex}`)
    } while (sourceNames.has(name))
    return name
  }
  const schedule = async (task: Task) => {
    const { fn } = task.entry
    if (scheduled.has(fn)) return
    scheduled.add(fn)
    fnReturnTypes.set(task.dafnyName, await returnType(fn, false))
    work.push(task)
  }
  for (const scope of scopes) {
    const { sf, entries, fnNameMap } = scope
    const constants = new Map((await lowerConstants(ts, sf, scope.annotations.variable, symbols.expression, intrinsics.resolve, env)).map((c) => [c.name, c]))
    for (const stmt of sf.statements) {
      if (!ts.isVariableStatement(stmt) || !(stmt.declarationList.flags & ts.NodeFlags.Const)) continue
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name)) continue
        const c = constants.get(decl.name.text)
        if (!c) continue
        // A module binding must retain its value when a helper is expanded
        // inside a frame whose local source name is the same.
        const name = constName()
        if (sf === main) declaredConstants.add(c.name)
        consts.push({ ...c, name })
        values.set(declarationKey(decl), async () => ({ kind: "constant", name }))
      }
    }
    for (const entry of entries) {
      const fn = entry.fn
      const dafnyName = fnNameMap.get(entry.name)!
      const task = { scope, entry, dafnyName }
      if (sf === main) await schedule(task)
      const key = declarationKey(bindingNode(ts, fn))
      let cached: ModuleValue | undefined
      values.set(key, async () => {
        await schedule(task)
        return (cached ??= {
          kind: "function",
          name: dafnyName,
          parameters: await mapAsync(fn.parameters, async (p) => {
            const type = await lowerTypeNode(ts, p.type, env)
            return acceptsUndefined(p) ? allowUndefined(type, env.decls) : type
          }),
          ...(fn.parameters.some(acceptsUndefined) ? { optional: fn.parameters.map(acceptsUndefined) } : {}),
          ...(fn.typeParameters?.length ? { typeParameters: fn.typeParameters.map((p) => p.name.text), returnType: await returnType(fn, false) } : {}),
        })
      })
    }
  }
  const lookup = async (site: string | undefined) => (site === undefined ? undefined : await values.get(site)?.())
  const enumValue = (site: EnumMemberSite | undefined): ModuleValue | undefined => {
    if (!site) return undefined
    const name = types.get(site.declaration)
    const member = name && env.enums.get(name)?.get(site.member)
    if (!member) return { kind: "unresolved-enum", property: site.member, reason: "The enum member has no fixed runtime value in the source model." }
    if (mutableEnums.has(site.declaration)) return { kind: "unresolved-enum", property: site.member, reason: "The enum object can escape or have a member changed." }
    return { kind: "enum-member", member }
  }
  return {
    env,
    intrinsics,
    work,
    consts,
    fnReturnTypes,
    returnType,
    parameterType: symbols.parameterType,
    root: scopes[0]!,
    constTypes: new Map(consts.map((c) => [c.name, c.type])),
    constNames: new Set([...declaredConstants, ...consts.map((c) => c.name)]),
    functionMayRebind: (fn: FnNode) => writtenFunctions.has(declarationKey(bindingNode(ts, fn))),
    resolveValue: async (node: import("../../lang/ts").Expression) => enumValue(await symbols.enumMember(node)) ?? (await lookup(await symbols.expression(node))),
    resolveContractValue: async (fn: FnNode, name: string, member?: string) =>
      (member ? enumValue(await symbols.enumContract(fn, name, member)) : undefined) ?? (await lookup(await symbols.contract(fn, name, member))),
  }
}

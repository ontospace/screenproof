// Module-level metadata collection, cross-file exports, and guard-helper analysis for proto-clobber.
import {
  extractObjectArrayNumericProps,
  extractZodEnumSchemaProps,
  getInterfaceSafeElemProps,
  getSafeTuplePositions,
  hasGltfDocumentImport,
  isSafeEnumDecl,
  isSafeKeyTypeNode,
  isSafeNumericArrayLiteral,
} from "./dom-globals"
import { DANGEROUS_KEYS, collectAllExcludedKeysFromCond, extractStringSetValues, isNumericTypeNode, isSafeArrayOrMapType } from "./guards"
import {
  extractRegexExecCaptureSafeProto,
  getInterfaceNumericProps,
  getInterfaceSafeProps,
  isAssignmentOp,
  recordFnAssignment,
  unwrapExpr,
  type GuardHelperInfo,
  type WalkEnv,
} from "./local-scope"
import { isSafeContainerElemType, isSafeContainerInit, isSafeStringLiteralInit, isSymbolExpr, isSymbolTypeNode, unwrapSingleTypeRefName } from "./safe-types"
import { collectClassSafeProps, findEnclosingClassNode } from "./target-analysis"

export interface ExportedProtoMeta {
  readonly safeKeys: Set<string>
  readonly constSets: Map<string, Set<string>>
  readonly safeTupleArrays: Map<string, ReadonlySet<number>>
  readonly numericArrays: Set<string>
  readonly objectArrayNumericProps: Map<string, Set<string>>
  readonly numericFns: Set<string>
  readonly safeContainerFns: Set<string>
  readonly safePrefixFns: Set<string>
  readonly guardHelpers: Map<string, GuardHelperInfo>
  readonly classSafeProps: Map<string, Set<string>>
  readonly classNumericFns: Map<string, Set<string>>
}

export interface ModuleMeta {
  readonly moduleConstSets: Map<string, Set<string>>
  readonly moduleNumericArrays: Set<string>
  readonly moduleObjectArrayNumericProps: Map<string, Set<string>>
  readonly moduleSafeTupleArrays: Map<string, ReadonlySet<number>>
  readonly moduleNumericFns: Set<string>
  readonly moduleSafeContainerFns: Set<string>
  readonly moduleSafePrefixFns: Set<string>
  readonly moduleConstSafeKeys: Set<string>
  readonly moduleGuardHelpers: Map<string, GuardHelperInfo>
  readonly gltfDocImported: boolean
  readonly typeSafeProps: Map<string, Set<string>>
  readonly typeSafeElemProps: Map<string, Set<string>>
  readonly typeNumericProps: Map<string, Set<string>>
  readonly safeContainerTypes: Set<string>
  readonly moduleSafeKeyTypes: Set<string>
  readonly zodSafeProps: Set<string>
  readonly classSafeProps: Set<string>
  readonly classSafePropsByClass: Map<import("../../lang/ts").Node, Set<string>>
  readonly classSafeElemProps: Set<string>
  readonly classNumericProps: Set<string>
  readonly classPropTypes: Map<string, string>
  readonly assignmentsByFn: Map<import("../../lang/ts").Node, { readonly pos: number; readonly name: string }[]>
}

const resolveRelImportPath = (fromPath: string, spec: string): string | undefined => {
  if (!spec.startsWith(".")) return undefined
  const baseParts = fromPath.replaceAll("\\", "/").split("/")
  baseParts.pop()
  for (const part of spec.replace(/\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/, "").split("/")) {
    if (part === "" || part === ".") continue
    if (part === "..") baseParts.pop()
    else baseParts.push(part)
  }
  return baseParts.join("/")
}

const isSafePrefixConcatReturn = (ts: typeof import("../../lang/ts"), raw: import("../../lang/ts").Expression, paramName: string): boolean => {
  const e = unwrapExpr(ts, raw)
  if (ts.isTemplateExpression(e)) {
    const hasSep = e.head.text.includes("_") || e.templateSpans.some((s) => s.literal.text.includes("_"))
    return hasSep && e.templateSpans.some((s) => ts.isIdentifier(s.expression) && s.expression.text === paramName)
  }
  const terms: import("../../lang/ts").Expression[] = []
  const flat = (x: import("../../lang/ts").Expression): void => {
    const i = unwrapExpr(ts, x)
    if (ts.isBinaryExpression(i) && i.operatorToken.kind === ts.SyntaxKind.PlusToken) {
      flat(i.left)
      flat(i.right)
    } else terms.push(i)
  }
  flat(e)
  return terms.length >= 2 && terms.some((t) => ts.isStringLiteral(t) && t.text.includes("_")) && terms.some((t) => ts.isIdentifier(t) && t.text === paramName)
}

const isSafePrefixConcatFn = (ts: typeof import("../../lang/ts"), fn: import("../../lang/ts").FunctionLikeDeclarationBase): boolean => {
  const p0 = fn.parameters[0]
  if (p0 === undefined || !ts.isIdentifier(p0.name) || fn.body === undefined) return false
  const pName = p0.name.text
  if (!ts.isBlock(fn.body)) return isSafePrefixConcatReturn(ts, fn.body, pName)
  const rets = fn.body.statements.filter(ts.isReturnStatement)
  return rets.length > 0 && rets.every((r) => r.expression !== undefined && isSafePrefixConcatReturn(ts, r.expression, pName))
}

const isSafeReturnUnionType = (ts: typeof import("../../lang/ts"), t: import("../../lang/ts").TypeNode | undefined): boolean => {
  if (t === undefined) return false
  const parts = ts.isUnionTypeNode(t) ? t.types : [t]
  const lits = parts.filter((p) => p.kind !== ts.SyntaxKind.UndefinedKeyword && p.kind !== ts.SyntaxKind.NullKeyword)
  return (
    lits.length > 0 && lits.every((p) => ts.isLiteralTypeNode(p) && ts.isStringLiteral(p.literal) && !DANGEROUS_KEYS.includes(p.literal.text as (typeof DANGEROUS_KEYS)[number]))
  )
}

const analyzeGuardHelperFn = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  fn: import("../../lang/ts").FunctionLikeDeclarationBase,
  constSets: ReadonlyMap<string, ReadonlySet<string>>
): GuardHelperInfo | undefined => {
  if (fn.body === undefined || !ts.isBlock(fn.body)) return undefined
  const excl = new Map<string, Set<string>>()
  const mergeExcl = (key: string, vals: ReadonlySet<string>): void => {
    const cur = excl.get(key) ?? new Set<string>()
    for (const v of vals) cur.add(v)
    excl.set(key, cur)
  }
  const safeFields: string[] = []
  let sawReturnObj = false
  for (const stmt of fn.body.statements) {
    if (ts.isVariableStatement(stmt)) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const gs = extractRegexExecCaptureSafeProto(ts, d.initializer)
        for (const g of gs) mergeExcl(`${d.name.text}[${g}]`, new Set(["__proto__"]))
        const init = unwrapExpr(ts, d.initializer)
        if (ts.isNonNullExpression(d.initializer) || ts.isElementAccessExpression(init)) {
          const ex = excl.get(init.getText(sf)) ?? excl.get(init.getText(sf).replace(/!$/, ""))
          if (ex !== undefined) mergeExcl(d.name.text, ex)
        }
      }
    } else if (ts.isIfStatement(stmt)) {
      const t = stmt.thenStatement
      const terminates = ts.isReturnStatement(t) || (ts.isBlock(t) && t.statements.some((s) => ts.isReturnStatement(s)))
      if (terminates) {
        const found = collectAllExcludedKeysFromCond(ts, sf, stmt.expression, true, constSets)
        if (found !== undefined) for (const [k, vals] of found) mergeExcl(k, vals)
      }
    } else if (ts.isReturnStatement(stmt) && stmt.expression !== undefined) {
      const ret = unwrapExpr(ts, stmt.expression)
      const obj = ts.isBinaryExpression(ret) && ret.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ? unwrapExpr(ts, ret.right) : ret
      if (ts.isObjectLiteralExpression(obj)) {
        sawReturnObj = true
        for (const p of obj.properties) {
          const fname = ts.isShorthandPropertyAssignment(p) ? p.name.text : ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) ? p.name.text : undefined
          const keyExpr = ts.isShorthandPropertyAssignment(p) ? p.name.text : ts.isPropertyAssignment(p) ? p.initializer.getText(sf) : undefined
          if (fname !== undefined && keyExpr !== undefined) {
            const set = excl.get(keyExpr)
            if (set !== undefined && DANGEROUS_KEYS.every((dk) => set.has(dk))) safeFields.push(fname)
          }
        }
      }
    }
  }
  const guardedParamIndices: number[] = []
  fn.parameters.forEach((p, i) => {
    if (!ts.isIdentifier(p.name)) return
    const set = excl.get(p.name.text)
    if (set !== undefined && DANGEROUS_KEYS.every((dk) => set.has(dk))) guardedParamIndices.push(i)
  })
  const returnSafeKey = isSafeReturnUnionType(ts, fn.type)
  if (!returnSafeKey && guardedParamIndices.length === 0 && !(sawReturnObj && safeFields.length > 0)) return undefined
  return { returnSafeKey, guardedParamIndices, safeReturnFields: safeFields }
}

/** Collect exported safe keys, const sets, tuple arrays, numeric arrays, and guard helpers from a source file. */
export const collectExportedProtoMeta = (ts: typeof import("../../lang/ts"), sf: import("../../lang/ts").SourceFile): ExportedProtoMeta => {
  const safeKeys = new Set<string>()
  const constSets = new Map<string, Set<string>>()
  const safeTupleArrays = new Map<string, ReadonlySet<number>>()
  const numericArrays = new Set<string>()
  const objectArrayNumericProps = new Map<string, Set<string>>()
  const numericFns = new Set<string>()
  const safeContainerFns = new Set<string>()
  const safePrefixFns = new Set<string>()
  const guardHelpers = new Map<string, GuardHelperInfo>()
  const classSafeProps = new Map<string, Set<string>>()
  const classNumericFns = new Map<string, Set<string>>()
  for (const stmt of sf.statements) {
    const hasExport = ts.canHaveModifiers(stmt) && (ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false)
    if (!hasExport) continue
    if (ts.isClassDeclaration(stmt) && stmt.name !== undefined) {
      const safeP = collectClassSafeProps(ts, sf, stmt, new Set(), true)
      const numM = new Set<string>()
      for (const m of stmt.members) {
        if (ts.isMethodDeclaration(m) && ts.isIdentifier(m.name) && isNumericTypeNode(ts, m.type)) numM.add(m.name.text)
      }
      if (safeP.size > 0) classSafeProps.set(stmt.name.text, safeP)
      if (numM.size > 0) classNumericFns.set(stmt.name.text, numM)
    } else if (ts.isVariableStatement(stmt) && (stmt.declarationList.flags & ts.NodeFlags.Const) !== 0) {
      for (const d of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || d.initializer === undefined) continue
        const n = d.name.text
        if (isSymbolTypeNode(ts, d.type) || isSymbolExpr(ts, d.initializer) || isSafeStringLiteralInit(ts, d.initializer)) safeKeys.add(n)
        const set = extractStringSetValues(ts, d.initializer)
        if (set.size > 0) constSets.set(n, set)
        const tupPos = getSafeTuplePositions(ts, d.initializer)
        if (tupPos.size > 0) safeTupleArrays.set(n, tupPos)
        if (isSafeNumericArrayLiteral(ts, d.initializer)) numericArrays.add(n)
        const objNum = extractObjectArrayNumericProps(ts, sf, d.type, d.initializer)
        if (objNum.size > 0) objectArrayNumericProps.set(n, objNum)
        if (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)) {
          if (isNumericTypeNode(ts, d.initializer.type)) numericFns.add(n)
          if (isSafeArrayOrMapType(ts, d.initializer.type)) safeContainerFns.add(n)
          if (isSafePrefixConcatFn(ts, d.initializer)) safePrefixFns.add(n)
          const info = analyzeGuardHelperFn(ts, sf, d.initializer, constSets)
          if (info !== undefined) guardHelpers.set(n, info)
        }
      }
    } else if (ts.isFunctionDeclaration(stmt) && stmt.name !== undefined) {
      if (isNumericTypeNode(ts, stmt.type)) numericFns.add(stmt.name.text)
      if (isSafeArrayOrMapType(ts, stmt.type)) safeContainerFns.add(stmt.name.text)
      if (isSafePrefixConcatFn(ts, stmt)) safePrefixFns.add(stmt.name.text)
      const info = analyzeGuardHelperFn(ts, sf, stmt, constSets)
      if (info !== undefined) guardHelpers.set(stmt.name.text, info)
    }
  }
  return {
    safeKeys,
    constSets,
    safeTupleArrays,
    numericArrays,
    objectArrayNumericProps,
    numericFns,
    safeContainerFns,
    safePrefixFns,
    guardHelpers,
    classSafeProps,
    classNumericFns,
  }
}

const seedImports = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  filePath: string,
  exportsByBase: ReadonlyMap<string, ExportedProtoMeta>,
  target: ModuleMeta
): void => {
  for (const stmt of sf.statements) {
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) continue
    const base = resolveRelImportPath(filePath, stmt.moduleSpecifier.text)
    if (base === undefined) continue
    const meta = exportsByBase.get(base) ?? exportsByBase.get(`${base}/index`)
    const nb = stmt.importClause?.namedBindings
    if (meta === undefined || nb === undefined || !ts.isNamedImports(nb)) continue
    for (const el of nb.elements) {
      const expName = (el.propertyName ?? el.name).text
      const localName = el.name.text
      if (meta.safeKeys.has(expName)) target.moduleConstSafeKeys.add(localName)
      const set = meta.constSets.get(expName)
      if (set !== undefined) target.moduleConstSets.set(localName, new Set(set))
      const tup = meta.safeTupleArrays.get(expName)
      if (tup !== undefined) target.moduleSafeTupleArrays.set(localName, tup)
      if (meta.numericArrays.has(expName)) target.moduleNumericArrays.add(localName)
      const objNum = meta.objectArrayNumericProps.get(expName)
      if (objNum !== undefined) target.moduleObjectArrayNumericProps.set(localName, new Set(objNum))
      if (meta.numericFns.has(expName)) target.moduleNumericFns.add(localName)
      if (meta.safeContainerFns.has(expName)) target.moduleSafeContainerFns.add(localName)
      if (meta.safePrefixFns.has(expName)) target.moduleSafePrefixFns.add(localName)
      const csp = meta.classSafeProps.get(expName)
      if (csp !== undefined) target.typeSafeProps.set(localName, new Set(csp))
      const cnf = meta.classNumericFns.get(expName)
      if (cnf !== undefined) for (const mn of cnf) target.moduleNumericFns.add(mn)
      const helper = meta.guardHelpers.get(expName)
      if (helper !== undefined) target.moduleGuardHelpers.set(localName, helper)
    }
  }
}

export const collectNegatedGuardIds = (ts: typeof import("../../lang/ts"), expr: import("../../lang/ts").Expression, out: string[] = []): string[] => {
  const e = unwrapExpr(ts, expr)
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
    collectNegatedGuardIds(ts, e.left, out)
    collectNegatedGuardIds(ts, e.right, out)
  } else if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
    const op = unwrapExpr(ts, e.operand)
    if (ts.isIdentifier(op)) out.push(op.text)
  }
  return out
}

export const extractGuardHelperKeys = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  vname: string,
  init: import("../../lang/ts").Expression,
  helpers: ReadonlyMap<string, GuardHelperInfo>
): string[] | undefined => {
  const call = unwrapExpr(ts, init)
  if (!ts.isCallExpression(call)) return undefined
  const cname = ts.isIdentifier(call.expression) ? call.expression.text : ts.isPropertyAccessExpression(call.expression) ? call.expression.name.text : undefined
  const h = cname !== undefined ? helpers.get(cname) : undefined
  if (h === undefined) return undefined
  const keys: string[] = []
  if (h.returnSafeKey) keys.push(vname)
  for (const idx of h.guardedParamIndices) if (call.arguments[idx] !== undefined) keys.push(call.arguments[idx]!.getText(sf))
  for (const f of h.safeReturnFields) keys.push(`${vname}.${f}`)
  return keys.length > 0 ? keys : undefined
}

export const isMemberInTypeMap = (
  ts: typeof import("../../lang/ts"),
  expr: import("../../lang/ts").Expression,
  varTypes: ReadonlyMap<string, string>,
  typeProps: ReadonlyMap<string, Set<string>>
): boolean => {
  const inner = unwrapExpr(ts, expr)
  if (!ts.isPropertyAccessExpression(inner) || !ts.isIdentifier(inner.expression)) return false
  const typeName = varTypes.get(inner.expression.text)
  return typeName !== undefined && typeProps.get(typeName)?.has(inner.name.text) === true
}

export const isSafeContainerExpr = (
  ts: typeof import("../../lang/ts"),
  expr: import("../../lang/ts").Expression,
  safeContainers: ReadonlySet<string>,
  varTypes: ReadonlyMap<string, string>,
  typeSafeProps: ReadonlyMap<string, Set<string>>,
  refArrayVars?: ReadonlySet<string>
): boolean => {
  const inner = unwrapExpr(ts, expr)
  if (ts.isIdentifier(inner)) return safeContainers.has(inner.text)
  if (
    refArrayVars !== undefined &&
    ts.isPropertyAccessExpression(inner) &&
    inner.name.text === "current" &&
    ts.isIdentifier(inner.expression) &&
    refArrayVars.has(inner.expression.text)
  )
    return true
  return isMemberInTypeMap(ts, inner, varTypes, typeSafeProps)
}

/** Return true if `rawExpr` is a safe container initializer, member, call returning a safe container, or 2D safe-container element access. */
export const isSafeContainerExprFull = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  rawExpr: import("../../lang/ts").Expression,
  env: WalkEnv,
  meta: ModuleMeta
): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (isSafeContainerInit(ts, sf, expr)) return true
  if (ts.isPropertyAccessExpression(expr) && expr.expression.kind === ts.SyntaxKind.ThisKeyword) {
    if (meta.classSafeProps.has(expr.name.text)) return true
    const cls = findEnclosingClassNode(ts, expr)
    if (cls !== undefined && meta.classSafePropsByClass.get(cls)?.has(expr.name.text) === true) return true
  }
  if (isSafeContainerExpr(ts, expr, env.safeContainers, env.varTypes, meta.typeSafeProps, env.refArrayVars)) return true
  if (ts.isCallExpression(expr)) {
    const cname = ts.isIdentifier(expr.expression) ? expr.expression.text : ts.isPropertyAccessExpression(expr.expression) ? expr.expression.name.text : undefined
    if (cname !== undefined && env.safeContainerFns.has(cname)) return true
  }
  if (ts.isElementAccessExpression(expr)) {
    const base = unwrapExpr(ts, expr.expression)
    if (ts.isPropertyAccessExpression(base) && base.expression.kind === ts.SyntaxKind.ThisKeyword && meta.classSafeElemProps.has(base.name.text)) return true
    if (isMemberInTypeMap(ts, base, env.varTypes, meta.typeSafeElemProps)) return true
  }
  return false
}

/** Infer a named type for `const b = this.active` or `const c = new ModelBatch(...)`. */
export const inferAssignedTypeName = (ts: typeof import("../../lang/ts"), rawExpr: import("../../lang/ts").Expression, meta: ModuleMeta): string | undefined => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isPropertyAccessExpression(expr) && expr.expression.kind === ts.SyntaxKind.ThisKeyword) return meta.classPropTypes.get(expr.name.text)
  if (ts.isNewExpression(expr) && ts.isIdentifier(expr.expression)) return expr.expression.text
  return undefined
}

/** Return true if `expr` reads a numeric member property (`this.row`, `b.col`). */
export const isNumericMemberExpr = (ts: typeof import("../../lang/ts"), rawExpr: import("../../lang/ts").Expression, env: WalkEnv, meta: ModuleMeta): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (ts.isPropertyAccessExpression(expr) && expr.expression.kind === ts.SyntaxKind.ThisKeyword && meta.classNumericProps.has(expr.name.text)) return true
  return isMemberInTypeMap(ts, expr, env.varTypes, meta.typeNumericProps)
}

/** Collect module-level type properties, safe containers, constant sets, enums, symbols, guard helpers, and per-function assignments. */
export const collectModuleMeta = (
  ts: typeof import("../../lang/ts"),
  sf: import("../../lang/ts").SourceFile,
  filePath = "",
  exportsByBase: ReadonlyMap<string, ExportedProtoMeta> = new Map()
): ModuleMeta => {
  const meta: ModuleMeta = {
    moduleConstSets: new Map(),
    moduleNumericArrays: new Set(),
    moduleObjectArrayNumericProps: new Map(),
    moduleSafeTupleArrays: new Map(),
    moduleNumericFns: new Set(),
    moduleSafeContainerFns: new Set(),
    moduleSafePrefixFns: new Set(),
    moduleConstSafeKeys: new Set(),
    moduleGuardHelpers: new Map(),
    gltfDocImported: hasGltfDocumentImport(ts, sf),
    typeSafeProps: new Map(),
    typeSafeElemProps: new Map(),
    typeNumericProps: new Map(),
    safeContainerTypes: new Set(),
    moduleSafeKeyTypes: new Set(),
    zodSafeProps: new Set(),
    classSafeProps: new Set(),
    classSafePropsByClass: new Map(),
    classSafeElemProps: new Set(),
    classNumericProps: new Set(),
    classPropTypes: new Map(),
    assignmentsByFn: new Map(),
  }
  if (filePath.length > 0 && exportsByBase.size > 0) seedImports(ts, sf, filePath, exportsByBase, meta)

  const classNodes: import("../../lang/ts").ClassLikeDeclaration[] = []
  const visit = (node: import("../../lang/ts").Node, fnScope: import("../../lang/ts").Node): void => {
    const atTop = fnScope === sf
    if (ts.isClassDeclaration(node) || ts.isClassExpression(node)) {
      classNodes.push(node)
      for (const m of node.members) {
        if (ts.isMethodDeclaration(m) && ts.isIdentifier(m.name)) {
          if (isNumericTypeNode(ts, m.type)) meta.moduleNumericFns.add(m.name.text)
          if (isSafeArrayOrMapType(ts, m.type, meta.safeContainerTypes)) meta.moduleSafeContainerFns.add(m.name.text)
          const info = analyzeGuardHelperFn(ts, sf, m, meta.moduleConstSets)
          if (info !== undefined) meta.moduleGuardHelpers.set(m.name.text, info)
        }
        if (ts.isGetAccessorDeclaration(m) && ts.isIdentifier(m.name)) {
          const ref = unwrapSingleTypeRefName(ts, m.type)
          if (ref !== undefined) meta.classPropTypes.set(m.name.text, ref)
        }
        if (!ts.isPropertyDeclaration(m) || !ts.isIdentifier(m.name)) continue
        if (isSafeContainerElemType(ts, m.type, meta.safeContainerTypes)) meta.classSafeElemProps.add(m.name.text)
        if (isNumericTypeNode(ts, m.type)) meta.classNumericProps.add(m.name.text)
        const propRef = unwrapSingleTypeRefName(ts, m.type)
        if (propRef !== undefined) meta.classPropTypes.set(m.name.text, propRef)
      }
    } else if (ts.isInterfaceDeclaration(node)) {
      const props = getInterfaceSafeProps(ts, sf, node.members, meta.safeContainerTypes)
      if (props.size > 0) meta.typeSafeProps.set(node.name.text, props)
      const elems = getInterfaceSafeElemProps(ts, sf, node.members, meta.safeContainerTypes)
      if (elems.size > 0) meta.typeSafeElemProps.set(node.name.text, elems)
      const numProps = getInterfaceNumericProps(ts, sf, node.members)
      if (numProps.size > 0) meta.typeNumericProps.set(node.name.text, numProps)
    } else if (ts.isTypeAliasDeclaration(node)) {
      if (ts.isTypeLiteralNode(node.type)) {
        const props = getInterfaceSafeProps(ts, sf, node.type.members, meta.safeContainerTypes)
        if (props.size > 0) meta.typeSafeProps.set(node.name.text, props)
        const elems = getInterfaceSafeElemProps(ts, sf, node.type.members, meta.safeContainerTypes)
        if (elems.size > 0) meta.typeSafeElemProps.set(node.name.text, elems)
        const numProps = getInterfaceNumericProps(ts, sf, node.type.members)
        if (numProps.size > 0) meta.typeNumericProps.set(node.name.text, numProps)
      } else if (isSafeArrayOrMapType(ts, node.type, meta.safeContainerTypes)) meta.safeContainerTypes.add(node.name.text)
      else if (isSafeKeyTypeNode(ts, node.type, meta.moduleSafeKeyTypes, meta.moduleConstSets)) meta.moduleSafeKeyTypes.add(node.name.text)
    } else if (ts.isEnumDeclaration(node) && isSafeEnumDecl(ts, node)) {
      meta.moduleSafeKeyTypes.add(node.name.text)
    } else if (atTop && ts.isFunctionDeclaration(node) && node.name) {
      if (isNumericTypeNode(ts, node.type)) meta.moduleNumericFns.add(node.name.text)
      if (isSafeArrayOrMapType(ts, node.type, meta.safeContainerTypes)) meta.moduleSafeContainerFns.add(node.name.text)
      if (isSafePrefixConcatFn(ts, node)) meta.moduleSafePrefixFns.add(node.name.text)
      const info = analyzeGuardHelperFn(ts, sf, node, meta.moduleConstSets)
      if (info !== undefined) meta.moduleGuardHelpers.set(node.name.text, info)
    } else if (atTop && ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
      const isConst = ts.isVariableDeclarationList(node.parent) && (node.parent.flags & ts.NodeFlags.Const) !== 0
      if (isConst && (isSymbolTypeNode(ts, node.type) || isSymbolExpr(ts, node.initializer) || isSafeStringLiteralInit(ts, node.initializer)))
        meta.moduleConstSafeKeys.add(node.name.text)
      const set = extractStringSetValues(ts, node.initializer)
      if (set.size > 0) meta.moduleConstSets.set(node.name.text, set)
      if (isSafeNumericArrayLiteral(ts, node.initializer)) meta.moduleNumericArrays.add(node.name.text)
      const objNum = extractObjectArrayNumericProps(ts, sf, node.type, node.initializer)
      if (objNum.size > 0) meta.moduleObjectArrayNumericProps.set(node.name.text, objNum)
      const tupPos = getSafeTuplePositions(ts, node.initializer)
      if (tupPos.size > 0) meta.moduleSafeTupleArrays.set(node.name.text, tupPos)
      extractZodEnumSchemaProps(ts, node.initializer, meta.moduleConstSets, meta.zodSafeProps)
      if (ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer)) {
        if (isNumericTypeNode(ts, node.initializer.type)) meta.moduleNumericFns.add(node.name.text)
        if (isSafeArrayOrMapType(ts, node.initializer.type, meta.safeContainerTypes)) meta.moduleSafeContainerFns.add(node.name.text)
        if (isSafePrefixConcatFn(ts, node.initializer)) meta.moduleSafePrefixFns.add(node.name.text)
        const info = analyzeGuardHelperFn(ts, sf, node.initializer, meta.moduleConstSets)
        if (info !== undefined) meta.moduleGuardHelpers.set(node.name.text, info)
      }
    } else if (ts.isBinaryExpression(node) && isAssignmentOp(ts, node.operatorToken.kind)) {
      if (ts.isIdentifier(node.left)) recordFnAssignment(meta.assignmentsByFn, fnScope, node.pos, node.left.text)
      else if (ts.isPropertyAccessExpression(node.left)) recordFnAssignment(meta.assignmentsByFn, fnScope, node.pos, node.left.getText(sf))
    }
    const nextFn = ts.isFunctionLike(node) ? node : fnScope
    ts.forEachChild(node, (c) => visit(c, nextFn))
  }
  visit(sf, sf)
  for (const cls of classNodes) {
    const safeP = collectClassSafeProps(ts, sf, cls, meta.safeContainerTypes, false)
    if (safeP.size > 0) meta.classSafePropsByClass.set(cls, safeP)
  }

  return meta
}

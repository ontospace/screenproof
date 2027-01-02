// Browser-safe TypeScript AST SDK for Screenproof rule and framework plugin authors.
import { isTypeOnlyImport } from "../lang/ts/compat"
import { getCachedAst, lineOf, loadTypeScript, parseSourceFile, unwrapExpr, type SharedAstCache, type TsModule } from "../verify/ast-utils"
import { lowerBodyToCfg, type CfgClassifier, type CfgLowering } from "../verify/symbolic-cfg"

export type { CfgClassifier, CfgLowering, SharedAstCache, TsModule }

export interface PluginAstImport {
  readonly specifier: string
  readonly isTypeOnly: boolean
  readonly defaultName?: string
  readonly namespaceName?: string
  readonly named: readonly { readonly imported: string; readonly local: string }[]
  readonly line: number
  readonly node: import("../lang/ts").ImportDeclaration
}

export interface PluginAstExport {
  readonly name: string
  readonly kind: "function" | "const" | "class" | "type" | "default" | "re-export" | "local" | "namespace" | "export-assignment"
  readonly line: number
  readonly node: import("../lang/ts").Node
}

export interface PluginAstCall {
  readonly callee: string
  readonly calleeName: string
  readonly receiver?: string
  readonly args: readonly import("../lang/ts").Expression[]
  readonly line: number
  readonly node: import("../lang/ts").CallExpression | import("../lang/ts").TaggedTemplateExpression
}

export interface PluginAstJsxElement {
  readonly tag: string
  readonly attributes: ReadonlyMap<string, import("../lang/ts").JsxAttribute>
  readonly allAttributes: readonly { readonly name: string; readonly attribute: import("../lang/ts").JsxAttribute }[]
  readonly hasSpread: boolean
  readonly line: number
  readonly node: import("../lang/ts").JsxOpeningElement | import("../lang/ts").JsxSelfClosingElement
}

export interface PluginAstFunction {
  readonly name?: string
  readonly kind: "declaration" | "arrow" | "expression" | "method"
  readonly isAsync: boolean
  readonly params: readonly import("../lang/ts").ParameterDeclaration[]
  readonly body?: import("../lang/ts").Block | import("../lang/ts").Expression
  readonly line: number
  readonly node:
    | import("../lang/ts").FunctionDeclaration
    | import("../lang/ts").ArrowFunction
    | import("../lang/ts").FunctionExpression
    | import("../lang/ts").MethodDeclaration
    | import("../lang/ts").GetAccessorDeclaration
    | import("../lang/ts").SetAccessorDeclaration
    | import("../lang/ts").ConstructorDeclaration
}

export interface PluginAstFile {
  readonly path: string
  readonly code: string
  readonly ts: TsModule
  readonly sourceFile: import("../lang/ts").SourceFile
  readonly imports: readonly PluginAstImport[]
  readonly exports: readonly PluginAstExport[]
  readonly lineOf: (node: import("../lang/ts").Node) => number
  readonly textOf: (node: import("../lang/ts").Node) => string
  readonly unwrap: (expr: import("../lang/ts").Expression) => import("../lang/ts").Expression
  readonly visit: (fn: (node: import("../lang/ts").Node) => void) => void
  readonly hasImportFrom: (pkgOrPrefix: string, opts?: { readonly includeTypeOnly?: boolean }) => boolean
  readonly findCalls: (matcher?: string | RegExp | ((call: PluginAstCall) => boolean)) => readonly PluginAstCall[]
  readonly findJsxElements: (tag?: string | RegExp) => readonly PluginAstJsxElement[]
  readonly findFunctions: () => readonly PluginAstFunction[]
  readonly lowerCfg: (body: import("../lang/ts").Block | import("../lang/ts").Expression | import("../lang/ts").Statement, classifier: CfgClassifier) => CfgLowering
}

export interface PluginAstOptions {
  readonly sourceFile?: import("../lang/ts").SourceFile
  readonly astCache?: SharedAstCache
  readonly ts?: TsModule
}

const hasModifier = (ts: TsModule, node: import("../lang/ts").Node, kind: import("../lang/ts").SyntaxKind): boolean => {
  if (!ts.canHaveModifiers(node)) return false
  const modifiers = ts.getModifiers(node)
  return modifiers !== undefined && modifiers.some((m) => m.kind === kind)
}

const toNonStatefulRegex = (re: RegExp): RegExp => (re.global || re.sticky ? new RegExp(re.source, re.flags.replace(/[gy]/g, "")) : re)

const matchesPkgOrPrefix = (specifier: string, pkgOrPrefix: string): boolean => {
  if (pkgOrPrefix.length === 0) return false
  if (specifier === pkgOrPrefix) return true
  const prefix = pkgOrPrefix.endsWith("/") ? pkgOrPrefix : `${pkgOrPrefix}/`
  return specifier.startsWith(prefix)
}

const formatCalleeText = (raw: string): string =>
  raw
    .replace(/\s*\r?\n\s*/g, " ")
    .replace(/\s*(\?\.|\.)\s*/g, "$1")
    .trim()

const normalizeOptionalChain = (text: string): string => text.replace(/\?\./g, ".")

const collectImports = (ts: TsModule, sf: import("../lang/ts").SourceFile): readonly PluginAstImport[] => {
  const out: PluginAstImport[] = []
  for (const stmt of sf.statements) {
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) continue
    const specifier = stmt.moduleSpecifier.text
    const clause = stmt.importClause
    const defaultName = clause?.name?.text
    const bindings = clause?.namedBindings
    const namespaceName = bindings !== undefined && ts.isNamespaceImport(bindings) ? bindings.name.text : undefined
    const named: { readonly imported: string; readonly local: string }[] = []
    let allNamedTypeOnly = false
    if (bindings !== undefined && ts.isNamedImports(bindings)) {
      allNamedTypeOnly = bindings.elements.length > 0 && bindings.elements.every((el) => el.isTypeOnly)
      for (const el of bindings.elements) {
        named.push({ imported: el.propertyName?.text ?? el.name.text, local: el.name.text })
      }
    }
    const isTypeOnly = isTypeOnlyImport(clause) === true || (clause !== undefined && defaultName === undefined && allNamedTypeOnly)
    out.push({
      specifier,
      isTypeOnly,
      ...(defaultName !== undefined ? { defaultName } : {}),
      ...(namespaceName !== undefined ? { namespaceName } : {}),
      named,
      line: lineOf(sf, stmt),
      node: stmt,
    })
  }
  return out
}

const pushBindingExports = (ts: TsModule, sf: import("../lang/ts").SourceFile, name: import("../lang/ts").BindingName, out: PluginAstExport[]): void => {
  if (ts.isIdentifier(name)) {
    out.push({ name: name.text, kind: "const", line: lineOf(sf, name), node: name })
    return
  }
  for (const el of name.elements) {
    if (ts.isOmittedExpression(el)) continue
    pushBindingExports(ts, sf, el.name!, out)
  }
}

const pushDeclarationExports = (ts: TsModule, sf: import("../lang/ts").SourceFile, stmt: import("../lang/ts").Statement, out: PluginAstExport[]): void => {
  const isDefault = hasModifier(ts, stmt, ts.SyntaxKind.DefaultKeyword)
  const line = lineOf(sf, stmt)
  if (ts.isFunctionDeclaration(stmt)) {
    out.push({ name: stmt.name?.text ?? "default", kind: isDefault ? "default" : "function", line, node: stmt })
  } else if (ts.isClassDeclaration(stmt)) {
    out.push({ name: stmt.name?.text ?? "default", kind: isDefault ? "default" : "class", line, node: stmt })
  } else if (ts.isVariableStatement(stmt)) {
    for (const decl of stmt.declarationList.declarations) {
      pushBindingExports(ts, sf, decl.name, out)
    }
  } else if (ts.isInterfaceDeclaration(stmt) || ts.isTypeAliasDeclaration(stmt)) {
    out.push({ name: stmt.name.text, kind: "type", line, node: stmt })
  } else if (ts.isEnumDeclaration(stmt)) {
    out.push({ name: stmt.name.text, kind: "const", line, node: stmt })
  } else if (ts.isModuleDeclaration(stmt)) {
    out.push({ name: stmt.name.getText(sf), kind: "namespace", line, node: stmt })
  }
}

const collectExports = (ts: TsModule, sf: import("../lang/ts").SourceFile): readonly PluginAstExport[] => {
  const out: PluginAstExport[] = []
  for (const stmt of sf.statements) {
    const line = lineOf(sf, stmt)
    if (ts.isExportAssignment(stmt)) {
      if (stmt.isExportEquals) out.push({ name: "export=", kind: "export-assignment", line, node: stmt })
      else out.push({ name: "default", kind: "default", line, node: stmt })
      continue
    }
    if (ts.isExportDeclaration(stmt)) {
      const clause = stmt.exportClause
      const exportKind: PluginAstExport["kind"] = stmt.moduleSpecifier !== undefined ? "re-export" : "local"
      if (clause === undefined) out.push({ name: "*", kind: "re-export", line, node: stmt })
      else if (ts.isNamespaceExport(clause)) out.push({ name: clause.name.text, kind: exportKind, line, node: stmt })
      else {
        for (const el of clause.elements) out.push({ name: el.name.text, kind: exportKind, line: lineOf(sf, el), node: el })
      }
      continue
    }
    if (hasModifier(ts, stmt, ts.SyntaxKind.ExportKeyword)) pushDeclarationExports(ts, sf, stmt, out)
  }
  return out
}

const buildCallEntry = (
  ts: TsModule,
  sf: import("../lang/ts").SourceFile,
  node: import("../lang/ts").CallExpression | import("../lang/ts").TaggedTemplateExpression
): PluginAstCall => {
  const rawExpr = ts.isCallExpression(node) ? node.expression : node.tag
  const args: readonly import("../lang/ts").Expression[] = ts.isCallExpression(node) ? node.arguments : [node.template]
  const expr = unwrapExpr(ts, rawExpr)
  const line = lineOf(sf, node)
  if (ts.isIdentifier(expr)) {
    return { callee: expr.text, calleeName: expr.text, args, line, node }
  }
  if (ts.isPropertyAccessExpression(expr)) {
    return {
      callee: formatCalleeText(expr.getText(sf)),
      calleeName: expr.name.text,
      receiver: formatCalleeText(expr.expression.getText(sf)),
      args,
      line,
      node,
    }
  }
  if (ts.isElementAccessExpression(expr)) {
    const argExpr = expr.argumentExpression
    const calleeName = ts.isStringLiteralLike(argExpr) ? argExpr.text : formatCalleeText(argExpr.getText(sf))
    return {
      callee: formatCalleeText(expr.getText(sf)),
      calleeName,
      receiver: formatCalleeText(expr.expression.getText(sf)),
      args,
      line,
      node,
    }
  }
  const callee = formatCalleeText(expr.getText(sf))
  return { callee, calleeName: callee, args, line, node }
}

const buildJsxEntry = (
  ts: TsModule,
  sf: import("../lang/ts").SourceFile,
  node: import("../lang/ts").JsxOpeningElement | import("../lang/ts").JsxSelfClosingElement
): PluginAstJsxElement => {
  const attributes = new Map<string, import("../lang/ts").JsxAttribute>()
  const allAttributes: { readonly name: string; readonly attribute: import("../lang/ts").JsxAttribute }[] = []
  let hasSpread = false
  for (const prop of node.attributes.properties) {
    if (ts.isJsxSpreadAttribute(prop)) hasSpread = true
    else if (ts.isJsxAttribute(prop)) {
      const name = prop.name.getText(sf)
      attributes.set(name, prop)
      allAttributes.push({ name, attribute: prop })
    }
  }
  return { tag: node.tagName.getText(sf), attributes, allAttributes, hasSpread, line: lineOf(sf, node), node }
}

const inferVarName = (ts: TsModule, sf: import("../lang/ts").SourceFile, node: import("../lang/ts").Node): string | undefined => {
  const parent = node.parent
  if (parent === undefined) return undefined
  if (ts.isVariableDeclaration(parent) && ts.isIdentifier(parent.name)) return parent.name.text
  if (ts.isPropertyAssignment(parent) || ts.isPropertyDeclaration(parent)) {
    return ts.isIdentifier(parent.name) ? parent.name.text : ts.isStringLiteralLike(parent.name) ? parent.name.text : parent.name.getText(sf)
  }
  return undefined
}

const buildFunctionEntry = (ts: TsModule, sf: import("../lang/ts").SourceFile, node: import("../lang/ts").Node): PluginAstFunction | undefined => {
  const isAsync = hasModifier(ts, node, ts.SyntaxKind.AsyncKeyword)
  if (ts.isFunctionDeclaration(node)) {
    const name = node.name?.text
    return {
      ...(name !== undefined ? { name } : {}),
      kind: "declaration",
      isAsync,
      params: node.parameters,
      ...(node.body !== undefined ? { body: node.body } : {}),
      line: lineOf(sf, node),
      node,
    }
  }
  if (ts.isArrowFunction(node)) {
    const name = inferVarName(ts, sf, node)
    return { ...(name !== undefined ? { name } : {}), kind: "arrow", isAsync, params: node.parameters, body: node.body, line: lineOf(sf, node), node }
  }
  if (ts.isFunctionExpression(node)) {
    const name = node.name?.text ?? inferVarName(ts, sf, node)
    return { ...(name !== undefined ? { name } : {}), kind: "expression", isAsync, params: node.parameters, body: node.body, line: lineOf(sf, node), node }
  }
  if (ts.isMethodDeclaration(node) || ts.isGetAccessorDeclaration(node) || ts.isSetAccessorDeclaration(node)) {
    return {
      name: node.name.getText(sf),
      kind: "method",
      isAsync,
      params: node.parameters,
      ...(node.body !== undefined ? { body: node.body } : {}),
      line: lineOf(sf, node),
      node,
    }
  }
  if (ts.isConstructorDeclaration(node)) {
    return {
      name: "constructor",
      kind: "method",
      isAsync: false,
      params: node.parameters,
      ...(node.body !== undefined ? { body: node.body } : {}),
      line: lineOf(sf, node),
      node,
    }
  }
  return undefined
}

const resolveSourceFile = async (
  ts: TsModule,
  filePath: string,
  code: string,
  sourceFile?: import("../lang/ts").SourceFile,
  astCache?: SharedAstCache
): Promise<import("../lang/ts").SourceFile> => {
  if (sourceFile !== undefined && sourceFile.text === code) return sourceFile
  return astCache !== undefined ? await getCachedAst(ts, astCache, filePath, code) : await parseSourceFile(ts, filePath, code)
}

/** Synchronously wrap a parsed TypeScript `SourceFile` with lazy, cached AST query helpers for plugins. */
export const createPluginAstSync = async (
  ts: TsModule,
  filePath: string,
  code: string,
  sourceFile?: import("../lang/ts").SourceFile,
  astCache?: SharedAstCache
): Promise<PluginAstFile> => {
  const sf = await resolveSourceFile(ts, filePath, code, sourceFile, astCache)
  let importsCache: readonly PluginAstImport[] | undefined
  let exportsCache: readonly PluginAstExport[] | undefined
  let callsCache: readonly PluginAstCall[] | undefined
  let jsxCache: readonly PluginAstJsxElement[] | undefined
  let funcsCache: readonly PluginAstFunction[] | undefined

  const visit = (fn: (node: import("../lang/ts").Node) => void): void => {
    const walk = (node: import("../lang/ts").Node): void => {
      fn(node)
      ts.forEachChild(node, walk)
    }
    walk(sf)
  }

  const getImports = (): readonly PluginAstImport[] => {
    if (importsCache === undefined) importsCache = collectImports(ts, sf)
    return importsCache
  }

  const getExports = (): readonly PluginAstExport[] => {
    if (exportsCache === undefined) exportsCache = collectExports(ts, sf)
    return exportsCache
  }

  const getCalls = (): readonly PluginAstCall[] => {
    if (callsCache === undefined) {
      const out: PluginAstCall[] = []
      visit((node) => {
        if (ts.isCallExpression(node) || ts.isTaggedTemplateExpression(node)) out.push(buildCallEntry(ts, sf, node))
      })
      callsCache = out
    }
    return callsCache
  }

  const getJsxElements = (): readonly PluginAstJsxElement[] => {
    if (jsxCache === undefined) {
      const out: PluginAstJsxElement[] = []
      visit((node) => {
        if (ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)) out.push(buildJsxEntry(ts, sf, node))
      })
      jsxCache = out
    }
    return jsxCache
  }

  return {
    path: filePath,
    code,
    ts,
    sourceFile: sf,
    get imports() {
      return getImports()
    },
    get exports() {
      return getExports()
    },
    lineOf: (node) => lineOf(sf, node),
    textOf: (node) => node.getText(sf),
    unwrap: (expr) => unwrapExpr(ts, expr),
    visit,
    hasImportFrom: (pkgOrPrefix, opts) => {
      const includeTypeOnly = opts?.includeTypeOnly ?? true
      return getImports().some((imp) => (includeTypeOnly || !imp.isTypeOnly) && matchesPkgOrPrefix(imp.specifier, pkgOrPrefix))
    },
    findCalls: (matcher) => {
      const all = getCalls()
      if (matcher === undefined) return all
      if (typeof matcher === "string") {
        const normalized = normalizeOptionalChain(matcher)
        return all.filter((c) => c.callee === matcher || c.calleeName === matcher || normalizeOptionalChain(c.callee) === normalized)
      }
      if (matcher instanceof RegExp) {
        const re = toNonStatefulRegex(matcher)
        return all.filter((c) => re.test(c.callee) || re.test(c.calleeName))
      }
      return all.filter(matcher)
    },
    findJsxElements: (tag) => {
      const all = getJsxElements()
      if (tag === undefined) return all
      if (typeof tag === "string") return all.filter((el) => el.tag === tag)
      const re = toNonStatefulRegex(tag)
      return all.filter((el) => re.test(el.tag))
    },
    findFunctions: () => {
      if (funcsCache === undefined) {
        const out: PluginAstFunction[] = []
        visit((node) => {
          const entry = buildFunctionEntry(ts, sf, node)
          if (entry !== undefined) out.push(entry)
        })
        funcsCache = out
      }
      return funcsCache
    },
    lowerCfg: (body, classifier) => lowerBodyToCfg(ts, sf, body, classifier),
  }
}

/** Asynchronously load `typescript` and parse `code` into a `PluginAstFile`. */
export const createPluginAst = async (filePath: string, code: string, opts: PluginAstOptions = {}): Promise<PluginAstFile> => {
  const ts = opts.ts ?? (await loadTypeScript())
  if (ts === undefined) throw new Error("TypeScript compiler is unavailable; cannot parse plugin AST.")
  return await createPluginAstSync(ts, filePath, code, opts.sourceFile, opts.astCache)
}

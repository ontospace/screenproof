import { isTypeOnlyImport } from "../../lang/ts/compat"
import type { CallExpression, ImportDeclaration, Node, SourceFile, Symbol } from "../../lang/ts"
import { resolveLocalTsImport, type TsModule } from "../ast-utils"
import type { Model } from "./model"
import { relativeSourcePath } from "./findings"

export const REACT_MODULES = new Set(["react", "react/jsx-runtime", "react/jsx-dev-runtime", "react-dom", "react-dom/client"])

export interface ImportBinding {
  readonly specifier: string
  readonly member: string
}

export const staticImportOf = (ts: TsModule, node: Node): { readonly specifier: string; readonly at: Node } | undefined => {
  if (ts.isImportDeclaration(node)) {
    // In verbatim TS an `import { type Name }` may still evaluate the module.
    // Keep that possible bare runtime edge, unlike a whole `import type` declaration.
    if (isTypeOnlyImport(node.importClause)) return undefined
    if (ts.isStringLiteral(node.moduleSpecifier)) return { specifier: node.moduleSpecifier.text, at: node.moduleSpecifier }
  }
  if (ts.isExportDeclaration(node) && !node.isTypeOnly && node.moduleSpecifier && ts.isStringLiteral(node.moduleSpecifier)) {
    return { specifier: node.moduleSpecifier.text, at: node.moduleSpecifier }
  }
  if (
    ts.isImportEqualsDeclaration(node) &&
    !node.isTypeOnly &&
    ts.isExternalModuleReference(node.moduleReference) &&
    node.moduleReference.expression &&
    ts.isStringLiteral(node.moduleReference.expression)
  ) {
    return { specifier: node.moduleReference.expression.text, at: node.moduleReference.expression }
  }
  return undefined
}

export const isRuntimeImport = (ts: TsModule, node: Node): node is CallExpression => ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword

export const importsOf = (ts: TsModule, source: SourceFile): readonly { readonly specifier: string; readonly at: Node }[] =>
  source.statements.flatMap((statement) => {
    const edge = staticImportOf(ts, statement)
    return edge ? [edge] : []
  })

export const localSource = (model: Model, from: SourceFile, specifier: string): SourceFile | undefined => {
  const target = resolveLocalTsImport(relativeSourcePath(from), specifier, model.files)
  return target ? model.program.getSourceFile(target) : undefined
}

export const importBinding = (ts: TsModule, declaration: Node | undefined): ImportBinding | undefined => {
  if (!declaration) return undefined
  if (ts.isImportEqualsDeclaration(declaration) && !declaration.isTypeOnly && ts.isExternalModuleReference(declaration.moduleReference)) {
    const expression = declaration.moduleReference.expression
    return expression && ts.isStringLiteral(expression) ? { specifier: expression.text, member: "*" } : undefined
  }
  let owner: ImportDeclaration | import("../../lang/ts").JSDocImportTag
  let member: string
  if (ts.isImportSpecifier(declaration) && !declaration.isTypeOnly && !isTypeOnlyImport(declaration.parent.parent)) {
    owner = declaration.parent.parent.parent
    member = (declaration.propertyName ?? declaration.name).text
  } else if (ts.isNamespaceImport(declaration) && !isTypeOnlyImport(declaration.parent)) {
    owner = declaration.parent.parent
    member = "*"
  } else if (ts.isImportClause(declaration) && !isTypeOnlyImport(declaration)) {
    owner = declaration.parent
    member = "default"
  } else return undefined
  return ts.isImportDeclaration(owner) && ts.isStringLiteral(owner.moduleSpecifier) ? { specifier: owner.moduleSpecifier.text, member } : undefined
}

export const exportSymbols = async (model: Model, source: SourceFile): Promise<readonly Symbol[]> => {
  const symbol = await model.program.checker.getSymbolAtLocation(source)
  return symbol ? await model.program.checker.getExportsOfModule(symbol) : []
}

export const reactBinding = (specifier: string, member: string): string | undefined => {
  if (!REACT_MODULES.has(specifier)) return undefined
  const root = specifier.startsWith("react-dom") ? "react-dom" : specifier === "react" ? "react" : "jsx-runtime"
  return member === "*" || member === "default" ? root : `${root}.${member}`
}

const CALLEE_NAMES = new Set(["createElement", "jsx", "jsxs", "jsxDEV"])
const AUDITED_PROPS = new Set(["href", "src", "action", "formAction", "dangerouslySetInnerHTML", "onClick", "onDoubleClick", "onPress"])

export const hasFactorySeed = (ts: TsModule, source: SourceFile): boolean =>
  source.statements.some((stmt) => {
    const module = staticImportOf(ts, stmt)
    if (!module || !REACT_MODULES.has(module.specifier)) return false
    if (ts.isImportEqualsDeclaration(stmt)) return true
    if (ts.isExportDeclaration(stmt)) {
      const exports = stmt.exportClause
      return exports === undefined || ts.isNamespaceExport(exports) || exports.elements.some((part) => !part.isTypeOnly && CALLEE_NAMES.has((part.propertyName ?? part.name).text))
    }
    if (!ts.isImportDeclaration(stmt) || !stmt.importClause) return false
    const binding = stmt.importClause.namedBindings
    return (
      stmt.importClause.name !== undefined ||
      (binding !== undefined &&
        (ts.isNamespaceImport(binding) ||
          binding.elements.some((part) => {
            return !part.isTypeOnly && CALLEE_NAMES.has((part.propertyName ?? part.name).text)
          })))
    )
  })

export const factoryCarriers = (ts: TsModule, sources: readonly SourceFile[], files: ReadonlySet<string>): ReadonlySet<SourceFile> => {
  const byPath = new Map(sources.map((file) => [relativeSourcePath(file), file]))
  const importers = new Map<SourceFile, Set<SourceFile>>()
  const carriers = new Set(sources.filter((file) => hasFactorySeed(ts, file)))
  for (const file of sources)
    for (const { specifier } of importsOf(ts, file)) {
      const path = resolveLocalTsImport(relativeSourcePath(file), specifier, files)
      const target = path ? byPath.get(path) : undefined
      if (!target) continue
      const prior = importers.get(target) ?? new Set<SourceFile>()
      prior.add(file)
      importers.set(target, prior)
    }
  for (const target of carriers) for (const importer of importers.get(target) ?? []) carriers.add(importer)
  return carriers
}

export const collectSites = (ts: TsModule, file: SourceFile, factorySource: boolean): { readonly elements: readonly Node[]; readonly dynamicImports: readonly Node[] } => {
  const elements: Node[] = []
  const dynamicImports: Node[] = []
  let ambientFactory = false
  const visit = (node: Node): void => {
    if (ts.isJsxElement(node) || ts.isJsxSelfClosingElement(node)) {
      const open = ts.isJsxElement(node) ? node.openingElement : node
      if (open.attributes.properties.some((attr) => ts.isJsxSpreadAttribute(attr) || (ts.isJsxAttribute(attr) && AUDITED_PROPS.has(attr.name.getText())))) elements.push(node)
    } else if (isRuntimeImport(ts, node)) dynamicImports.push(node)
    else if (ts.isCallExpression(node)) {
      const callee = node.expression
      if (factorySource || (ts.isIdentifier(callee) && CALLEE_NAMES.has(callee.text)) || (ts.isPropertyAccessExpression(callee) && CALLEE_NAMES.has(callee.name.text)))
        elements.push(node)
    } else if ((ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) && ts.isIdentifier(node.expression) && node.expression.text === "React") {
      if (ts.isElementAccessExpression(node) || CALLEE_NAMES.has(node.name.text)) ambientFactory = true
    }
    ts.forEachChild(node, visit)
  }
  visit(file)
  return { elements: ambientFactory && !factorySource ? collectSites(ts, file, true).elements : elements, dynamicImports }
}

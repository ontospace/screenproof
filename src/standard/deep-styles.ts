// The CSS that applies to one component, for the symbolic CSS model of the systems suite.
import { isStyleImport, resolveCssPath } from "../extract/css/paths"
import type { StyleIndex } from "../kernel/sources"
import { isTypeOnlyImport } from "../lang/ts/compat"
import type { TrustBoundaryItem } from "../receipt"
import { resolveLocalTsImport, type TsModule, type TsSourceFile } from "../verify/ast-utils"

interface Module {
  readonly fileName: string
  readonly sourceFile: TsSourceFile
}

export interface ComponentCss {
  readonly css?: string
  /** Stylesheets that the component needs and that gave no CSS. */
  readonly missing: readonly string[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const globalOrder: TrustBoundaryItem = {
  surface: "symbolic-css stylesheet order",
  reason: "A component does not import each stylesheet of the project. The model loads the other stylesheets, except CSS modules, in path order before the imported stylesheets.",
  mitigation: "Import the stylesheets from the component entry to state their order.",
}

const isCssModule = (path: string): boolean => /\.module\.[a-z]+$/i.test(path)

const references = (ts: TsModule, source: TsSourceFile): readonly string[] =>
  source.statements.flatMap((node) => {
    if (ts.isImportDeclaration(node) ? isTypeOnlyImport(node.importClause) : !ts.isExportDeclaration(node) || node.isTypeOnly) return []
    const specifier = (node as { readonly moduleSpecifier?: Parameters<typeof ts.isStringLiteralLike>[0] }).moduleSpecifier
    return specifier !== undefined && ts.isStringLiteralLike(specifier) ? [specifier.text] : []
  })

/** Imported stylesheets follow the module evaluation order, which is the order that bundlers emit. */
export const componentCss = (ts: TsModule, styles: StyleIndex, entry: Module, peers: readonly Module[]): ComponentCss => {
  const modules = new Map([...peers, entry].map((item) => [item.fileName, item.sourceFile]))
  const paths = new Set(modules.keys())
  const sheets = new Map(styles.files.map((file) => [file.filePath, file]))
  const imported = new Set<string>()
  const missing = new Set<string>()
  const seen = new Set<string>()
  const visit = (path: string): void => {
    if (seen.has(path)) return
    seen.add(path)
    for (const specifier of references(ts, modules.get(path)!)) {
      if (isStyleImport(specifier)) {
        const target = resolveCssPath(path, specifier)
        if (target !== undefined && sheets.has(target)) imported.add(target)
        else missing.add(target !== undefined && specifier.startsWith(".") ? target : specifier)
        continue
      }
      const target = resolveLocalTsImport(path, specifier, paths)
      if (target !== undefined) visit(target)
    }
  }
  visit(entry.fileName)
  const others = [...sheets.keys()].filter((path) => !imported.has(path) && !isCssModule(path))
  const loaded = [...others, ...imported].map((path) => sheets.get(path)!)
  for (const { filePath, origin } of loaded) if (origin?.failure !== undefined) missing.add(filePath)
  const css = loaded.filter(({ origin }) => origin?.failure === undefined).map(({ source }) => source)
  return {
    ...(css.length === 0 ? {} : { css: css.join("\n") }),
    missing: [...missing],
    trustBoundary: [...styles.trustBoundary, ...(others.length > 0 && loaded.length > 1 ? [globalOrder] : [])],
  }
}

// Imports of component scripts, by the name that a template uses.
import type { SourceFile } from "../../lang/ts"
import type { TsModule } from "../../verify/ast-utils"

const flat = (name: string): string => name.replaceAll("-", "").toLowerCase()

/** The module of the default import that a component tag names. Vue also accepts the name in kebab case. */
export const importedModule = (ts: TsModule, scripts: readonly SourceFile[], tag: string): string | undefined => {
  for (const script of scripts)
    for (const statement of script.statements)
      if (ts.isImportDeclaration(statement) && ts.isStringLiteralLike(statement.moduleSpecifier) && statement.importClause?.name !== undefined)
        if (flat(statement.importClause.name.text) === flat(tag)) return statement.moduleSpecifier.text
  return undefined
}

import type { Identifier } from "../../lang/ts"
import { libraryImport } from "./float-input-library"
import type { FloatModel, FlowState, Value } from "./float-model"

// Look up the *local* binding. Following the alias straight to its target
// loses the import declaration exactly when the module is not available.
const unavailable = async (m: FloatModel, s: FlowState, node: Identifier): Promise<string | Value | undefined> => {
  const { ts, prog } = m
  const sym = ts.isShorthandPropertyAssignment(node.parent) ? await prog.checker.getShorthandAssignmentValueSymbol(node.parent) : await prog.checker.getSymbolAtLocation(node)
  if (!sym || !(sym.flags & ts.SymbolFlags.Alias)) return
  for (const decl of sym.declarations ?? []) {
    const clause = ts.isImportSpecifier(decl) ? decl.parent.parent : ts.isNamespaceImport(decl) ? decl.parent : decl
    if (!ts.isImportClause(clause) || !ts.isImportDeclaration(clause.parent)) continue
    const spec = clause.parent.moduleSpecifier
    if (!ts.isStringLiteralLike(spec)) continue
    const source = node.getSourceFile()
    const target = prog.resolveSourceFile(source.fileName, spec.text)
    if (target && !target.isDeclarationFile && (await prog.symbolOf(node))?.valueDeclaration) continue
    if (!target && m.replayingInput && !(await prog.checker.getSymbolAtLocation(spec))) {
      const supplied = libraryImport(m, s, spec.text, decl)
      if (supplied) return supplied
    }
    const line = source.getLineAndCharacterOfPosition(decl.getStart(source)).line + 1
    return "unresolved runtime import " + JSON.stringify(spec.text) + " bound as " + node.text + " at " + source.fileName + ":" + line
  }
}

/** The ordinary transfer can overapproximate a missing dependency. Its
 * arbitrary result cannot witness the existence of an actual execution.
 * Only evaluated reads contribute this premise, including indirect calls. */
export const noteImport = async (m: FloatModel, s: FlowState, node: Identifier): Promise<Value | undefined> => {
  const reason = await unavailable(m, s, node)
  if (typeof reason !== "string") return reason
  if (!reason || s.unresolvedImports?.has(reason)) return
  s.unresolvedImports = new Set(s.unresolvedImports).add(reason)
  if (m.replayingInput) s.gaps.add(reason)
}

export const importReason = (s: Pick<FlowState, "unresolvedImports">, reason: string | undefined) => {
  if (!s.unresolvedImports) return reason
  return [...new Set([...(reason ? [reason] : []), ...s.unresolvedImports])].join(". ")
}

export const importBoundaries = (m: FloatModel, files: ReadonlyMap<import("../ast-utils").TsSourceFile, string>) => {
  const missing = new Set<string>()
  const seen = new Set<ReadonlySet<string>>()
  for (const { branchGuard, node, state } of m.obligations) {
    const imports = state.unresolvedImports
    if (!branchGuard || !imports || seen.has(imports) || !files.has(node.getSourceFile())) continue
    seen.add(imports)
    for (const subject of imports) missing.add(subject)
  }
  return [...missing].map((reason) => ({
    surface: "auto-proof:branch-import",
    reason,
    mitigation: "Supply the imported module and its runtime bindings to replay the dependent branch.",
  }))
}

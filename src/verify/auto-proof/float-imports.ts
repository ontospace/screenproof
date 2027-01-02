import type { Identifier } from "../../lang/ts"
import { isTypeOnlyImport } from "../../lang/ts/compat"
import { unwrapExpr, type TsExpression } from "../ast-utils"
import { libraryImport } from "./float-input-library"
import type { FloatModel, FlowState, Value } from "./float-model"

export type ReactHook = "useMemo" | "useCallback"

/** Resolve an unshadowed `useMemo`/`useCallback` import from `"react"`.
 * Only accepts symbol-resolved import aliases whose module has no source file in the snapshot. */
export const resolveReactHook = async (m: FloatModel, expr: TsExpression, receiver?: TsExpression, method?: string): Promise<ReactHook | undefined> => {
  const { ts, prog } = m
  const callee = unwrapExpr(ts, expr)
  const target = receiver !== undefined ? unwrapExpr(ts, receiver) : callee
  if (!ts.isIdentifier(target)) return undefined
  if (receiver !== undefined && method !== "useMemo" && method !== "useCallback") return undefined
  const sym = await prog.checker.getSymbolAtLocation(target)
  if (!sym || !(sym.flags & ts.SymbolFlags.Alias)) return undefined
  const source = target.getSourceFile()
  for (const decl of sym.declarations ?? []) {
    if (receiver === undefined) {
      if (!ts.isImportSpecifier(decl) || decl.isTypeOnly) continue
      const named = decl.parent
      if (!ts.isNamedImports(named)) continue
      const clause = named.parent
      if (!ts.isImportClause(clause) || isTypeOnlyImport(clause) || !ts.isImportDeclaration(clause.parent)) continue
      const spec = clause.parent.moduleSpecifier
      if (!ts.isStringLiteralLike(spec) || spec.text !== "react") continue
      const resolved = prog.resolveSourceFile(source.fileName, spec.text)
      if (resolved && !resolved.isDeclarationFile) continue
      const imported = (decl.propertyName ?? decl.name).text
      if (imported === "useMemo" || imported === "useCallback") return imported
    } else {
      const clause = ts.isNamespaceImport(decl) ? decl.parent : ts.isImportClause(decl) ? decl : undefined
      if (!clause || isTypeOnlyImport(clause) || !ts.isImportDeclaration(clause.parent)) continue
      if (ts.isImportClause(decl) && !decl.name) continue
      const spec = clause.parent.moduleSpecifier
      if (!ts.isStringLiteralLike(spec) || spec.text !== "react") continue
      const resolved = prog.resolveSourceFile(source.fileName, spec.text)
      if (resolved && !resolved.isDeclarationFile) continue
      if (method === "useMemo" || method === "useCallback") return method
    }
  }
  return undefined
}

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

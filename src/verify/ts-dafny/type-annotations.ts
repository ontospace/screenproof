import { forEachChildAsync } from "../../lang/ts/async"
import type { TsModule, TsNode, TsSourceFile } from "../ast-utils"
import type { ParsedContracts } from "./contracts"
import { typeCovers } from "./lower-type-compatibility"
import { toDafnyIdent } from "./lower-type-shapes"
import { finiteTypeValues, lowerTypeNode, lookupTypeDecl, resolveTypeAlias, UNKNOWN_TYPE, type TypeEnv } from "./lower-types"
import { declarationHints, hintSyntax, registerDeclaredTypes, type AnnotationDiagnostic } from "./type-annotation-syntax"
import type { ContractDirective, ContractFinding, IrType } from "./types"

type VariableDeclaration = import("../../lang/ts").VariableDeclaration

export interface TypeAnnotations {
  readonly parameter: (node: import("../../lang/ts").ParameterDeclaration, name: string, actual: IrType, directives: readonly ContractDirective[]) => Promise<IrType>
  readonly result: (node: import("../../lang/ts").SignatureDeclaration, actual: IrType, directives: readonly ContractDirective[]) => Promise<IrType>
  readonly variable: (node: VariableDeclaration, actual: IrType | undefined) => Promise<IrType | undefined>
  readonly validate: () => Promise<unknown>
}

export const configureTypeAnnotations = async (ts: TsModule, sf: TsSourceFile, parsed: ParsedContracts, env: TypeEnv, findings: ContractFinding[]): Promise<TypeAnnotations> => {
  const warn: AnnotationDiagnostic = (directive, message) => {
    if (findings.some((f) => f.line === directive.line && f.column === directive.column && f.filePath === sf.fileName && f.message === message)) return
    findings.push({ ruleId: "ts/contract-error", severity: "error", message, filePath: sf.fileName, line: directive.line, column: directive.column })
  }
  for (const stmt of sf.statements) {
    if (!ts.isTypeAliasDeclaration(stmt) || !ts.isIntersectionTypeNode(stmt.type)) continue
    const declared = declarationHints(ts, sf, parsed, stmt).some((d) => d.kind === "type" && d.expr === "bigint")
    if (declared && (await env.opaqueBigInt?.(stmt))) env.opaqueBigInts?.add(env.declarationName?.(stmt, stmt.name.text) ?? toDafnyIdent(stmt.name.text))
  }
  const checks = await registerDeclaredTypes(ts, sf, parsed, env, warn)

  const same = async (a: IrType, b: IrType): Promise<boolean> => {
    const ar = resolveTypeAlias(a, env.decls)
    const br = resolveTypeAlias(b, env.decls)
    if (ar.kind === "prim" && br.kind === "prim" && ar.name !== br.name) return false
    return (await typeCovers(a, b, env)) && (await typeCovers(b, a, env))
  }

  const select = async (
    name: string,
    directives: readonly ContractDirective[],
    standalone: boolean,
    scope: TsNode
  ): Promise<{ readonly hint: IrType; readonly directive: ContractDirective } | undefined> => {
    let selected: { readonly hint: IrType; readonly directive: ContractDirective } | undefined
    for (const d of new Set(directives)) {
      if (d.kind !== "type" || (parsed.readSet.has(d) && standalone)) continue
      const explicit = d.varName === name && d.typeName !== undefined
      if (!explicit && !standalone) continue
      const text = explicit ? d.expr.slice(name.length).trim() : d.expr
      const alias = await hintSyntax(ts, sf, env, text, scope)
      // A qualified hint for a different binding is not a standalone hint.
      if (alias === undefined && !explicit && d.typeName !== undefined) continue
      parsed.markRead([d])
      const hint = alias === undefined ? UNKNOWN_TYPE : await lowerTypeNode(ts, alias.type, env)
      if (hint.kind === "unknown") warn(d, `Cannot lower the type annotation "${d.expr}" for "${name}".`)
      if (selected !== undefined && !(await same(hint, selected.hint))) {
        warn(d, `Conflicting type annotations for "${name}".`)
        selected = { directive: d, hint: UNKNOWN_TYPE }
      } else {
        selected = { directive: d, hint }
      }
    }
    return selected
  }

  const checkedType = async (
    name: string,
    actual: IrType | undefined,
    selected: Awaited<ReturnType<typeof select>>,
    use: "input" | "result" | "local" | "declaration"
  ): Promise<IrType | undefined> => {
    if (selected === undefined) return actual
    const { hint, directive } = selected
    if (hint.kind === "unknown") return hint
    if (actual === undefined) return hint
    // When returning `actual` (input/local), preserve own-key optionality (`spOwn_*`)
    // while allowing `{ k?: T }` to match value-view annotations `{ k: T | undefined }`.
    const covered = await typeCovers(actual, hint, env, undefined, use === "input" || use === "local")
    if (!covered && (use !== "result" || !(await typeCovers(hint, actual, env)))) {
      warn(directive, `Type annotation "${directive.expr}" conflicts with the TypeScript type of "${name}".`)
      return UNKNOWN_TYPE
    }
    const from = resolveTypeAlias(actual, env.decls)
    const to = resolveTypeAlias(hint, env.decls)
    if (use === "input" && to.kind === "prim" && to.name === "nat" && !(from.kind === "prim" && from.name === "nat")) {
      const values = await finiteTypeValues(actual, env)
      if (values === undefined || !values.every((v) => typeof v === "number" && Number.isSafeInteger(v) && v >= 0)) {
        warn(directive, `Type annotation "${directive.expr}" excludes values admitted by the TypeScript input "${name}".`)
        return UNKNOWN_TYPE
      }
      return actual
    }
    if (from.kind === "prim" && to.kind === "prim" && from.runtime === to.runtime && (to.name === "nat" || to.name === "int" || to.name === "real")) return hint
    // Retain source type refinements and field layouts for wider views.
    return use === "result" && !covered ? hint : actual
  }

  const previousPropertyHint = env.annotateFieldType
  env.annotateFieldType = async (node, actual) => {
    if (node.getSourceFile() !== sf) return (await previousPropertyHint?.(node, actual)) ?? actual
    const name = ts.isIdentifier(node.name) || ts.isStringLiteral(node.name) ? node.name.text : undefined
    if (name === undefined) return actual
    return (await checkedType(name, actual, await select(name, declarationHints(ts, sf, parsed, node), true, node), "declaration")) ?? actual
  }

  return {
    parameter: async (node, name, actual, directives) => {
      const explicit = await select(name, directives, false, node)
      const attached = await select(name, declarationHints(ts, sf, parsed, node), true, node)
      if (explicit !== undefined && attached !== undefined && !(await same(explicit.hint, attached.hint))) {
        warn(attached.directive, `Conflicting type annotations for "${name}".`)
        return UNKNOWN_TYPE
      }
      return (await checkedType(name, node.type === undefined ? undefined : actual, attached ?? explicit, "input")) ?? actual
    },
    result: async (node, actual, directives) =>
      (await checkedType("\\result", node.type === undefined && actual.kind === "unknown" ? undefined : actual, await select("\\result", directives, false, node), "result")) ??
      actual,
    variable: async (node, actual) => {
      if (!ts.isIdentifier(node.name)) return actual
      const stmt = node.parent.parent
      const fromStatement = ts.isVariableStatement(stmt) ? declarationHints(ts, sf, parsed, stmt) : []
      const single = ts.isVariableStatement(stmt) && stmt.declarationList.declarations.length === 1
      const direct = declarationHints(ts, sf, parsed, node)
      const chosen = await select(node.name.text, [...direct, ...fromStatement], single, node)
      return await checkedType(node.name.text, actual, chosen, "local")
    },
    validate: async () => {
      for (const { model, prior, directive, repeated } of checks) {
        const actual = await lookupTypeDecl(env, prior)
        const actualType: IrType = { kind: "named", name: prior }
        const modelType: IrType = { kind: "named", name: model }
        if (actual === undefined || !(await typeCovers(actualType, modelType, env)) || (repeated === true && !(await typeCovers(modelType, actualType, env)))) {
          warn(directive, `Declaration "${directive.expr}" conflicts with the TypeScript declaration of "${prior}".`)
          env.decls.set(prior, { kind: "alias", name: prior, typeParams: [], target: UNKNOWN_TYPE })
          env.decls.set(model, { kind: "alias", name: model, typeParams: [], target: UNKNOWN_TYPE })
        }
      }
      const validateAlias = async (stmt: TsNode): Promise<void> => {
        if (!ts.isTypeAliasDeclaration(stmt)) {
          if (!ts.isTypeNode(stmt)) await forEachChildAsync(stmt, validateAlias)
          return
        }
        const hint = await select(stmt.name.text, declarationHints(ts, sf, parsed, stmt), true, stmt)
        if (hint === undefined) return
        const name = env.declarationName?.(stmt, stmt.name.text) ?? toDafnyIdent(stmt.name.text)
        const checked = await checkedType(stmt.name.text, { kind: "named", name }, hint, "declaration")
        if (checked?.kind === "unknown") env.decls.set(name, { kind: "alias", name, typeParams: [], target: UNKNOWN_TYPE })
      }
      await validateAlias(sf)
    },
  }
}

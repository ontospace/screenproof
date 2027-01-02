import { syntaxErrorsOf } from "../../lang/ts"
import { parseSource } from "../../lang/ts/client"
import type { TsModule, TsNode, TsSourceFile } from "../ast-utils"
import type { ParsedContracts } from "./contracts"
import { freshTypeName, toDafnyIdent } from "./lower-type-shapes"
import { lowerTypeDeclaration, type TypeEnv } from "./lower-types"
import type { ContractDirective } from "./types"

type TypeAliasDeclaration = import("../../lang/ts").TypeAliasDeclaration
export type AnnotationDiagnostic = (directive: ContractDirective, message: string) => void

export interface DeclarationCheck {
  readonly directive: ContractDirective
  readonly prior: string
  readonly model: string
  readonly repeated?: boolean
}

export const hintSyntax = async (ts: TsModule, sf: TsSourceFile, env: TypeEnv, text: string, scope: TsNode = sf): Promise<TypeAliasDeclaration | undefined> => {
  if (text.length === 0) return undefined
  const proof = await parseSource(`${sf.fileName}.screenproof-annotation.ts`, `type ScreenproofAnnotation = ${text}`)
  const diagnostics = syntaxErrorsOf(proof)
  const decl = proof.statements[0]
  if (proof.statements.length !== 1 || decl === undefined || !ts.isTypeAliasDeclaration(decl) || (diagnostics?.length ?? 0) > 0) return undefined
  env.annotationSources?.set(proof, sf)
  env.annotationScopes?.set(proof, scope)
  return decl
}

const declaredShape = (text: string): { readonly name: string; readonly type?: string } | undefined => {
  const match = /^([$\p{ID_Start}][$\p{ID_Continue}]*)([\s\S]*)$/u.exec(text)
  if (match === null) return undefined
  const name = match[1]!
  const suffix = match[2]!.trim()
  if (suffix.length === 0) return { name }
  if (suffix.startsWith("{")) return { name, type: suffix }
  return suffix.startsWith("=") ? { name, type: suffix.slice(1).trim() } : undefined
}

const sourceDeclName = async (ts: TsModule, sf: TsSourceFile, env: TypeEnv, raw: string): Promise<string> => {
  const alias = await hintSyntax(ts, sf, env, raw)
  return alias !== undefined && ts.isTypeReferenceNode(alias.type) ? ((await env.resolveName?.(alias.type, raw)) ?? toDafnyIdent(raw)) : toDafnyIdent(raw)
}

export const registerDeclaredTypes = async (
  ts: TsModule,
  sf: TsSourceFile,
  parsed: ParsedContracts,
  env: TypeEnv,
  warn: AnnotationDiagnostic
): Promise<readonly DeclarationCheck[]> => {
  const checks: DeclarationCheck[] = []
  const checked = new Map<string, { readonly name: string; readonly shape?: string }>()
  const names = new Map<string, string>()
  env.annotationNames?.set(sf, names)
  for (const directive of parsed.directives) {
    if (directive.kind !== "declare-type") continue
    if (sf.statements.some((s) => directive.pos >= s.getStart(sf) && directive.pos < s.getEnd())) continue
    parsed.markRead([directive])
    const shape = declaredShape(directive.expr)
    if (shape === undefined) {
      warn(directive, `Invalid type declaration "${directive.expr}". Use a name, a record shape, or an alias.`)
      continue
    }
    const previous = checked.get(shape.name)
    const source = await sourceDeclName(ts, sf, env, shape.name)
    const occupied = env.decls.has(source) || env.declLoaders?.has(source) === true
    const hasSourceType = occupied && env.annotationTypeNames?.has(source) !== true
    const name = occupied || previous !== undefined ? freshTypeName(`spDeclared_${toDafnyIdent(shape.name)}`, env) : source
    if (previous !== undefined && previous.shape === shape.type) continue
    if (previous !== undefined && (previous.shape === undefined || shape.type === undefined)) {
      warn(directive, `Conflicting declarations for "${shape.name}".`)
      continue
    }
    if (previous === undefined) checked.set(shape.name, { name, ...(shape.type === undefined ? {} : { shape: shape.type }) })
    if (shape.type === undefined) {
      if (!hasSourceType) {
        names.set(shape.name, name)
        env.annotationTypeNames?.add(name)
        env.opaqueTypes.add(name)
        env.decls.set(name, { kind: "opaque", name })
      }
      continue
    }
    const declaration = await hintSyntax(ts, sf, env, shape.type)
    if (declaration === undefined) {
      warn(directive, `Invalid type shape for "${shape.name}".`)
      continue
    }
    if (previous !== undefined) checks.push({ directive, prior: previous.name, model: name, repeated: true })
    else if (hasSourceType) checks.push({ directive, prior: source, model: name })
    if (previous === undefined) names.set(shape.name, name)
    env.annotationTypeNames?.add(name)
    env.declLoaders?.set(name, async () => await lowerTypeDeclaration(ts, declaration, env, name))
  }
  return checks
}

/** A trailing inline hint belongs to the declaration on its own line.
 * It must not bind to the next property through TypeScript's trivia range. */
export const declarationHints = (ts: TsModule, sf: TsSourceFile, parsed: ParsedContracts, node: TsNode): readonly ContractDirective[] => {
  const declarations = (parent: TsNode): readonly TsNode[] => {
    if (ts.isSourceFile(parent) || ts.isBlock(parent)) return parent.statements
    if (ts.isVariableDeclarationList(parent)) return parent.declarations
    if (ts.isTypeLiteralNode(parent) || ts.isInterfaceDeclaration(parent)) return parent.members
    if (ts.isFunctionLike(parent)) return parent.parameters
    return []
  }
  const siblings = node.parent === undefined ? [] : declarations(node.parent)
  const index = siblings.indexOf(node)
  const previous = index > 0 ? siblings[index - 1] : undefined
  const after = index >= 0 ? (siblings[index + 1]?.getStart(sf) ?? node.parent.getEnd()) : node.getEnd()
  const lineOf = (pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1
  const leading = parsed.forNodeLeading(node).filter((d) => previous === undefined || d.line !== lineOf(previous.getEnd()))
  const trailing = parsed.directives.filter((d) => d.pos >= node.getEnd() && d.pos < after && d.line === lineOf(node.getEnd()))
  return [...leading, ...trailing]
}

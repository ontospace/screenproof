import type { TsModule } from "../ast-utils"
import { toDafnyIdent } from "./lower-type-shapes"
import { PRIM_STRING, UNKNOWN_TYPE, type TypeEnv } from "./lower-types"
import type { IrTypeDecl, IrVariant } from "./types"

export interface EnumMemberInfo {
  readonly ctor: string
  readonly stringValue?: string
}

export const lowerEnum = (ts: TsModule, stmt: import("../../lang/ts").EnumDeclaration, env: TypeEnv, name: string): IrTypeDecl => {
  const stringValues = stmt.members.map(({ initializer }) =>
    initializer && (ts.isStringLiteral(initializer) || ts.isNoSubstitutionTemplateLiteral(initializer)) ? initializer.text : undefined
  )
  const literalStringEnum = stringValues.length > 0 && stringValues.every((value) => value !== undefined)
  const numericEnum = stmt.members.every(
    ({ initializer }) =>
      initializer === undefined ||
      ts.isNumericLiteral(initializer) ||
      (ts.isPrefixUnaryExpression(initializer) && initializer.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(initializer.operand))
  )
  if (!literalStringEnum && !numericEnum) return { kind: "alias", name, typeParams: [], target: UNKNOWN_TYPE }

  const used = new Set<string>()
  const memberMap = new Map<string, EnumMemberInfo>()
  const variants: IrVariant[] = []
  const numericValues = new Set<number>()
  let nextNumber = 0
  for (const [index, member] of stmt.members.entries()) {
    const key = member.name
    if (!ts.isIdentifier(key) && !ts.isStringLiteral(key)) return { kind: "alias", name, typeParams: [], target: UNKNOWN_TYPE }
    if (numericEnum) {
      const init = member.initializer
      const value =
        init === undefined ? nextNumber : ts.isNumericLiteral(init) ? Number(init.text) : -Number((init as import("../../lang/ts").PrefixUnaryExpression).operand.getText())
      if (!Number.isSafeInteger(value) || numericValues.has(value)) return { kind: "alias", name, typeParams: [], target: UNKNOWN_TYPE }
      numericValues.add(value)
      nextNumber = value + 1
    }
    const spelling = toDafnyIdent(key.text)
    let ctor = `${name}_${spelling[0]!.toUpperCase()}${spelling.slice(1)}`
    while (used.has(ctor)) ctor = `${ctor}_`
    used.add(ctor)
    const stringValue = stringValues[index]
    memberMap.set(key.text, stringValue === undefined ? { ctor } : { ctor, stringValue })
    variants.push({ name: ctor, fields: [] })
  }
  env.enums.set(name, memberMap)
  if (literalStringEnum) {
    env.stringLiteralUnions.add(name)
    return { kind: "alias", name, typeParams: [], target: PRIM_STRING, literalValues: [...new Set(stringValues)] }
  }
  return { kind: "datatype", name, typeParams: [], variants }
}
